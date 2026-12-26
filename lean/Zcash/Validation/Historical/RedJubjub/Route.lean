module

public import Zcash.Primitives.RedJubjub
public import Zcash.Primitives.Blake2b256.Exec
public import Zcash.Validation.Historical.MixedBlockValidationExec

@[expose] public section

namespace Zcash.Validation.Historical.RedJubjub

open Zcash.Types Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Encoding.Fields (Span)
open SaplingAuthorization

abbrev group := Coordinates.group
abbrev crypto := Zcash.Primitives.RedJubjub.profile

inductive Error where
  | association
  | fields (job : Job) (error : SaplingAuthorization.Error)
  | invalid (job : Job) (spend : Option Nat)
  | disagreement (job : Job) (spend : Option Nat)
  | discrepancy (job : Job)
  | nativeItem (job : Job)
  | validation (error : MixedBlockValidation.Error)

/-- At these Sapling use sites, raw canonical admission is followed by a
separate non-small-order check. Neither is inferred from native coordinates. -/
@[no_expose]
def point (raw : Hash32) : Except SaplingAuthorization.Error {p : Point // SaplingAuthorization.Represented group raw p} :=
  match Jubjub.decodeWord raw with
  | none => .error .point
  | some p =>
    if h : group.nonSmall p.val.val = true then .ok ⟨p.val.val, p.property, p.val.property, h⟩
    else .error .smallOrder

@[no_expose]
def spend (anchor : Option Hash32) (s : WireV5.Spend.View) :
    Except SaplingAuthorization.Error {i : SpendInputs // SpendSource group anchor s i} := do
  let cv ← point s.cv
  let rk ← point s.rk
  match shared : anchor.bind decodeBase with
  | none => throw .field
  | some a => return ⟨⟨a, cv.val, s.nullifier, rk.val⟩, shared, cv.property, rfl, rk.property⟩

@[no_expose]
def output (o : WireV5.Output.View) :
    Except SaplingAuthorization.Error {i : OutputInputs // OutputSource group o i} := do
  let cv ← point o.cv
  let epk ← point o.ephemeralKey
  match hc : decodeBase o.cmu with
  | none => throw .field
  | some cmu => return ⟨⟨cv.val, cmu, epk.val⟩, cv.property, hc, epk.property⟩

private def collect {R : α → β → Prop} (read : (x : α) → Except ε {y : β // R x y}) :
    (xs : List α) → Except ε {ys : List β // Rows R xs ys}
  | [] => .ok ⟨[], .nil⟩
  | x :: xs => do
    let y ← read x
    let ys ← collect read xs
    return ⟨y.val :: ys.val, .cons y.property ys.property⟩

/-- The selected common message depends on the original transaction and its
launder-free ordered previous-output vector, not a native message or key. -/
@[no_expose]
def build (source : Occurrence) : Except SaplingAuthorization.Error {p : Plan // SourceFields group source p.toFields ∧
    ∃ tree, signingTree source = .ok tree ∧ tree.eval Blake2b256.hash = p.message} := do
  let ss ← collect (spend (source.component.anchor.map Prod.fst)) source.component.spends
  let os ← collect output source.component.outputs
  let key := group.bindingKey (ss.val.map (·.cv)) (os.val.map (·.cv)) source.balance
  match ht : signingTree source with
  | .error e => throw e
  | .ok tree => return ⟨⟨⟨ss.val, os.val, key⟩, tree.eval Blake2b256.hash⟩,
      ⟨ss.property, os.property, rfl⟩, tree, ht, rfl⟩

/-- One successful signature check per original Spend span, in order. -/
def Spends (source : Occurrence) (plan : Plan) : Prop :=
  Rows (fun i span => Zcash.Pools.Sapling.Statement.RedJubjub.SpendValid group crypto i.rk plan.message
    (span.extract source.transaction.bytes)) plan.spends source.component.spendAuthSigs

def Binding (source : Occurrence) (plan : Plan) : Prop :=
  Zcash.Pools.Sapling.Statement.RedJubjub.BindingValid group crypto plan.bindingKey plan.message source.bindingSignature

/-- Compute and preserve exact entry coverage, without `zip` truncation. -/
@[no_expose]
def checkSpends (raw : ByteArray) (message : Blake2b256.Digest) (ordinal : Nat) :
    (inputs : List SpendInputs) → (spans : List Span) →
    Except (Option Nat) (PLift (Rows (fun i span => Zcash.Pools.Sapling.Statement.RedJubjub.SpendValid group crypto i.rk message
      (span.extract raw)) inputs spans))
  | [], [] => .ok ⟨.nil⟩
  | i :: inputs, s :: spans => do
    if h : Primitives.RedJubjub.verifyPoint group.spendBase i.rk message.val (s.extract raw) = true then
      let rest ← checkSpends raw message (ordinal + 1) inputs spans
      return ⟨.cons ((Primitives.RedJubjub.tx_iff _ _ _ _).mp h) rest.down⟩
    else throw (some ordinal)
  | _, _ => throw none

structure Checked (source : Occurrence) where
  plan : Plan
  fields : SourceFields group source plan.toFields
  message : ∃ tree, signingTree source = .ok tree ∧ tree.eval Blake2b256.hash = plan.message
  spends : Spends source plan
  binding : Binding source plan

private def invalid (r : Receipt) (i : Option Nat) : Error :=
  if r.ok then .disagreement r.job i else .invalid r.job i

/-- Calculate the local verdict first, including on an actually refused
native signature. A failed native proof alone is not a local signature failure.
The provider input and successful markers are still compared exactly. -/
@[no_expose]
def checkBundle (source : Occurrence) (r : Receipt) :
    Except Error {out : Checked source // r.saplingAuthorization = some (out.plan.batch source)} := do
  let b ← (build source).mapError (.fields r.job)
  let p := b.val
  let spent ← (checkSpends source.transaction.bytes p.message 0 p.spends source.component.spendAuthSigs)
    |>.mapError (fun i => match i with | none => .association | some n => invalid r (some n))
  if h : Primitives.RedJubjub.verifyPoint group.randomnessBase p.bindingKey p.message.val source.bindingSignature = true then
    if !r.ok then throw (.nativeItem r.job)
    if compared : r.saplingAuthorization = some (p.batch source) then
      return ⟨⟨p, b.property.1, b.property.2, spent.down, (Primitives.RedJubjub.tx_iff _ _ _ _).mp h⟩, compared⟩
    else throw (.discrepancy r.job)
  else throw (invalid r none)

/-- Original selection is owned by the parsed block and the already prepared
job, including the complete signing context. V4 deliberately stays on the
existing path, with no attempt to canonicalize its signature. -/
@[no_expose]
def checkOne (projection : MixedBlockProjection.Projection) (r : Receipt) :
    Except Error (Option (Sigma Checked)) := do
  match select projection r.job with
  | none => return none
  | some source => return some ⟨source, (← checkBundle source r).val⟩

private def checkList (projection : MixedBlockProjection.Projection) :
    List Receipt → Except Error (List (Sigma Checked))
  | [] => .ok []
  | r :: rs => do
    let x ← checkOne projection r
    let xs ← checkList projection rs
    return match x with | none => xs | some site => site :: xs

/-- Record only local successful evidence; a verdict never consults this
record. Subsequent receipt cardinality and all other policy belong to finish. -/
@[no_expose]
def check (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) :
    Except Error (List (Sigma Checked)) :=
  checkList scope.commitments.projection receipts

/-- Opt-in pure finisher. Exact source preparation and all usual checks are
still available through the shared validation functions. -/
@[no_expose]
def finish (hash : Blake2b256.Interpretation) (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) (scope : MixedBlockValidation.Prepared)
    (receipts : List Receipt) : Except Error MixedBlockValidation.Accepted := do
  let _ ← check scope receipts
  (MixedBlockValidation.finish hash sinsemilla pedersen scope receipts).mapError .validation

open Blake2b256.Batch (Reply Request)
open Zcash.Commitments.History (HashCall)

/-- Opt-in staged finisher with the same local gate prior to any tree or
history exchange. The runtime actor uses the same gate on enriched receipts. -/
@[no_expose]
def finishM [Monad m] (exchange : List Request → m (List Reply))
    (history : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (notes : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (sapling : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) :
    m (Except Error MixedBlockValidation.Accepted) := do
  match check scope receipts with
  | .error e => pure (.error e)
  | .ok _ => return (← MixedBlockValidation.finishM exchange history notes sapling job noteJob scope receipts)
      |>.mapError .validation

end Zcash.Validation.Historical.RedJubjub
