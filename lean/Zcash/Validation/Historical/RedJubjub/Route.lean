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

def locatePoint (role : PointRole) (ordinal : Option Nat) : SaplingAuthorization.Error → SaplingAuthorization.Error
  | .point => ordinal.elim .point (fun i => .pointAt role i .invalidEncoding)
  | .smallOrder => ordinal.elim .smallOrder (fun i => .pointAt role i .smallOrder)
  | other => other

@[no_expose]
def spend (anchor : Option Hash32) (s : WireV5.Spend.View) (ordinal : Option Nat := none) :
    Except SaplingAuthorization.Error {i : SpendInputs // SpendSource group anchor s i} := do
  let cv ← (point s.cv).mapError (locatePoint .spendCv ordinal)
  let rk ← (point s.rk).mapError (locatePoint .spendKey ordinal)
  match shared : anchor.bind decodeBase with
  | none => throw .field
  | some a => return ⟨⟨a, cv.val, s.nullifier, rk.val⟩, shared, cv.property, rfl, rk.property⟩

@[no_expose]
def output (o : WireV5.Output.View) (ordinal : Option Nat := none) :
    Except SaplingAuthorization.Error {i : OutputInputs // OutputSource group o i} := do
  let cv ← (point o.cv).mapError (locatePoint .outputCv ordinal)
  let epk ← (point o.ephemeralKey).mapError (locatePoint .ephemeralKey ordinal)
  match hc : decodeBase o.cmu with
  | none => throw .field
  | some cmu => return ⟨⟨cv.val, cmu, epk.val⟩, cv.property, hc, epk.property⟩

private def collect {R : α → β → Prop} (read : Nat → (x : α) → Except ε {y : β // R x y})
    (index : Nat) : (xs : List α) → Except ε {ys : List β // Rows R xs ys}
  | [] => .ok ⟨[], .nil⟩
  | x :: xs => do
    let y ← read index x
    let ys ← collect read (index + 1) xs
    return ⟨y.val :: ys.val, .cons y.property ys.property⟩

/-- The selected common message depends on the original transaction and its
launder-free ordered previous-output vector, not a native message or key. -/
@[no_expose]
def build (source : Occurrence) : Except SaplingAuthorization.Error {p : Plan // SourceFields group source p.toFields ∧
    ∃ tree, signingTree source = .ok tree ∧ tree.eval Blake2b256.hash = p.message} := do
  let ss ← collect (fun i row => spend (source.component.anchor.map Prod.fst) row (some i)) 0 source.component.spends
  let os ← collect (fun i row => output row (some i)) 0 source.component.outputs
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

/-- Derive the original plan and check all its signatures without a receipt. -/
@[no_expose]
def checkOriginal (source : Occurrence) : Except Error (Checked source) := do
  let b ← (build source).mapError (.fields source.job)
  let p := b.val
  let spent ← (checkSpends source.transaction.bytes p.message 0 p.spends source.component.spendAuthSigs)
    |>.mapError (fun i => match i with | none => .association | some n => .invalid source.job (some n))
  if h : Primitives.RedJubjub.verifyPoint group.randomnessBase p.bindingKey p.message.val source.bindingSignature = true then
    return ⟨p, b.property.1, b.property.2, spent.down, (Primitives.RedJubjub.tx_iff _ _ _ _).mp h⟩
  else throw (.invalid source.job none)

/-- Calculate the local verdict first, including on an actually refused
native signature. A failed native proof alone is not a local signature failure.
The provider input and successful markers are still compared exactly. -/
@[no_expose]
def checkBundle (source : Occurrence) (r : Receipt) :
    Except Error {out : Checked source // r.saplingAuthorization = some (out.plan.batch source)} := do
  if r.job ≠ source.job then throw .association
  let out ← (checkOriginal source).mapError fun
    | .invalid job i => if r.ok then .disagreement job i else .invalid job i
    | e => e
  if !r.ok then throw (.nativeItem source.job)
  if compared : r.saplingAuthorization = some (out.plan.batch source) then
    return ⟨out, compared⟩
  else throw (.discrepancy source.job)

/-- Authenticate the entire response before attributing any local failure.
Only the final failed job may terminate a prefix early. Full job equality
includes every ordered previous output as well as the original locator. -/
private def scheduled : List Job → List Receipt → Bool
  | [], [] => true
  | job :: jobs, r :: rs =>
    decide (r.job = job) &&
      (if r.ok then decide (r.code = .ok) && scheduled jobs rs
       else rs.isEmpty && failedReceiptFor job r)
  | _, _ => false

/-- Original selection is owned by the parsed block and the already prepared
job, including the complete signing context. V4 deliberately stays on the
existing path, with no attempt to canonicalize its signature. -/
private def checkOne (projection : MixedBlockProjection.Projection) (job : Job) (r : Receipt) :
    Except Error (Option (Sigma Checked)) := do
  match select projection job with
  | none => return none
  | some source => return some ⟨source, (← checkBundle source r).val⟩

private def checkList (projection : MixedBlockProjection.Projection) :
    List Job → List Receipt → Except Error (List (Sigma Checked))
  | _, [] => .ok []
  | [], _ :: _ => .error .association
  | job :: jobs, r :: rs => do
    let x ← checkOne projection job r
    let xs ← checkList projection jobs rs
    return match x with | none => xs | some site => site :: xs

/-- Verify original bundles using the prepared jobs, never a receipt's
signing context. The shared finisher still enforces all receipt policy. -/
@[no_expose]
def check (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) :
    Except Error (List (Sigma Checked)) :=
  if scheduled scope.prepared.jobs receipts then
    checkList scope.commitments.projection scope.prepared.jobs receipts
  else .error .association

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
