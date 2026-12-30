module

import all Zcash.Experimental.NU8.Acceptance.RedJubjub.Plan
public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Plan
public import Zcash.Validation.Historical.SaplingGroth16.Route
public import Zcash.Primitives.RedJubjub.Protocol

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.LocalSaplingCheck
open Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Primitives Zcash.Validation.Historical
open Zcash.Validation.Historical.SaplingAuthorization (Rows)
open Authorization.Shielded (Call)
open RedJubjub (Wire Inputs SpendWire OutputWire DecodedSpend)

inductive Error where
  | association
  | fields
  | variant
  | spend (i : Nat)
  | proof (output : Bool) (i : Nat) (error : Groth16.CheckError)
  | binding
  deriving Repr

abbrev SpendValid (keys : SaplingGroth16.Keys) (raw : ByteArray) (s : SpendWire) (x : DecodedSpend) : Prop :=
  keys.Computed .spend x.val (s.proof.extract raw) ∧
  Zcash.Primitives.RedJubjub.ProtocolValid .spendAuth x.val.rk s.message.val (s.signature.extract raw)

abbrev OutputValid (keys : SaplingGroth16.Keys) (raw : ByteArray) (o : OutputWire) (x : OutputInputs) : Prop :=
  keys.Computed .output x (o.proof.extract raw)

/-- The selected role keys, all original spans/messages and the ordered
    concrete vectors are the indices of these proof and signature judgments. -/
structure Checked (keys : SaplingGroth16.Keys) (w : Wire) where
  inputs : Inputs w
  spends : Rows (SpendValid keys w.raw) w.spends inputs.spends
  outputs : Rows (OutputValid keys w.raw) w.outputs inputs.outputs
  binding : Zcash.Primitives.RedJubjub.ProtocolValid .binding inputs.bindingPoint
    w.bindingMessage.val (w.binding.extract w.raw)

/-- One successful computation per ordered row, without a zip that could
    silently omit either a required proof or its public vector. -/
@[no_expose] private def checkRows {R : α → β → Prop}
    (f : (i : Nat) → (a : α) → (b : β) → Except Error (PLift (R a b))) :
    Nat → (as : List α) → (bs : List β) → Except Error (PLift (Rows R as bs))
  | _, [], [] => .ok ⟨.nil⟩
  | i, a :: as, b :: bs => do
    let head ← f i a b
    let rest ← checkRows f (i+1) as bs
    return ⟨.cons head.down rest.down⟩
  | _, _, _ => .error .association

@[no_expose] def check (keys : SaplingGroth16.Keys) (w : Wire) : Except Error (Checked keys w) := do
  let x ← w.decode |>.mapError fun _ => .fields
  let spends ← checkRows (R := SpendValid keys w.raw) (fun i s input => do
    let proof ← (keys.verify .spend input.val (s.proof.extract w.raw)).mapError (.proof false i)
    let signature := s.signature.extract w.raw
    if valid : Zcash.Primitives.RedJubjub.verifyPoint (Zcash.Primitives.RedJubjub.Role.spendAuth.base)
        input.val.rk s.message.val signature = true then
      return ⟨proof.down, (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff _ _ _ _).mp valid⟩
    else throw (.spend i)) 0 w.spends x.spends
  let outputs ← checkRows (R := OutputValid keys w.raw) (fun i o input =>
    (keys.verify .output input (o.proof.extract w.raw)).mapError (.proof true i)) 0 w.outputs x.outputs
  let key := x.bindingPoint
  let signature := w.binding.extract w.raw
  if valid : Zcash.Primitives.RedJubjub.verifyPoint (Zcash.Primitives.RedJubjub.Role.binding.base)
      key w.bindingMessage.val signature = true then
    return ⟨x, spends.down, outputs.down,
      (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff _ _ _ _).mp valid⟩
  else throw .binding

/-- The actual ordered local call arguments. There is no provider verdict
    or provider-supplied public representation in this view. -/
def Checked.calls (a : Checked keys w) : List Call :=
  a.inputs.steps.map RedJubjub.Step.call

def Checked.bindingKey (a : Checked keys w) : Hash32 := a.inputs.bindingPoint.representation

/-- A proof observation uses the selected role key and the full exact proof,
    with explicit public fields only. `checkSaplingProof` inserts the one
    implicit constant through the shared Groth16 accumulator. -/
def Proof (keys : SaplingGroth16.Keys) (kind : Zcash.Pools.Sapling.SaplingCircuitKind)
    (rows : List (List Hash32)) (bytes : ByteArray) : Prop :=
  ∃ x : kind.Inputs, rows = [(kind.instances x).map encodeBase] ∧ keys.Computed kind x bytes

private theorem toRaw (u : RedJubjub.Use) (site : RedJubjub.Site)
    (ok : Zcash.Primitives.RedJubjub.ProtocolValid site.crypto u.key.val u.message.val u.signature) :
    Zcash.Primitives.RedJubjub.verify site.crypto u.key.val.representation.toWireBytes u.message.val u.signature = true := by
  rw [u.verify_raw site]
  exact (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff _ _ _ _).mpr ok

def ValidCall (keys : SaplingGroth16.Keys) : Call → Prop
  | ⟨.spendProof _, .proof rows bytes⟩ => Proof keys .spend rows bytes
  | ⟨.outputProof _, .proof rows bytes⟩ => Proof keys .output rows bytes
  | ⟨.spendSignature _, .signature key msg bytes⟩ =>
      Zcash.Primitives.RedJubjub.verify .spendAuth key.toWireBytes msg.val bytes = true
  | ⟨.binding, .signature key msg bytes⟩ =>
      Zcash.Primitives.RedJubjub.verify .binding key.toWireBytes msg.val bytes = true
  | _ => False

private theorem spendCalls {keys raw ss xs} (h : Rows (SpendValid keys raw) ss xs) :
    ∀ start c, c ∈ (RedJubjub.spendSteps raw start ss xs).map RedJubjub.Step.call → ValidCall keys c := by
  induction h with
  | nil => simp [RedJubjub.spendSteps]
  | @cons s x ss xs ok _ ih =>
    intro i c mem
    simp only [RedJubjub.spendSteps,List.map_cons,List.mem_cons] at mem
    rcases mem with rfl | rfl | tail
    · exact ⟨x.val,rfl,ok.1⟩
    · exact toRaw ⟨⟨x.val.rk,x.property⟩,s.message,s.signature.extract raw⟩ (.spend i) ok.2
    · exact ih (i+1) c tail

private theorem outputCalls {keys raw os xs} (h : Rows (OutputValid keys raw) os xs) :
    ∀ start c, c ∈ (RedJubjub.outputSteps raw start os xs).map RedJubjub.Step.call → ValidCall keys c := by
  induction h with
  | nil => simp [RedJubjub.outputSteps]
  | @cons o x os xs ok _ ih =>
    intro i c mem
    simp only [RedJubjub.outputSteps,List.map_cons,List.mem_cons] at mem
    rcases mem with rfl | tail
    · exact ⟨x,rfl,ok⟩
    · exact ih (i+1) c tail

theorem Checked.validCall (a : Checked keys w) {c : Call} (h : c ∈ a.calls) : ValidCall keys c := by
  simp only [Checked.calls, RedJubjub.Inputs.steps, RedJubjub.Inputs.stepsWithBinding,
    List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton] at h
  rcases h with (spend | output) | rfl
  · exact spendCalls a.spends 0 c spend
  · exact outputCalls a.outputs 0 c output
  · exact toRaw a.inputs.bindingUse .binding a.binding

/-- Local evidence retains the original scheduled transaction, Sapling owner
    and resolver message. Old rows use the prepared common message; V7 uses
    only the individually allocated messages in the owned plan. -/
inductive Site where
  | old (ordinal : Nat) (previous : List Zcash.Validation.Historical.Output) (w : Wire)
  | v7 (job : Authorization.Shielded.Job) (w : Wire)
  deriving DecidableEq

def Site.wire : Site → Wire
  | .old _ _ w | .v7 _ w => w

def select : MixedShielded.Job → Except Error (Option Site)
  | .old r .sapling => match RedJubjub.oldWire r with
    | none => .error .association
    | some w => .ok (some (.old r.ordinal r.previousOutputs w))
  | .modern j => match j.bundle with
    | .sapling b => if RedJubjub.supported b then .ok (some (.v7 j (RedJubjub.modernWire b)))
      else .error .variant
    | _ => .ok none
  | .old _ _ => .ok none

structure Owner where
  session : Nat
  generation : Nat
  cut : Fees.Cut
  block : Hash32
  fingerprint : Hash32
  position : Nat
  deriving DecidableEq

def owner (session : Nat) (p : Policy.Prepared) (position : Nat) : Owner :=
  ⟨session, p.request.parameters.job, p.request.parent.economics.cut,
    p.block.headerId, p.block.fingerprint, position⟩

structure Evidence where
  keys : SaplingGroth16.Keys
  owner : Owner
  site : Site
  checked : Checked keys site.wire

@[no_expose] def run (keys : SaplingGroth16.Keys) (owner : Owner) (job : MixedShielded.Job) :
    Except Error (Option Evidence) := do
  let some site ← select job | return none
  let checked ← check keys site.wire
  return some ⟨keys, owner, site, checked⟩

def Evidence.associated (a : Evidence) (job : MixedShielded.Job) : Bool :=
  match select job with
  | .ok (some site) => decide (a.site = site)
  | _ => false

theorem Evidence.selected {a : Evidence} {job : MixedShielded.Job}
    (ok : a.associated job = true) : select job = .ok (some a.site) := by
  cases h : select job with
  | error e => simp [Evidence.associated,h] at ok
  | ok o =>
    cases o with
    | none => simp [Evidence.associated,h] at ok
    | some s => simpa [Evidence.associated,h,eq_comm] using ok

end Zcash.Experimental.NU8.Acceptance.LocalSaplingCheck
