module

public import Zcash.Experimental.NU8.Acceptance.MixedShielded
public import Zcash.Experimental.NU8.Authorization.Shielded.SaplingCheck
public import Zcash.Validation.Historical.RedJubjub.Route
public import Zcash.Pools.Sapling.Statement.JubjubOrder
import all Zcash.Primitives.RedJubjub

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.RedJubjub

open Zcash.Types Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Blake2b256 (Digest)
open Zcash.Encoding.Fields (Span)
open Zcash.Validation.Historical.SaplingAuthorization
open Authorization.Shielded (Call Role Receipt SignedSite SaplingPlan saplingSharedAnchor)

abbrev group := Coordinates.group
abbrev Crypto := Zcash.Primitives.RedJubjub.Role

structure SpendWire where
  effect : WireV5.Spend.View
  proof : Span
  signature : Span
  message : Digest
  deriving DecidableEq

structure OutputWire where
  effect : WireV5.Output.View
  proof : Span
  deriving DecidableEq

/-- The selected signing context is already attached to each allocated site.
The backing bytes are the owning occurrence, not a received transaction. -/
structure Wire where
  raw : ByteArray
  anchor : Option Hash32
  balance : Int
  spends : List SpendWire
  outputs : List OutputWire
  binding : Span
  bindingMessage : Digest
  deriving DecidableEq

def modernWire (p : SaplingPlan) : Wire :=
  ⟨p.source.owner.authCursor.bytes, saplingSharedAnchor p, p.source.owner.balance,
    p.spends.map (fun s => ⟨s.effect, s.proof, s.auth.site.record.signature, s.auth.message⟩),
    p.outputs.map (fun o => ⟨o.effect,o.proof⟩), p.binding.site.record.signature, p.binding.message⟩

/-- The old row has already recovered the common V5/V6 digest from the
original transaction and the same resolved ordered previous outputs. -/
def oldWire (r : MixedShielded.OldRow) : Option Wire := do
  let p := componentOf r.view
  let (balance, _) ← p.balance
  let binding ← p.bindingSig
  guard (p.spends.length = p.spendProofs.length ∧ p.spends.length = p.spendAuthSigs.length ∧
    p.outputs.length = p.outputProofs.length)
  return ⟨r.view.bytes, p.anchor.map Prod.fst, balance,
    p.spends.zipWith (fun s (proof, signature) => ⟨s,proof,signature,r.message⟩)
      (p.spendProofs.zip p.spendAuthSigs),
    p.outputs.zipWith OutputWire.mk p.outputProofs, binding, r.message⟩

private def variant0 (s : SignedSite) : Bool :=
  s.site.record.info.extract s.site.owner.authCursor.bytes == ByteArray.mk #[0]

@[no_expose] def supported (p : SaplingPlan) : Bool :=
  p.source.owner.key.typeId == 2 && p.source.owner.key.variant == 0 &&
    p.spends.all (fun s => variant0 s.auth) && variant0 p.binding

inductive Refusal where
  | shape | fields (e : Zcash.Validation.Historical.SaplingAuthorization.Error) | variant
  deriving DecidableEq, Repr

def wire : MixedShielded.Job → Except Refusal (Option Wire)
  | .old r .sapling => match oldWire r with
    | none => .error .shape
    | some w => .ok (some w)
  | .modern j => match j.bundle with
    | .sapling p => if supported p then .ok (some (modernWire p)) else .error .variant
    | .protocol _ => .ok none
  | .old _ _ => .ok none

inductive Site where
  | spend (i : Nat)
  | binding
  deriving DecidableEq, Repr

def Site.callRole : Site → Role
  | .spend i => .spendSignature i
  | .binding => .binding

def Site.crypto : Site → Crypto
  | .spend _ => .spendAuth
  | .binding => .binding

structure Use where
  key : Jubjub.Represented
  message : Digest
  signature : ByteArray

def Use.call (u : Use) (site : Site) : Call :=
  ⟨site.callRole, .signature u.key.val.representation u.message u.signature⟩

def Use.verify (u : Use) (site : Site) : Bool :=
  Zcash.Primitives.RedJubjub.verifyPoint site.crypto.base u.key.val u.message.val u.signature

def Use.Valid (u : Use) (site : Site) : Prop :=
  Zcash.Pools.Sapling.Statement.RedJubjub.Valid group Zcash.Primitives.RedJubjub.profile
    site.crypto.base u.key.val u.message u.signature

theorem Use.verify_iff (u : Use) (site : Site) : u.verify site = true ↔ u.Valid site :=
  Zcash.Primitives.RedJubjub.tx_iff _ _ _ _

theorem Use.verify_raw (u : Use) (site : Site) :
    Zcash.Primitives.RedJubjub.verify site.crypto u.key.val.representation.toWireBytes u.message.val u.signature =
      u.verify site := by
  have decoded := Jubjub.decode_encode u.key
  rw [Zcash.Primitives.RedJubjub.verify, show u.key.val.representation.toWireBytes = Jubjub.encode u.key from rfl, decoded]
  rfl

/-- Only decoded originals inhabit these lists. The relation is indexed by
exact source order, preserving equal-valued effects as separate occurrences. -/
abbrev DecodedSpend := {i : SpendInputs // i.rk.WellFormed}

structure Inputs (w : Wire) where
  spends : List DecodedSpend
  outputs : List OutputInputs
  spendSource : Rows (fun s i => SpendSource group w.anchor s.effect i.val) w.spends spends
  outputSource : Rows (fun o i => OutputSource group o.effect i) w.outputs outputs

private def readRows {R : α → β → Prop} (read : (x : α) → Except ε {y : β // R x y}) :
    (xs : List α) → Except ε {ys : List β // Rows R xs ys}
  | [] => .ok ⟨[], .nil⟩
  | x :: xs => do
    let y ← read x
    let ys ← readRows read xs
    return ⟨y.val :: ys.val, .cons y.property ys.property⟩

private def decodeSpend (anchor : Option Hash32) (s : SpendWire) :
    Except Zcash.Validation.Historical.SaplingAuthorization.Error
      {i : DecodedSpend // SpendSource group anchor s.effect i.val} := do
  let x ← Zcash.Validation.Historical.RedJubjub.spend anchor s.effect
  return ⟨⟨x.val,x.property.rk.valid⟩,x.property⟩

@[no_expose] def Wire.decode (w : Wire) : Except Refusal (Inputs w) := do
  let spends ← (readRows (decodeSpend w.anchor) w.spends).mapError .fields
  let outputs ← (readRows (fun o : OutputWire => Zcash.Validation.Historical.RedJubjub.output o.effect)
    w.outputs).mapError .fields
  return ⟨spends.val,outputs.val,spends.property,outputs.property⟩

private theorem sumClosed {R : α → β → Prop} {xs : List α} {ys : List β} (h : Rows R xs ys)
    (f : β → Point) (closed : ∀ x y, R x y → (f y).WellFormed) :
    (group.sum (ys.map f)).WellFormed := by
  induction h with
  | nil => exact Jubjub.laws.identityWellFormed
  | cons h _ ih => exact Jubjub.laws.addClosed _ _ (closed _ _ h) ih

def Inputs.bindingPoint {w : Wire} (x : Inputs w) : Point :=
  group.bindingKey (x.spends.map fun i => i.val.cv) (x.outputs.map (·.cv)) w.balance

theorem Inputs.bindingWellFormed {w : Wire} (x : Inputs w) : x.bindingPoint.WellFormed := by
  have s := sumClosed x.spendSource (fun i => i.val.cv) (fun _ _ h => h.cv.valid)
  have o := sumClosed x.outputSource OutputInputs.cv (fun _ _ h => h.cv.valid)
  exact Jubjub.laws.addClosed _ _ (Jubjub.laws.addClosed _ _ s (Jubjub.laws.negClosed _ o))
    (Jubjub.laws.negClosed _ (Jubjub.laws.scaleClosed _ _ Jubjub.laws.valueBaseSubgroup.1))

/-- One step records its exact Groth16 invocation, and only the sites with
signature authorizations have a local operation. -/
inductive Step where
  | proof (role : Role) (row : List Hash32) (bytes : ByteArray)
  | signature (site : Site) (use : Use)

def Step.call : Step → Call
  | .proof role row bytes => ⟨role, .proof [row] bytes⟩
  | .signature site use => use.call site

private def spendProof (raw : ByteArray) (i : Nat) (s : SpendWire) (x : SpendInputs) : Step :=
  .proof (.spendProof i) (x.instanceValues.map encodeBase) (s.proof.extract raw)

private def spendAuth (raw : ByteArray) (i : Nat) (s : SpendWire) (x : DecodedSpend) : Step :=
  .signature (.spend i) ⟨⟨x.val.rk,x.property⟩,s.message,s.signature.extract raw⟩

private def outputProof (raw : ByteArray) (i : Nat) (s : OutputWire) (x : OutputInputs) : Step :=
  .proof (.outputProof i) (x.instanceValues.map encodeBase) (s.proof.extract raw)

private def spendSteps (raw : ByteArray) (i : Nat) : List SpendWire → List DecodedSpend → List Step
  | s :: ss, x :: xs => spendProof raw i s x.val :: spendAuth raw i s x :: spendSteps raw (i+1) ss xs
  | _, _ => []

private def outputSteps (raw : ByteArray) (i : Nat) : List OutputWire → List OutputInputs → List Step
  | o :: os, x :: xs => outputProof raw i o x :: outputSteps raw (i+1) os xs
  | _, _ => []

def Inputs.bindingUse {w : Wire} (x : Inputs w) : Use :=
  ⟨⟨x.bindingPoint,x.bindingWellFormed⟩, w.bindingMessage,w.binding.extract w.raw⟩

@[no_expose] def Inputs.stepsWithBinding {w : Wire} (x : Inputs w) (binding : Use) : List Step :=
  spendSteps w.raw 0 w.spends x.spends ++ outputSteps w.raw 0 w.outputs x.outputs ++ [.signature .binding binding]

def Inputs.steps {w : Wire} (x : Inputs w) : List Step := x.stepsWithBinding x.bindingUse

private theorem Rows.count {R : α → β → Prop} {xs : List α} {ys : List β} (rows : Rows R xs ys) :
    xs.length = ys.length := by
  induction rows with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

private theorem spend_count {anchor : Option Hash32} {ss : List SpendWire} {xs : List DecodedSpend}
    (rows : Rows (fun s i => SpendSource group anchor s.effect i.val) ss xs) (raw : ByteArray) (i : Nat) :
    (spendSteps raw i ss xs).length = 2 * ss.length := by
  induction rows generalizing i with
  | nil => rfl
  | cons _ _ ih => simp only [spendSteps, List.length_cons, ih]; omega

private theorem output_count {os : List OutputWire} {xs : List OutputInputs}
    (rows : Rows (fun s i => OutputSource group s.effect i) os xs) (raw : ByteArray) (i : Nat) :
    (outputSteps raw i os xs).length = os.length := by
  induction rows generalizing i with
  | nil => rfl
  | cons _ _ ih => simp only [outputSteps, List.length_cons, ih]

theorem Inputs.cardinality {w : Wire} (x : Inputs w) :
    x.spends.length = w.spends.length ∧ x.outputs.length = w.outputs.length ∧
    x.steps.length = 2 * w.spends.length + w.outputs.length + 1 := by
  exact ⟨(Rows.count x.spendSource).symm,(Rows.count x.outputSource).symm,by
    simp [Inputs.steps, Inputs.stepsWithBinding, spend_count x.spendSource, output_count x.outputSource, Nat.add_assoc]⟩

private theorem spend_at {anchor : Option Hash32} {ss : List SpendWire} {xs : List DecodedSpend}
    (rows : Rows (fun s i => SpendSource group anchor s.effect i.val) ss xs)
    (raw : ByteArray) (start n : Nat) {s x} (source : ss[n]? = some s) (decoded : xs[n]? = some x) :
    (spendSteps raw start ss xs)[2*n]? = some (spendProof raw (start+n) s x.val) ∧
    (spendSteps raw start ss xs)[2*n+1]? = some (spendAuth raw (start+n) s x) ∧
    SpendSource group anchor s.effect x.val := by
  induction rows generalizing start n with
  | nil => simp at source
  | cons h _ ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at source decoded
      cases source; cases decoded
      exact ⟨rfl,rfl,h⟩
    | succ n =>
      have t := ih (start+1) n (by simpa using source) (by simpa using decoded)
      rw [show start+1+n = start+(n+1) by omega] at t
      simp only [show 2*(n+1) = 2*n+1+1 by omega, spendSteps, List.getElem?_cons_succ]
      exact t

private theorem output_at {os : List OutputWire} {xs : List OutputInputs}
    (rows : Rows (fun s i => OutputSource group s.effect i) os xs)
    (raw : ByteArray) (start n : Nat) {o x} (source : os[n]? = some o) (decoded : xs[n]? = some x) :
    (outputSteps raw start os xs)[n]? = some (outputProof raw (start+n) o x) ∧
    OutputSource group o.effect x := by
  induction rows generalizing start n with
  | nil => simp at source
  | cons h _ ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at source decoded
      cases source; cases decoded
      exact ⟨rfl,h⟩
    | succ n =>
      have t := ih (start+1) n (by simpa using source) (by simpa using decoded)
      simpa only [outputSteps,List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm 1 n] using t

theorem Inputs.spendAt {w : Wire} (p : Inputs w) {i s x}
    (source : w.spends[i]? = some s) (decoded : p.spends[i]? = some x) :
    p.steps[2*i]?.map Step.call = some ⟨.spendProof i, .proof [x.val.instanceValues.map encodeBase]
      (s.proof.extract w.raw)⟩ ∧
    p.steps[2*i+1]? = some (.signature (.spend i)
      ⟨⟨x.val.rk,x.property⟩,s.message,s.signature.extract w.raw⟩) ∧
    SpendSource group w.anchor s.effect x.val := by
  obtain ⟨proofAt, signatureAt, relation⟩ := spend_at p.spendSource w.raw 0 i source decoded
  have bound := (List.getElem?_eq_some_iff.mp source).1
  have len := spend_count p.spendSource w.raw 0
  have first : 2*i < (spendSteps w.raw 0 w.spends p.spends).length := by omega
  have second : 2*i+1 < (spendSteps w.raw 0 w.spends p.spends).length := by omega
  refine ⟨?_,?_,relation⟩
  · simp [Inputs.steps, Inputs.stepsWithBinding, List.getElem?_append_left first, proofAt, spendProof, Step.call]
  · simp [Inputs.steps, Inputs.stepsWithBinding, List.getElem?_append_left second, signatureAt, spendAuth]

theorem Inputs.outputAt {w : Wire} (p : Inputs w) {i o x}
    (source : w.outputs[i]? = some o) (decoded : p.outputs[i]? = some x) :
    p.steps[2*w.spends.length+i]?.map Step.call = some ⟨.outputProof i,
      .proof [x.instanceValues.map encodeBase] (o.proof.extract w.raw)⟩ ∧
    OutputSource group o.effect x := by
  obtain ⟨proofAt, relation⟩ := output_at p.outputSource w.raw 0 i source decoded
  have bound := (List.getElem?_eq_some_iff.mp source).1
  have len := spend_count p.spendSource w.raw 0
  have out := output_count p.outputSource w.raw 0
  have beforeBinding : 2*w.spends.length+i <
      (spendSteps w.raw 0 w.spends p.spends ++ outputSteps w.raw 0 w.outputs p.outputs).length := by
    simp only [List.length_append]; omega
  refine ⟨?_,relation⟩
  rw [Inputs.steps,Inputs.stepsWithBinding,List.getElem?_append_left beforeBinding,
    List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,proofAt]
  simp [outputProof,Step.call]

theorem Inputs.bindingAt {w : Wire} (p : Inputs w) :
    p.steps[2*w.spends.length+w.outputs.length]? = some (.signature .binding p.bindingUse) := by
  have len : (spendSteps w.raw 0 w.spends p.spends ++ outputSteps w.raw 0 w.outputs p.outputs).length =
      2*w.spends.length+w.outputs.length := by
    simp [spend_count p.spendSource, output_count p.outputSource]
  rw [Inputs.steps,Inputs.stepsWithBinding,List.getElem?_append_right (by omega),len,Nat.sub_self]
  rfl

@[no_expose] def prepare (j : MixedShielded.Job) : Except Refusal (Option (Sigma Inputs)) := do
  match ← wire j with
  | none => return none
  | some w => return some ⟨w, ← w.decode⟩

end Zcash.Experimental.NU8.Acceptance.RedJubjub
