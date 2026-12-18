module

public import Zcash.Experimental.NU8.Authorization.Shielded.Types
public import Zcash.Validation.Historical.SaplingBalanceSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Shielded

open Zcash.Types Zcash.Encoding.Fields Zcash.Pools.Sapling.Statement
open Zcash.Validation.Historical.SaplingAuthorization
open Zcash.Transaction.V7.Shielded

/-- The point provider is an interpretation, not a decoder implemented here. -/
structure SaplingRepresentation where
  spend : Spend → SpendInputs
  output : Output → OutputInputs

/-- Relates every represented point and field to the original effects and the
physical shared anchor. The source inventory equalities are ordered and exact;
no length-truncating zip is used to establish coverage. -/
structure SaplingSource (g : GroupOps) (p : SaplingPlan) (r : SaplingRepresentation) : Prop where
  spendEffects : p.spends.map Spend.effect = p.source.body.effects.spends
  outputEffects : p.outputs.map Output.effect = p.source.body.effects.outputs
  spendProofs : p.spends.map Spend.proof = p.source.body.auth.spendProofs
  outputProofs : p.outputs.map Output.proof = p.source.body.auth.outputProofs
  spendRecords : p.spends.map (fun s => s.auth.site.record) = p.source.body.auth.spendSigs
  bindingRecord : p.binding.site.record = p.source.body.auth.binding
  spendOwner : ∀ s ∈ p.spends, s.auth.site.owner = p.source.owner
  bindingOwner : p.binding.site.owner = p.source.owner
  spendRole : ∀ (i : Nat) (s : Spend), p.spends[i]? = some s →
    s.auth.site.role = .spend i s.effect.span s.proof
  bindingRole : p.binding.site.role = .binding
  outputOnlyAnchor : p.spends = [] → p.source.body.auth.anchor = none
  spendRepresentation : ∀ s ∈ p.spends,
    SpendSource g (p.source.body.auth.anchor.bind fun a =>
      Hash32.ofWireBytes (a.extract p.source.owner.authCursor.bytes)) s.effect (r.spend s)
  outputRepresentation : ∀ o ∈ p.outputs, OutputSource g o.effect (r.output o)

/-- These are exactly the explicit Groth16 input rows (without the leading
one), in wire encoding and in native-call order. -/
def saplingSpendProof (p : SaplingPlan) (r : SaplingRepresentation) (i : Nat) (s : Spend) : Call :=
  ⟨.spendProof i, .proof [(r.spend s).instanceValues.map encodeBase]
    (s.proof.extract p.source.owner.authCursor.bytes)⟩

theorem saplingSpendProof_shape (p : SaplingPlan) (r : SaplingRepresentation) (i : Nat) (s : Spend) :
    ∃ row, (saplingSpendProof p r i s).args =
      .proof [row] (s.proof.extract p.source.owner.authCursor.bytes) ∧ row.length = 7 := by
  refine ⟨(r.spend s).instanceValues.map encodeBase, rfl, ?_⟩
  simp [SpendInputs.instanceValues]

def saplingSpendSignature (r : SaplingRepresentation) (i : Nat) (s : Spend) : Call :=
  ⟨.spendSignature i, .signature (r.spend s).rk.representation s.auth.message s.auth.signature⟩

def saplingOutputProof (p : SaplingPlan) (r : SaplingRepresentation) (i : Nat) (o : Output) : Call :=
  ⟨.outputProof i, .proof [(r.output o).instanceValues.map encodeBase]
    (o.proof.extract p.source.owner.authCursor.bytes)⟩

theorem saplingOutputProof_shape (p : SaplingPlan) (r : SaplingRepresentation) (i : Nat) (o : Output) :
    ∃ row, (saplingOutputProof p r i o).args =
      .proof [row] (o.proof.extract p.source.owner.authCursor.bytes) ∧ row.length = 5 := by
  refine ⟨(r.output o).instanceValues.map encodeBase, rfl, ?_⟩
  simp [OutputInputs.instanceValues]

def saplingBindingKey (g : GroupOps) (p : SaplingPlan) (r : SaplingRepresentation) : Point :=
  g.bindingKey (p.spends.map fun s => (r.spend s).cv)
    (p.outputs.map fun o => (r.output o).cv) p.source.owner.balance

def saplingBindingCallWithKey (p : SaplingPlan) (key : Point) : Call :=
  ⟨.binding, .signature key.representation p.binding.message p.binding.signature⟩

def saplingBindingCall (g : GroupOps) (p : SaplingPlan) (r : SaplingRepresentation) : Call :=
  saplingBindingCallWithKey p (saplingBindingKey g p r)

def saplingCallsWithKey (p : SaplingPlan) (r : SaplingRepresentation) (key : Point) : List Call :=
  (p.spends.zipIdx.flatMap (fun (s,i) => [saplingSpendProof p r i s, saplingSpendSignature r i s]) ++
  p.outputs.zipIdx.map (fun (o,i) => saplingOutputProof p r i o)) ++ [saplingBindingCallWithKey p key]

def saplingCalls (g : GroupOps) (p : SaplingPlan) (r : SaplingRepresentation) : List Call :=
  saplingCallsWithKey p r (saplingBindingKey g p r)

/-- Granular primitive meanings. Each implication concerns the actual accepted
receipt and its full typed arguments, including bytes, role and local index.
Separate proof and signature assumptions do not postulate bundle success. -/
structure SaplingAdapter (g : GroupOps) (p : SaplingPlan) (r : SaplingRepresentation)
    (alg : Algorithms) (receipts : List Receipt) : Prop where
  spendProof : ∀ i s q, p.spends[i]? = some s → q ∈ receipts → q.accepted = true →
    q.call = saplingSpendProof p r i s →
    alg.spendProof spendKey (r.spend s).instanceValues (s.proof.extract p.source.owner.authCursor.bytes)
  spendSignature : ∀ i s q, p.spends[i]? = some s → q ∈ receipts → q.accepted = true →
    q.call = saplingSpendSignature r i s →
    alg.spendAuthorization (r.spend s).rk s.auth.message s.auth.signature
  outputProof : ∀ i o q, p.outputs[i]? = some o → q ∈ receipts → q.accepted = true →
    q.call = saplingOutputProof p r i o →
    alg.outputProof outputKey (r.output o).instanceValues (o.proof.extract p.source.owner.authCursor.bytes)
  binding : ∀ q, q ∈ receipts → q.accepted = true → q.call = saplingBindingCall g p r →
    alg.bindingAuthorization (saplingBindingKey g p r) p.binding.message p.binding.signature

structure SaplingVerified (g : GroupOps) (p : SaplingPlan) (r : SaplingRepresentation)
    (alg : Algorithms) : Prop where
  spend : ∀ (i : Nat) (s : Spend), p.spends[i]? = some s →
    alg.spendProof spendKey (r.spend s).instanceValues (s.proof.extract p.source.owner.authCursor.bytes) ∧
    alg.spendAuthorization (r.spend s).rk s.auth.message s.auth.signature
  output : ∀ (i : Nat) (o : Output), p.outputs[i]? = some o →
    alg.outputProof outputKey (r.output o).instanceValues (o.proof.extract p.source.owner.authCursor.bytes)
  binding : alg.bindingAuthorization (saplingBindingKey g p r) p.binding.message p.binding.signature

private theorem acceptedCall {receipts : List Receipt} {calls : List Call} {c : Call}
    (exactCalls : receipts.map Receipt.call = calls)
    (accepted : ∀ q ∈ receipts, q.accepted = true) (member : c ∈ calls) :
    ∃ q, q ∈ receipts ∧ q.accepted = true ∧ q.call = c := by
  rw [← exactCalls] at member
  obtain ⟨q, hq, eq⟩ := List.mem_map.mp member
  exact ⟨q, hq, accepted q hq, eq⟩

/-- Exact receipt equality checks order, cardinality, roles and all arguments. -/
theorem saplingVerified_of_receipts {g p r alg receipts}
    (adapter : SaplingAdapter g p r alg receipts)
    (exactCalls : receipts.map Receipt.call = saplingCalls g p r)
    (accepted : ∀ q ∈ receipts, q.accepted = true) : SaplingVerified g p r alg := by
  constructor
  · intro i s found
    have row : (s,i) ∈ p.spends.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr found
    have hp : saplingSpendProof p r i s ∈ saplingCalls g p r := by
      simp only [saplingCalls, saplingCallsWithKey, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inl ⟨(s,i), row, by simp⟩)
    have hs : saplingSpendSignature r i s ∈ saplingCalls g p r := by
      simp only [saplingCalls, saplingCallsWithKey, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inl ⟨(s,i), row, by simp⟩)
    obtain ⟨q, qm, qa, qc⟩ := acceptedCall exactCalls accepted hp
    obtain ⟨t, tm, ta, tc⟩ := acceptedCall exactCalls accepted hs
    exact ⟨adapter.spendProof i s q found qm qa qc, adapter.spendSignature i s t found tm ta tc⟩
  · intro i o found
    have row : (o,i) ∈ p.outputs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr found
    have hp : saplingOutputProof p r i o ∈ saplingCalls g p r := by
      simp only [saplingCalls, saplingCallsWithKey, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨(o,i), row, rfl⟩)
    obtain ⟨q, qm, qa, qc⟩ := acceptedCall exactCalls accepted hp
    exact adapter.outputProof i o q found qm qa qc
  · have hb : saplingBindingCall g p r ∈ saplingCalls g p r := by
      simp [saplingCalls, saplingCallsWithKey, saplingBindingCall]
    obtain ⟨q, qm, qa, qc⟩ := acceptedCall exactCalls accepted hb
    exact adapter.binding q qm qa qc

/-- Verifier meaning is separate from the receipt adapter and retains each
signature's own message, including the binding site's empty-context message. -/
structure SaplingStatements (g : GroupOps) (p : SaplingPlan) (r : SaplingRepresentation)
    (prim : Primitives) (red : RedJubjubPrimitives) : Prop where
  spend : ∀ (i : Nat) (s : Spend), p.spends[i]? = some s →
    (∃ w, SpendMeaning g prim (r.spend s) w) ∧
    RedJubjub.SpendValid g red (r.spend s).rk s.auth.message s.auth.signature
  output : ∀ (i : Nat) (o : Output), p.outputs[i]? = some o → ∃ w, OutputMeaning g prim (r.output o) w
  binding : RedJubjub.BindingValid g red (saplingBindingKey g p r) p.binding.message p.binding.signature

private theorem sumWellFormed {g : GroupOps} (laws : GroupLaws g) (f : α → Point)
    (xs : List α) (valid : ∀ x ∈ xs, (f x).WellFormed) : (g.sum (xs.map f)).WellFormed := by
  induction xs with
  | nil => exact laws.identityWellFormed
  | cons x xs ih =>
    exact laws.addClosed _ _ (valid x (by simp))
      (ih (fun y hy => valid y (by simp [hy])))
 
theorem SaplingSource.bindingWellFormed {g p r}
    (source : SaplingSource g p r) (laws : GroupLaws g) :
    (saplingBindingKey g p r).WellFormed := by
  have spends := sumWellFormed laws (fun s => (r.spend s).cv) p.spends
    (fun s hs => (source.spendRepresentation s hs).cv.valid)
  have outputs := sumWellFormed laws (fun o => (r.output o).cv) p.outputs
    (fun o ho => (source.outputRepresentation o ho).cv.valid)
  exact laws.addClosed _ _ (laws.addClosed _ _ spends (laws.negClosed _ outputs))
    (laws.negClosed _ (laws.scaleClosed _ _ laws.valueBaseSubgroup.1))

theorem SaplingVerified.statements {g p r alg prim red}
    (v : SaplingVerified g p r alg) (source : SaplingSource g p r)
    (laws : GroupLaws g)
    (meaning : VerifierMeaning g alg prim red) : SaplingStatements g p r prim red := by
  constructor
  · intro i s found
    have src := source.spendRepresentation s (List.mem_of_getElem? found)
    have valid := v.spend i s found
    exact ⟨meaning.spend _ _ ⟨src.cv.valid, src.rk.valid⟩ ⟨src.cv.external, src.rk.external⟩ valid.1,
      meaning.authorization _ _ _ src.rk.valid valid.2⟩
  · intro i o found
    have src := source.outputRepresentation o (List.mem_of_getElem? found)
    exact meaning.output _ _ ⟨src.cv.valid, src.ephemeral.valid⟩
      ⟨src.cv.external, src.ephemeral.external⟩ (v.output i o found)
  · exact meaning.binding _ _ _ (source.bindingWellFormed laws) v.binding

/-- Extractor outputs belong to this plan and these receipts. The association
and no-equivocation premises are explicitly scoped to those two returns. -/
structure SaplingExtraction where
  proofs : SaplingPlan → List Receipt → Option Witnesses
  binding : SaplingPlan → List Receipt → Option (Fin jubjubR)
  paired : SaplingPlan → List Receipt → Witnesses → Fin jubjubR → Prop

structure SaplingExtractionLaws (g : GroupOps) (p : SaplingPlan) (r : SaplingRepresentation)
    (alg : Algorithms) (prim : Primitives) (red : RedJubjubPrimitives)
    (receipts : List Receipt) (e : SaplingExtraction) : Prop where
  proofs : SaplingVerified g p r alg → ∃ w, e.proofs p receipts = some w ∧
    Rows (fun s w => SpendMeaning g prim (r.spend s) w) p.spends w.spends ∧
    Rows (fun o w => OutputMeaning g prim (r.output o) w) p.outputs w.outputs
  binding : RedJubjub.BindingValid g red (saplingBindingKey g p r) p.binding.message p.binding.signature →
    ∃ k, e.binding p receipts = some k ∧
      g.scale 8 (saplingBindingKey g p r) = g.scale 8 (g.scale (Int.ofNat k.val) g.randomnessBase)
  associate : ∀ w k, e.proofs p receipts = some w → e.binding p receipts = some k → e.paired p receipts w k
  security : ∀ w k, e.proofs p receipts = some w → e.binding p receipts = some k → e.paired p receipts w k →
    ¬ DistinctValueOpenings g (saplingBindingKey g p r)
      (residual w.spends w.outputs p.source.owner.balance) (totalRandomness w.spends w.outputs) k

private theorem rowsMap {R : α → β → Prop} {xs : List α} {ys : List β} (h : Rows R xs ys)
    (f : α → γ) (k : β → γ) (same : ∀ x y, R x y → f x = k y) : xs.map f = ys.map k := by
  induction h with
  | nil => rfl
  | cons rel _ ih => simp only [List.map_cons, same _ _ rel, ih]

/-- Conditional hidden balance; the signed balance is the same owner delta
used in the binding key, including absent-delta-as-zero. No historical plan is
constructed and no chain installation is claimed. -/
theorem SaplingVerified.balance {g p r alg prim red receipts e}
    (v : SaplingVerified g p r alg) (statements : SaplingStatements g p r prim red)
    (laws : GroupLaws g) (extract : SaplingExtractionLaws g p r alg prim red receipts e)
    (spendBound : p.spends.length < 2^64) (outputBound : p.outputs.length < 2^64)
    (signed : SignedBalance p.source.owner.balance) :
    ∃ w, e.proofs p receipts = some w ∧ p.source.owner.balance = w.net := by
  obtain ⟨w, pw, sw, ow⟩ := extract.proofs v
  obtain ⟨k, pk, cleared⟩ := extract.binding statements.binding
  have sm := rowsMap sw (fun s => (r.spend s).cv) (fun x => g.valueCommit x.value x.valueRandomness)
    (fun _ _ h => h.2.2.valueCommitment)
  have om := rowsMap ow (fun o => (r.output o).cv) (fun x => g.valueCommit x.value x.valueRandomness)
    (fun _ _ h => h.2.2.valueCommitment)
  have key : saplingBindingKey g p r = g.commitInt (residual w.spends w.outputs p.source.owner.balance)
      (totalRandomness w.spends w.outputs) := by
    unfold saplingBindingKey
    rw [sm, om, bindingKey_residual laws]
  have modular : residual w.spends w.outputs p.source.owner.balance % (jubjubR : Int) = 0 := by
    by_cases zero : residual w.spends w.outputs p.source.owner.balance % (jubjubR : Int) = 0
    · exact zero
    · exact (extract.security w k pw pk (extract.associate w k pw pk)
        (distinctOpenings_of_nonzero laws _ _ _ _ key k cleared zero)).elim
  have ns : w.spends.length < 2^64 := by
    have same := congrArg List.length sm
    simp only [List.length_map] at same
    exact same ▸ spendBound
  have no : w.outputs.length < 2^64 := by
    have same := congrArg List.length om
    simp only [List.length_map] at same
    exact same ▸ outputBound
  have zero := residual_eq_zero_of_mod w.spends w.outputs p.source.owner.balance ns no signed modular
  exact ⟨w, pw, (Int.sub_eq_zero.mp zero).symm⟩

end Zcash.Experimental.NU8.Authorization.Shielded
