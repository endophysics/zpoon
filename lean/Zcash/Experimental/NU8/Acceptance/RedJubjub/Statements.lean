module

public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Source
public import Zcash.Primitives.RedJubjub.Protocol

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.RedJubjub

open Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Validation.Historical.SaplingAuthorization
open Authorization.Shielded

abbrev red := Zcash.Primitives.RedJubjub.profile

def algorithms (p : MixedShielded.Primitives) : Algorithms where
  spendProof key row bytes := key = spendKey ∧ p.saplingSpendProof [row.map encodeBase] bytes
  outputProof key row bytes := key = outputKey ∧ p.saplingOutputProof [row.map encodeBase] bytes
  spendAuthorization := Zcash.Pools.Sapling.Statement.RedJubjub.SpendValid group red
  bindingAuthorization := Zcash.Pools.Sapling.Statement.RedJubjub.BindingValid group red

structure ProofMeaning (p : MixedShielded.Primitives) (prim : Primitives) : Prop where
  spend : ∀ (i : SpendInputs) proof, i.Domain → i.Admitted group →
    p.saplingSpendProof [i.instanceValues.map encodeBase] proof → ∃ w, SpendMeaning group prim i w
  output : ∀ (i : OutputInputs) proof, i.Domain → i.Admitted group →
    p.saplingOutputProof [i.instanceValues.map encodeBase] proof → ∃ w, OutputMeaning group prim i w

private theorem raw {key : Point} (wf : key.WellFormed) (site : Site)
    (msg : Zcash.Primitives.Blake2b256.Digest) (sig : ByteArray)
    (valid : Zcash.Primitives.RedJubjub.verify site.crypto key.representation.toWireBytes msg.val sig = true) :
    Zcash.Pools.Sapling.Statement.RedJubjub.Valid group red site.crypto.base key msg sig := by
  let u : Use := ⟨⟨key,wf⟩,msg,sig⟩
  exact (u.verify_iff site).mp ((u.verify_raw site).symm.trans valid)

private theorem foldDomain (xs : List Point) (valid : ∀ x ∈ xs, x.WellFormed) :
    (group.sum xs).WellFormed := by
  induction xs with
  | nil => exact Jubjub.laws.identityWellFormed
  | cons x xs ih =>
    exact Jubjub.laws.addClosed _ _ (valid x (by simp)) (ih (fun y hy => valid y (List.mem_cons_of_mem _ hy)))

private theorem bindingDomain {b : SaplingPlan} {rep}
    (spends : ∀ s ∈ b.spends, SpendSource group (saplingSharedAnchor b) s.effect (rep.spend s))
    (outputs : ∀ o ∈ b.outputs, OutputSource group o.effect (rep.output o)) :
    (saplingBindingKey group b rep).WellFormed := by
  have ss : (group.sum (b.spends.map fun s => (rep.spend s).cv)).WellFormed := by
    apply foldDomain
    intro x h
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp h
    exact (spends s mem).cv.valid
  have os : (group.sum (b.outputs.map fun o => (rep.output o).cv)).WellFormed := by
    apply foldDomain
    intro x h
    obtain ⟨o,mem,rfl⟩ := List.mem_map.mp h
    exact (outputs o mem).cv.valid
  exact Jubjub.laws.addClosed _ _ (Jubjub.laws.addClosed _ _ ss (Jubjub.laws.negClosed _ os))
    (Jubjub.laws.negClosed _ (Jubjub.laws.scaleClosed _ _ Jubjub.laws.valueBaseSubgroup.1))

/-- The legacy generic readback is still mandatory. Here it gives the same
canonical fields checked against original encodings and the binding fold,
while the only predicate supplied on the four Sapling roles is Groth16.
No external statement or signature interpretation premise is accepted. -/
theorem checked_statements {p : MixedShielded.Primitives} {prim i j e b}
    (source : j.bundle = .sapling b) (associated : MixedShielded.association (.modern j) e = true)
    (checked : Checked i (.modern j) e)
    (proofs : ProofMeaning p prim)
    (residual : ∀ r ∈ e.receipts, r.accepted = true → (remaining p).meaning (.modern j) r.call) :
    ∃ rep : SaplingRepresentation, SaplingVerified group b rep (algorithms p) ∧
      SaplingStatements group b rep prim red := by
  have assoc : checkSapling e.derived b e.receipts = true := by
    simpa [MixedShielded.association, Answer.checked,source] using associated
  obtain ⟨rep,calls,_,spends,outputs⟩ := checkSapling_sound _ _ _ assoc
  have pool : (MixedShielded.Job.modern j).pool = .sapling := by simp [MixedShielded.Job.pool,source]
  have consumes := fun (r : Receipt) (mem : r ∈ e.receipts) (ok : r.accepted = true) =>
    checked.meaning mem (residual r mem ok)
  have adapter : SaplingAdapter group b rep (algorithms p) e.receipts := by
    constructor
    · intro n s r hit mem ok call
      have meaning := consumes r mem ok
      rw [call] at meaning
      exact ⟨rfl, by simpa [MixedShielded.Primitives.meaning,pool,saplingSpendProof,primitives] using meaning⟩
    · intro n s r hit mem ok call
      have meaning := consumes r mem ok
      rw [call] at meaning
      exact raw (spends s (List.mem_of_getElem? hit)).rk.valid (.spend n) _ _ (by
        simpa [MixedShielded.Primitives.meaning,pool,saplingSpendSignature,primitives,Site.crypto] using meaning)
    · intro n o r _ mem ok call
      have meaning := consumes r mem ok
      rw [call] at meaning
      exact ⟨rfl, by simpa [MixedShielded.Primitives.meaning,pool,saplingOutputProof,primitives] using meaning⟩
    · intro r mem ok call
      have meaning := consumes r mem ok
      rw [call] at meaning
      exact raw (bindingDomain spends outputs) .binding _ _ (by
        simpa [MixedShielded.Primitives.meaning,pool,saplingBindingCall,saplingBindingCallWithKey,
          primitives,Site.crypto] using meaning)
  have v := saplingVerified_of_receipts adapter calls (List.all_eq_true.mp checked.native)
  refine ⟨rep,v,?_,?_,v.binding⟩
  · intro n s hit
    have rel := spends s (List.mem_of_getElem? hit)
    exact ⟨proofs.spend _ _ ⟨rel.cv.valid,rel.rk.valid⟩ ⟨rel.cv.external,rel.rk.external⟩
      (v.spend n s hit).1.2,(v.spend n s hit).2⟩
  · intro n o hit
    have rel := outputs o (List.mem_of_getElem? hit)
    exact proofs.output _ _ ⟨rel.cv.valid,rel.ephemeral.valid⟩ ⟨rel.cv.external,rel.ephemeral.external⟩
      (v.output n o hit).2

/-- Conditional only: the original site messages and fold are unchanged, and
witness association, extractability, commitment security and range premises
remain explicit. This is not a native Groth16 security theorem. -/
theorem conditional_balance {p b rep prim receipts e}
    (verified : SaplingVerified group b rep (algorithms p))
    (statements : SaplingStatements group b rep prim red)
    (extract : SaplingExtractionLaws group b rep (algorithms p) prim red receipts e)
    (spends : b.spends.length < 2^64) (outputs : b.outputs.length < 2^64)
    (signed : SignedBalance b.source.owner.balance) :
    ∃ w, e.proofs b receipts = some w ∧ b.source.owner.balance = w.net :=
  verified.balance statements Jubjub.laws extract spends outputs signed

theorem conditional_public_balance {p b rep prim receipts e prepared plan i tx r v s bs}
    (source : RedPallas.ModernSource prepared plan i tx r v s bs)
    (present : v.shielded.sapling = some b.source)
    (verified : SaplingVerified group b rep (algorithms p))
    (statements : SaplingStatements group b rep prim red)
    (extract : SaplingExtractionLaws group b rep (algorithms p) prim red receipts e)
    (spends : b.spends.length < 2^64) (outputs : b.outputs.length < 2^64) :
    ∃ w, e.proofs b receipts = some w ∧ Fees.delta v.envelope 2 = w.net := by
  obtain ⟨balance,signed⟩ := modern_balance source present
  obtain ⟨w,read,net⟩ := conditional_balance verified statements extract spends outputs signed
  exact ⟨w,read,balance.symm.trans net⟩

/-- Narrow specialization: only the derived V7 Spend and Binding bases (and
separately the value base in the fold) are imported, not Sapling Pedersen. -/
theorem CheckedInputs.protocolSignature {i j e w} {x : Inputs w} (h : CheckedInputs i j e x)
    {site : Site} {u : Use} (mem : Step.signature site u ∈ x.steps) :
    Zcash.Primitives.RedJubjub.ProtocolValid site.crypto u.key.val u.message.val u.signature :=
  (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff _ _ _ _).mp
    ((Use.verify_iff _ _).mpr (h.valid _ mem))

theorem Inputs.protocolBinding {w : Wire} (x : Inputs w) :
    ∃ base, Zcash.Primitives.Jubjub.GroupHash.findGroupHash Zcash.Primitives.Jubjub.GroupHash.cvDomain
      "v".toUTF8 = some base ∧ x.bindingPoint = group.add
        (group.add (group.sum (x.spends.map fun s => s.val.cv)) (group.neg (group.sum (x.outputs.map (·.cv)))))
        (group.neg (group.scale w.balance base)) :=
  Zcash.Primitives.RedJubjub.bindingKey_protocol _ _ _

end Zcash.Experimental.NU8.Acceptance.RedJubjub
