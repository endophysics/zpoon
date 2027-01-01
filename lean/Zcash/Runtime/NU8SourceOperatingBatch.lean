module

public import Zcash.Runtime.NU8SourceSupply
import all Zcash.Runtime.NU8LocalBatchSupply
import all Zcash.Runtime.NU8BatchWire
import all Zcash.Runtime.NU8BatchWireTrace
import all Zcash.Runtime.NU8SelectedEvidence
import all Zcash.Experimental.NU8.Acceptance.BatchEvidence
import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Runtime.NU8SourceOperating
open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity NU8AttemptCapacity
open NU8LocalBatch NU8BatchWire Parallel.SpendBatch Authorization.Shielded

private theorem actionLayout {m check j owner} {input : NU8SelectedEvidence.ActionInput check j}
    (material : NU8SelectedEvidence.Material m j input.prepared.bindingPoint.representation (input.residual owner).calls) :
    MixedShielded.association j (.localAction (input.evidence owner)) = true := by
  cases j with
  | old row pool => cases pool <;> exact material.layout.readback
  | modern j => exact material.layout.readback

private theorem saplingLayout {m keys j owner} {input : NU8SelectedEvidence.SaplingInput keys j}
    (material : NU8SelectedEvidence.Material m j input.valid.bindingKey input.valid.calls) :
    MixedShielded.association j (.localSapling (input.evidence owner)) = true := by
  cases j with
  | old row pool => cases pool <;> exact material.layout.readback
  | modern j => exact material.layout.readback

private theorem groupLayout {bp check m} (g : Parallel.SpendBatch.Group bp)
    (input : NU8SelectedEvidence.ActionInput check (.modern g.modern))
    (material : NU8SelectedEvidence.Material m (.modern g.modern) input.prepared.bindingPoint.representation
      (input.residual (actionOwner bp g.position)).calls) (eligible : Batch.eligible g = true) :
    Nonempty (GroupSlot check g) := by
  let a := input.residual (actionOwner bp g.position)
  have lay : SourceArguments.modernAction g.bundle a.bindingKey a.calls := by
    simpa [SourceArguments.Layout,g.bundleAt,a,LocalActionCheck.Residual.bindingKey,NU8SelectedEvidence.ActionInput.residual]
      using material.layout
  obtain ⟨flags,rows,flagsAt,shape,pointRows,_,same⟩ := lay
  rw [g.calls] at same
  have ⟨proofAt,tail⟩ := List.cons.inj same
  have split := congrArg List.reverse tail
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] at split
  obtain ⟨bindingAt,spendsAt⟩ := List.cons.inj split
  have spends : a.spendCalls = g.members.map Member.call := by
    simpa only [List.reverse_reverse] using congrArg List.reverse spendsAt
  have aligned : Batch.Residual.associated g (Batch.localBatchView a) = true := by
    simp [Batch.Residual.associated,Batch.localBatchView,proofAt,bindingAt,flagsAt,shape,pointRows,
      Batch.Residual.proofCall,Batch.Residual.bindingCall]
  have widths : 0 < g.members.length ∧ g.members.length ≤ 16 := by
    simpa [Batch.eligible,List.isEmpty_eq_false_iff,List.length_pos_iff] using eligible
  have base : ∀ member ∈ g.members, Zcash.Primitives.RedPallas.Valid .spendAuth
      member.key.toWireBytes member.message.val member.signature := by
    intro member seen
    apply (Member.individual_iff _).mp
    have callAt : member.call ∈ a.spendCalls := spends.symm ▸ List.mem_map_of_mem seen
    exact NU8SelectedEvidence.actionSpendCalls input.spends member.call callAt
  have keys : ∀ member ∈ g.members, member.ActionKeyAdmitted := by
    intro member seen
    obtain ⟨i,atMember⟩ := List.getElem?_of_mem seen
    rw [g.member_at] at atMember
    cases atAction : g.bundle.actions[i]? with
    | none => simp [atAction] at atMember
    | some act =>
      have same : Member.ofAction i act = member := by simpa [atAction] using atMember
      have rowAt : ∃ row, rows[i]? = some row := by
        have lt := List.getElem?_eq_some_iff.mp atAction |>.1
        rw [actionRowsValid_length pointRows] at lt
        exact ⟨_,List.getElem?_eq_getElem lt⟩
      obtain ⟨row,atRow⟩ := rowAt
      have validRow := actionRowsValid_at pointRows atAction atRow
      have nonzero : act.effect.rk ≠ 0 := by
        unfold actionRowValid at validRow
        split at validRow
        · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp validRow).1).2 |> bne_iff_ne.mp
        · cases validRow
      obtain ⟨vk,nonce,s,encoded,_⟩ := base member seen
      refine ⟨vk,(Zcash.Primitives.Pallas.decodeBytes_iff _ _).mpr encoded.keyCanonical,?_⟩
      intro identity
      subst vk
      apply nonzero
      have wire : act.effect.rk.toWireBytes = (0 : Zcash.Types.Hash32).toWireBytes := by
        simpa [← same,Member.ofAction] using encoded.keyCanonical.symm
      simpa using congrArg Zcash.Types.Hash32.ofWireBytes wire
  exact ⟨⟨⟨input,actionLayout material⟩,⟨widths.1,widths.2,keys,fun member seen => by
    obtain ⟨_,_,_,encoded,_⟩ := base member seen
    exact encoded.signatureWidth⟩,aligned,spends⟩⟩

/-- The selected plan produces its own typed slots. Eligible groups consume
local proof/Binding and the ordered SpendAuth roster, without an individual
checker invocation or a manufactured aggregate certificate. -/
theorem batchSources {m check bp limits} {p : NU8Acceptance.Providers}
    (realization : NU8SelectedEvidence.Realization m p.localSapling (some check) bp.mixed) :
    Sources check p.localSapling bp limits := by
  constructor
  · intro i j _ atJob _ covered _
    obtain ⟨input,material⟩ := realization.action i j check atJob rfl covered
    exact ⟨⟨input,actionLayout (by exact material)⟩⟩
  · intro i j r g _ built covered group
    have selected : (select bp i).filter Batch.eligible = some g := by
      simp only [requestLocalAction,covered,↓reduceIte,Except.ok.injEq] at built
      subst r
      exact group
    have eligible := (Option.filter_eq_some_iff.mp selected).2
    have action : LocalActionCheck.covers (.modern g.modern) = true := by
      simp [LocalActionCheck.covers,MixedShielded.Job.pool,g.bundleAt,g.ironwood]
    obtain ⟨input,material⟩ := realization.action g.position (.modern g.modern) check (Batch.group_at g) rfl action
    exact groupLayout g input material eligible
  · intro i j _ k atJob _ uncovered keys
    have pool : j.pool = .sapling := by simpa [LocalActionCheck.covers] using uncovered
    obtain ⟨input,material⟩ := realization.sapling i j k atJob keys pool
    exact ⟨⟨input,saplingLayout material⟩⟩

private def nativeSlotsEmpty {live p check h lock bp limits native trace full}
    (profile : NU8SourceSupply.LocalProfile p check) :
    NativeSlots live (h := h) lock bp p.localSapling limits native trace full := by
  refine ⟨fun _ => 0,?_,?_⟩
  · intro rows _
    simp [NU8Framing.permits]
  · intro i j slot packet _ _ _ atJob built sent _ _
    by_cases covered : LocalActionCheck.covers j = true
    · simp [requestLocalAction,covered] at built
      subst slot
      cases sent
    · have sapling : j.pool = .sapling := by simpa [LocalActionCheck.covers] using covered
      simp [requestLocalAction,covered,request,profile.keys_eq,sapling,pure,Except.pure] at built
      subst slot
      cases sent

/-- Only the installed token, admitted entropy and reached diagnostic writes
are external to the selected batch's pure proof and signature computation. -/
structure BatchWireEffects (live : NU8Capacity.World → Prop) {h : NU8BatchOwner.Handle} (lock : NU8BatchOwner.LockModel h)
    {bp : Parallel.Plan} (token : NU8BatchOwner.Token bp) (mode : Mode)
    (observe : NU8LocalAction.Observer) (log : NU8LocalSapling.Trace) (s : NU8Capacity.World) where
  owner : NU8BatchOwner.LocalOperations live lock token
  ready : NU8BatchOwner.Idle lock token mode s
  session : bp.owner.session = h.session
  diagnostics : NU8LocalBatch.Diagnostics live lock observe log

/-- Construct the selected local wire supply instead of treating wire or
collector success as host availability. -/
@[no_expose] def BatchWireEffects.supply {live p check h lock bp token mode observe log limits native trace full s m}
    (io : BatchWireEffects live (h := h) lock (bp := bp) token mode observe log s)
    (profile : NU8SourceSupply.LocalProfile p check)
    (realization : NU8SelectedEvidence.Realization m p.localSapling (some check) bp.mixed) :
    Supply live lock token mode check p.localSapling observe log limits native trace full s :=
  ⟨io.owner,io.ready,io.session,io.diagnostics,batchSources realization,nativeSlotsEmpty profile⟩

end Zcash.Runtime.NU8SourceOperating
