module

public import Zcash.Experimental.NU8.Authorization.Shielded.CompositionProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Transaction.V7.Shielded
open Zcash.Pools.Sapling.Statement.Coordinates (group)

variable {p q plan j x r v roots s bs answers}

private theorem Planned.present (h : Planned p q plan j x r v roots s bs) {b}
    (mem : b ∈ bs) : b.required ∈ required v := by
  rw [← h.inventory.owners]
  exact List.mem_map.mpr ⟨_,mem,rfl⟩

private theorem Planned.source (h : Planned p q plan j x r v roots s bs) :
    ∃ c, Source c v.shielded := by
  have src := h.bound.computation.ready.original.shielded
  rw [h.bound.view] at src
  exact ⟨_,src⟩

private theorem Planned.saplingPresent (h : Planned p q plan j x r v roots s bs) {b}
    (mem : Bundle.sapling b ∈ bs) : v.shielded.sapling = some b.source := by
  have pres := h.present mem
  simp [required,Bundle.required] at pres
  exact pres

private theorem Planned.protocolPresent (h : Planned p q plan j x r v roots s bs) {b}
    (mem : Bundle.protocol b ∈ bs) : v.shielded.protocol b.pool = some b.source := by
  have pres := h.present mem
  cases pool : b.pool <;> simp [required,Bundle.required,pool,Projection.protocol] at pres ⊢ <;> exact pres

/-- The accounting link is independent of receipt meaning, group laws,
extraction or the computational binding of the commitment scheme. -/
theorem Planned.balance (h : Planned p q plan j x r v roots s bs) {b} (mem : b ∈ bs) :
    b.owner.balance = Fees.delta v.envelope b.typeId := by
  obtain ⟨_,sap,orchard,ironwood⟩ := h.accounting.1
  cases b with
  | sapling b => rw [h.saplingPresent mem] at sap; exact sap
  | protocol b =>
    have hit := h.protocolPresent mem
    cases pool : b.pool with
    | orchard =>
      rw [pool,Projection.protocol] at hit
      rw [hit] at orchard
      rw [Bundle.typeId,pool]; exact orchard
    | ironwood =>
      rw [pool,Projection.protocol] at hit
      rw [hit] at ironwood
      rw [Bundle.typeId,pool]; exact ironwood

/-- No premise about the success of the original source bundle. All exact
arguments, owner, records and represented fields precede primitive meaning. -/
theorem Planned.sapling (h : Planned p q plan j x r v roots s bs) (covered : Covered plan answers)
    {b} (mem : Bundle.sapling b ∈ bs) :
    ∃ a ∈ answers, a.job = job q.parent.economics.cut s (.sapling b) ∧
      ∃ rep, SaplingSource group b rep ∧
        a.receipts.map Receipt.call = saplingCalls group b rep ∧
        (saplingBindingKey group b rep).representation = a.derived ∧
        (∀ alg, SaplingAdapter group b rep alg a.receipts → SaplingVerified group b rep alg) := by
  obtain ⟨a,ma,eq,checked,accepted⟩ := h.coverage covered mem
  rw [Answer.checked,eq,job] at checked
  obtain ⟨rep,calls,key,spends,outputs⟩ := checkSapling_sound _ b _ checked
  refine ⟨a,ma,eq,rep,?_,calls,key,fun _ adapter => saplingVerified_of_receipts adapter calls accepted⟩
  obtain ⟨_,source⟩ := h.source
  have hit := h.saplingPresent mem
  have src := source.sapling
  rw [hit,SelectionSpec] at src
  obtain ⟨effects,proofs,sites,outs,outProofs,binding⟩ := h.inventory.layout _ mem
  have localAt : ∀ (i : Nat) (sp : Spend), b.spends[i]? = some sp →
      sp.auth.site.owner = b.source.owner ∧ sp.auth.site.role = .spend i sp.effect.span sp.proof ∧
      b.source.body.auth.spendSigs[i]? = some sp.auth.site.record := by
    intro i sp atSpend
    have effect : b.source.body.effects.spends[i]? = some sp.effect := by
      rw [← effects,List.getElem?_map,atSpend]; rfl
    obtain ⟨proof,sig,atProof,atSig,atSite⟩ := (source.saplingSites hit).2.2.1 i _ effect
    rw [← proofs,List.getElem?_map,atSpend] at atProof
    rw [← sites,List.getElem?_map,atSpend] at atSite
    simp only [Option.map_some,Option.some.injEq] at atProof atSite
    rw [atSite,atProof]; exact ⟨rfl,rfl,atSig⟩
  refine ⟨effects,outs,proofs,outProofs,?_,by rw [binding]; rfl,?_,by rw [binding]; rfl,
    fun i sp found => (localAt i sp found).2.1,by rw [binding]; rfl,?_,spends,outputs⟩
  · have length := congrArg List.length effects
    simp only [List.length_map] at length
    have signatures := src.2.cardinality.2.1
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map]
    cases found : b.spends[i]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp found
      rw [List.getElem?_eq_none (by omega)]; rfl
    | some sp => exact (localAt i sp found).2.2.symm
  · intro sp member
    obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp member
    exact (localAt i sp found).1
  · intro empty
    obtain ⟨_,_,_,_,anchor,_⟩ := src.2.2.2
    rw [Sapling.AnchorSpec, ← effects,empty] at anchor
    exact anchor.1

/-- The adapter is reconstructed from this receipt's checked matrix. The
remaining representation premise concerns decoding and binding-key folding,
not the source owner, aggregate association, coverage, or validity. -/
theorem Planned.actions (h : Planned p q plan j x r v roots s bs) (covered : Covered plan answers)
    {b} (mem : Bundle.protocol b ∈ bs) :
    ∃ a ∈ answers, a.job = job q.parent.economics.cut s (.protocol b) ∧
      ∃ flags rows, b.source.body.effects.flags = some flags ∧
        actionRowsValid b flags b.actions rows = true ∧
        let adapter := actionAdapterFromRows rows a.derived
        a.receipts.map Receipt.call = b.calls adapter ∧
        (∀ raw, ActionReceiptMeaning raw b.pool a.receipts → ActionRawVerified raw adapter b) ∧
        (∀ g inputs anchor raw sem, ActionRepresentation g adapter b inputs anchor flags →
          ActionReceiptMeaning raw b.pool a.receipts → ActionVerifierMeaning raw sem adapter b inputs →
          ActionVerified g adapter sem b inputs anchor flags) := by
  obtain ⟨a,ma,eq,checked,accepted⟩ := h.coverage covered mem
  simp only [Answer.checked,eq,job] at checked
  obtain ⟨flags,rows,flagsAt,_,flagsShape,valid,calls,_⟩ := checkAction_sound checked
  refine ⟨a,ma,eq,flags,rows,flagsAt,valid,calls,
    fun _ truth => actionRawVerified_of_receipts calls accepted truth, ?_⟩
  intro g inputs anchor raw sem representation truth meaning
  apply actionVerified_of_receipts _ calls accepted truth meaning
  obtain ⟨_,source⟩ := h.source
  have src := source.protocol b.pool
  rw [h.protocolPresent mem,SelectionSpec] at src
  obtain ⟨effects,sites,binding⟩ := h.inventory.layout _ mem
  have length := congrArg List.length effects
  simp only [List.length_map] at length
  have owner := src.1
  have size := h.counts _ (h.present mem)
  refine ⟨representation,?_,effects,sites,binding,length.trans src.2.cardinality.1.symm,
    ?_,flagsAt,flagsShape,?_⟩
  · rw [owner.2.1]; exact owner
  · rw [length]; exact ⟨src.2.2.1.1,size⟩
  · rw [length]; exact src.2.cardinality.2

end Zcash.Experimental.NU8.Authorization.Shielded
