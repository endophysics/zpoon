import Zcash.Runtime.Historical.MonetaryPublication

namespace Downstream.MonetaryPublication

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Chain.Historical.Monetary Zcash.Runtime.Historical.BranchProbe
open Zcash.Primitives
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Validation.Historical.Ironwood

/-- Read the accounting of the actual worker return, with the original
receipt-free Action and local Sapling selections still in the fresh trace. -/
theorem full_local_selected
    {p providers realize sprout limit book key result keys base primitives notes witnesses subsequent oldEdges oldInventory}
    (laws : LocalIOExchanges p providers (replayBackend providers realize) .fullLocal)
    (keysSelected : providers.localSapling = some keys)
    (pedersen : p.pedersen = tree) (hash : p.blake = Blake2b256.hash)
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active oldEdges oldInventory)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (before : RetainedProofs p LocalDecision.check .fullLocal providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book,
      RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (withinCut : book.current.active.records.length - key.ancestor ≤ oldEdges.length)
    (ran : Returned (publishRetained providers limit realize sprout (standaloneAction .fullLocal) book key) result)
    (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    (selection : ExtractionChoice p primitives (FullLocalReplay extract))
    (security : ∀ e, ReplayScope book key result e → ReplayEdgeSecurity cut incumbent key result selection e) :
    ∃ (selected : Tip) (prior fresh : List Edge) (live : Inventory),
      ∃ source : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
        base (Inventory.initial notes) result.book.current.active (prior ++ fresh) live,
      Greatest book.tips book.limits book.current.active selected ∧
      Matches result.book.current.active selected.path ∧
      source.trace.take prior.length = incumbent.trace.take prior.length ∧
      (∀ block ∈ source.trace.drop prior.length, selection.Chosen block.selected ∧
        ∃ member, FullLocalSelected (extract block.edge member) block.selected) ∧
      (∀ block ∈ source.trace, ReplaySelected block.selected) ∧
      PoolAgreement base.state (Inventory.initial notes) result.book.current.active.state live (skippedValue (prior ++ fresh)) ∧
      ((∀ edge ∈ prior ++ fresh, SproutFrozen edge.result.commitments.projection.block) →
        CutAgreement base.state (Inventory.initial notes) result.book.current.active.state live (skippedValue (prior ++ fresh))) ∧
      assetValue result.book.current.active.state live + skippedValue (prior ++ fresh) =
        assetValue base.state (Inventory.initial notes) + scheduledIssuance base.state result.book.current.active.state +
          seedCredit base.state result.book.current.active.state := by
  obtain ⟨selected, _, prior, _, _, fresh, live, kept, source, _, work, agreement, _, _, _, _, _, _, fixed, retains, opens,
      verified, agree, value⟩ :=
    publishFullLocal laws keysSelected pedersen hash cut incumbent old before contenders withinCut ran success extract selection security
  exact ⟨selected, prior, fresh, live, source, work, agreement, retains.trans fixed,
    fun block mem => ⟨opens block mem, (opens block mem).authorizedAt⟩, verified, agree,
    source.history.frozenAgreement cut.openings.valid,
    by simpa only [source.history.loss_zero, Int.add_zero] using value⟩

open Zcash.Validation.Historical (StateInvariant) in
/-- Monetary publication and local state installation come from one return
of the joint Pedersen worker, with the original secure-cut premises. -/
theorem pedersen_joint_selected
    {p providers extended profile localSprout limit book key result keys base primitives notes witnesses subsequent oldEdges oldInventory}
    (joint : providers.state = {trees := true, recovery := true})
    (laws : LocalIOExchanges p providers (replayBackend providers
      (withPedersenChecks none profile localSprout (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) ∘
        withState providers.state (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) ∘ extended)) .fullLocal)
    (keysSelected : providers.localSapling = some keys)
    (pedersen : p.pedersen = tree) (hash : p.blake = Blake2b256.hash)
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active oldEdges oldInventory)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (before : RetainedProofs p LocalDecision.check .fullLocal providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book, RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (withinCut : book.current.active.records.length - key.ancestor ≤ oldEdges.length)
    (ran : Returned (publishRetained providers limit
      (withPedersenChecks none profile localSprout (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) ∘
        withState providers.state (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) ∘ extended)
      (localSprout || providers.state.trees) (standaloneAction .fullLocal) book key) result)
    (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    (selection : ExtractionChoice p primitives (FullLocalReplay extract))
    (security : ∀ e, ReplayScope book key result e → ReplayEdgeSecurity cut incumbent key result selection e) :
    Published key result incumbent ReplaySelected selection.Chosen ∧
      ∃ tip common fresh, key = ticket book tip ∧
        rewind book.current.generation book.current.active (handles book tip) = .ok common ∧
        Suffix common fresh result.book.current.active ∧
        ∀ e ∈ fresh, LocalStateObserved p providers.state (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) e ∧
          (StateInvariant e.before → Installation e) := by
  have enabled : providers.state.enabled = true := by simp [joint, Zcash.Validation.Historical.LocalState.Mode.enabled]
  exact publishFullLocalState_of_authorizer (fun _ => pedersenState_authorizer enabled) (fun trees => by simp [trees])
    laws keysSelected pedersen hash cut incumbent old before contenders withinCut ran success extract selection security

open Zcash.Validation.Historical in
/-- A fresh row exposed above must be the certified provider's projection
and carry its paired Binding return, not just have the same public net. -/
theorem selected_sapling_return {p primitives book key result keys}
    {extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e}
    {selection : ExtractionChoice p primitives (FullLocalReplay extract)}
    {e i tx ws} {family : SelectedFamily p primitives e}
    (member : ReplayScope book key result e) (chosen : selection.Chosen family)
    (atTx : e.result.commitments.projection.block.transactions[i]? = some tx)
    (present : semanticHasSaplingBundle tx = true)
    (row : family.authorized.openings.sapling.selected i = some ws) :
    let security := (extract e member).sapling
    ∃ site : SaplingGroth16.LocalSite keys, site.job.txIndex = i ∧
      site.Original e.result.checked.scope e.source.raw ∧
      security.returns.proofs (SaplingCircuit.selected security.matrices) site.transcript = some ws ∧
      ∃ k, security.returns.binding site.transcript = some k ∧ security.returns.paired site.transcript ws k := by
  obtain ⟨_, out, same, _, _, authorized, rfl⟩ := chosen.authorizedAt
  obtain ⟨actual, recorded, used⟩ := authorized.saplingSite atTx present
  have eq : ws = actual := Option.some.inj (row.symm.trans recorded)
  subst ws
  obtain ⟨_, site, _, _, _, opened, returned, bound⟩ := used.certified
  exact ⟨site, opened.selected.owner, same ▸ opened.selected.original, returned, bound⟩

/-- Works for the supplied incumbent, a restricted prefix, and the newly
published source. A post-cut creator must be in the spender's own prefix. -/
theorem selected_creator {p primitives base notes authority tip edges live}
    (source : ExtractedSuffix p primitives authority base (Inventory.initial notes) tip edges live)
    {s : Spend} (member : s ∈ live.spends) (positive : 0 < s.value)
    {id : Occurrence} (origin : s.origin = some id)
    (postCut : (id.pool.commitments (occurrences base)).length ≤ id.position) :
    ∃ parent earlier current,
      ∃ (prior : ExtractedSuffix p primitives authority base (Inventory.initial notes) parent earlier current)
        (block : OpenedBlock p primitives) (later : List (OpenedBlock p primitives)) (n : Note),
        source.trace = prior.trace ++ block :: later ∧ s ∈ block.batch.spends ∧ n ∈ current.creations ∧
        s.Matches n ∧ n.occurrence = id ∧ SelectedCreation prior.openingAt n (authority id) := by
  rcases source.selectedSpends member positive with initial | ⟨parent, earlier, current, prior, block, later, n,
      trace, spent, created, link⟩
  · exact (List.not_mem_nil initial).elim
  · have same := Option.some.inj (link.opened.matched.1.symm.trans origin)
    subst id
    exact ⟨parent, earlier, current, prior, block, later, n, trace, spent, created,
      link.opened.matched, rfl, link.creator postCut⟩

/-- An earlier joint finisher may have selected local Sapling before
NU6.3. Its own accepted record can be the boundary of the secure suffix;
no receipt for that earlier locally checked proof is manufactured. -/
example {p providers realize sprout limit book key result keys parent issued input edgeResult primitives notes witnesses subsequent}
    (laws : LocalIOExchanges p providers (replayBackend providers realize) .fullLocal)
    (keysSelected : providers.localSapling = some keys)
    (pedersen : p.pedersen = tree) (hash : p.blake = Blake2b256.hash)
    (prior : RetainedProofs p LocalDecision.check .fullLocal (some keys) parent)
    (localCut : LocalProofObserved p LocalDecision.check .fullLocal (some keys)
      ⟨issued, input, parent.state, edgeResult⟩)
    (saplingRoot : Zcash.Validation.Historical.SaplingTreeValidation.InitialRootAgreement p.pedersen edgeResult.after.profile)
    (modernRoot : Zcash.Validation.Historical.NoteTreeValidation.InitialRootAgreement p.sinsemilla)
    (boundary : CutBoundary primitives ⟨edgeResult.after, ⟨issued, input, parent.state, edgeResult⟩ :: parent.records⟩ notes witnesses)
    (atCut : book.current.active = ⟨edgeResult.after, ⟨issued, input, parent.state, edgeResult⟩ :: parent.records⟩)
    (contenders : ∀ tip ∈ eligible book,
      RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (withinCut : book.current.active.records.length ≤ key.ancestor)
    (ran : Returned (publishRetained providers limit realize sprout (standaloneAction .fullLocal) book key) result)
    (success : result.status = .published) :
    let cut := CertifiedCut.ofRetained (RetainedProofs.step prior localCut) saplingRoot modernRoot boundary
    let incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      ⟨edgeResult.after, ⟨issued, input, parent.state, edgeResult⟩ :: parent.records⟩
      (Inventory.initial notes) book.current.active [] (Inventory.initial notes) := atCut.symm ▸ .here
    ∀ extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e,
    ∀ selection : ExtractionChoice p primitives (FullLocalReplay extract),
    (∀ e, ReplayScope book key result e → ReplayEdgeSecurity cut incumbent key result selection e) →
    Published key result incumbent ReplaySelected selection.Chosen := by
  intro cut incumbent extract selection security
  have before : RetainedProofs p LocalDecision.check .fullLocal providers.localSapling book.current.active := by
    rw [keysSelected, atCut]
    exact .step prior localCut
  have old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected := by
    have length := congrArg List.length incumbent.trace_edges
    have empty : incumbent.trace = [] := List.length_eq_zero_iff.mp (by
      simpa only [List.length_map, List.length_nil] using length)
    simp [empty]
  exact publishFullLocal laws keysSelected pedersen hash cut incumbent old before contenders
    (by simp [Nat.sub_eq_zero_of_le withinCut]) ran success extract selection security

/-- Provider and circuit meanings are separate from receipt association on
the native route. The bound is on the returned state, not the contender. -/
theorem native_selected
    {p providers realize limit book key result base primitives notes witnesses subsequent oldEdges oldInventory}
    (laws : NativeIOExchanges p providers (replayBackend providers realize))
    (pedersen : p.pedersen = tree)
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active oldEdges oldInventory)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (contenders : ∀ tip ∈ eligible book, Certified p tip.path)
    (withinCut : book.current.active.records.length - key.ancestor ≤ oldEdges.length)
    (ran : Returned (publishRetained providers limit realize false none book key) result)
    (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → NativeOpeningSecurity p primitives e)
    (selection : ExtractionChoice p primitives (NativeReplay extract))
    (security : ∀ e, ReplayScope book key result e → ReplayEdgeSecurity cut incumbent key result selection e) :
    ∃ prior fresh live, ∃ source : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
        base (Inventory.initial notes) result.book.current.active (prior ++ fresh) live,
      (∀ block ∈ source.trace.drop prior.length,
        ∃ member, NativeSelected (extract block.edge member) block.selected) ∧
      History base (Inventory.initial notes) result.book.current.active (prior ++ fresh) live ∧
      assetValue result.book.current.active.state live ≤
        assetValue base.state (Inventory.initial notes) + scheduledIssuance base.state result.book.current.active.state +
          seedCredit base.state result.book.current.active.state := by
  obtain ⟨_, _, prior, _, _, fresh, live, _, path, _, _, _, _, _, _, _, _, _, _, _, opens, _⟩ :=
    publishNative laws pedersen cut incumbent old (fun tip mem => stored_total (contenders tip mem))
      withinCut ran success extract selection security
  exact ⟨prior, fresh, live, path, fun block mem => (opens block mem).authorizedAt,
    path.history, path.history.noAdditionalInflation cut.openings.valid (Int.le_refl _)⟩

end Downstream.MonetaryPublication
