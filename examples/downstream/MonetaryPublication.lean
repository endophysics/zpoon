import Zcash.Validator.Historical.CertifiedMonetary

namespace Downstream.MonetaryPublication

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Chain.Historical.Monetary Zcash.Runtime.Historical.BranchProbe
open Zcash.Primitives
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Validation.Historical.Ironwood

/-- Read the accounting of the actual worker return, with the original
receipt-free Action and local Sapling selections still in the fresh trace. -/
theorem full_local_selected
    {p providers realize limit book key result keys base primitives notes witnesses subsequent oldEdges oldInventory}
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
    (ran : Returned (publishRetained providers limit realize book key) result)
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
      assetValue result.book.current.active.state live + skippedValue (prior ++ fresh) =
        assetValue base.state (Inventory.initial notes) + scheduledIssuance base.state result.book.current.active.state +
          seedCredit base.state result.book.current.active.state := by
  obtain ⟨selected, _, prior, _, _, fresh, live, kept, source, _, work, agreement, _, _, _, _, _, _, fixed, retains, opens,
      verified, agree, value⟩ :=
    publishFullLocal laws keysSelected pedersen hash cut incumbent old before contenders withinCut ran success extract selection security
  exact ⟨selected, prior, fresh, live, source, work, agreement, retains.trans fixed,
    fun block mem => ⟨opens block mem, (opens block mem).authorizedAt⟩, verified, agree,
    by simpa only [source.history.loss_zero, Int.add_zero] using value⟩

open Zcash.Validation.Historical (StateInvariant) in
/-- Monetary publication and local state installation come from one return
of the joint Pedersen worker, with the original secure-cut premises. -/
theorem pedersen_joint_selected
    {p providers extended profile localSprout limit book key result keys base primitives notes witnesses subsequent oldEdges oldInventory}
    (joint : providers.state = {trees := true, recovery := true})
    (sprout : providers.localSprout = true)
    (laws : LocalIOExchanges p providers (replayBackend providers
      (withPedersenChecks none profile localSprout providers.receiptMode ∘
        withState providers.state providers.receiptMode ∘ extended)) .fullLocal)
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
      (withPedersenChecks none profile localSprout providers.receiptMode ∘
        withState providers.state providers.receiptMode ∘ extended) book key) result)
    (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    (selection : ExtractionChoice p primitives (FullLocalReplay extract))
    (security : ∀ e, ReplayScope book key result e → ReplayEdgeSecurity cut incumbent key result selection e) :
    Published key result incumbent ReplaySelected selection.Chosen ∧
      ∃ tip common fresh, key = ticket book tip ∧
        rewind book.current.generation book.current.active (handles book tip) = .ok common ∧
        Suffix common fresh result.book.current.active ∧
        ∀ e ∈ fresh, LocalStateObserved p providers.state providers.receiptMode e ∧
          (StateInvariant e.before → Installation e) := by
  have enabled : providers.state.enabled = true := by simp [joint, Zcash.Validation.Historical.LocalState.Mode.enabled]
  exact publishFullLocalState_of_authorizer (fun _ => pedersenState_authorizer enabled) (fun _ => sprout)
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
example {p providers realize limit book key result keys parent issued input edgeResult primitives notes witnesses subsequent}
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
    (ran : Returned (publishRetained providers limit realize book key) result)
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
    (ran : Returned (publishRetained providers limit realize book key) result)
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

section TypedFacade

open Zcash.Validator.Historical Zcash.Validator.Historical.Proofs
open Zcash.Runtime.Historical.BranchProbe.WorkerReplay
open Zcash.Validation.Historical (sourceBlockSubsidy)

/-- Start from the actual typed handle and nomination with the selected
Action primitives and certified Sprout circuit. The observation uses the
same selected inventories and bounds exactly the returned state, even
with incomplete report delivery. -/
theorem installed_and_observed_bound {memory : Memory} {sdk root h i s ticket winner fallback native}
    {cut : ConcreteMonetaryBoundary fallback}
    (c : Zcash.Validation.Historical.JoinSplitPlan.CertifiedCircuit)
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (host : PublishHost memory s sdk root h i winner current.registry nomination.chosen)
    (finish : Finalize memory s h i (publicationCommand i winner))
    (previous : MonetaryHistory cut.toMonetaryBoundary i.provider.script native
      (Zcash.Validation.Historical.JoinSplitPlan.selectedCircuit c.artifact) i.book.current.active)
    (floor : cut.base.records.length ≤ i.book.limits.retainedFrom)
    (security : CertifiedMonetarySupply sdk c previous winner floor)
    (backed : 0 ≤ openedLedgerDeficit cut.base.state cut.toMonetaryBoundary.initial cut.initialSprout) :
    At (do
      let publication ← install h ticket
      let observed ← observe h
      pure (publication, observed)) s (fun out t => ∃ result j chosen next,
      out = (.ok result, .ok result.installed) ∧ LiveAt memory sdk root h j t ∧
      MonetaryInstalledAt (j := j) (chosen := chosen) (result := result) security.toMonetarySupply next ∧
      (result.delivery = .incomplete → result.installed.incomplete = result.installed.last) ∧
      openedAssetValue result.installed.state next.live next.liveSprout +
        skippedValue next.edges + permittedLoss next.edges =
        openedAssetValue cut.base.state cut.toMonetaryBoundary.initial cut.initialSprout +
          scheduledIssuance cut.base.state result.installed.state + seedCredit cut.base.state result.installed.state ∧
      openedAssetValue result.installed.state next.live next.liveSprout ≤
        scheduledTotal (sourceBlockSubsidy cut.base.state.profile.consensus) result.installed.state.height +
          storedNsmSeedCredit cut.base.state.profile.consensus result.installed.state.height) :=
  install_certified_monetary_bound c current nomination host finish previous floor security backed

/-- A late storage refusal retains the actual old holdings and *both*
opening families. This does not assume the failing candidate had no
private effects or that optional delivery succeeded. -/
theorem late_refusal_and_observe {memory : Memory} {sdk root h i s ticket winner boundary native circuit}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (host : PublishDeniedHost memory s sdk root h i winner current.registry nomination.chosen)
    (finish : Finalize memory s h i (publicationCommand i winner))
    (previous : MonetaryHistory boundary i.provider.script native circuit i.book.current.active) :
    At (do
      let publication ← install h ticket
      let observed ← observe h
      pure (publication, observed)) s (fun out t => ∃ result j,
      out = (.ok result, .ok result.installed) ∧ LiveAt memory sdk root h j t ∧
      ∃ withheld : WithheldAt i j winner result,
      let unchanged := withheld.retained.monetary previous
      result.committed = false ∧ result.installed.state = i.state ∧
      unchanged.source.trace = previous.source.trace ∧
      HEq unchanged.sproutContext.assignments previous.sproutContext.assignments) := by
  refine (install_spool_denied_monetary_observe current nomination host finish previous).weaken ?_
  rintro _ _ ⟨result, j, out, live, withheld, state, _, _, _, trace, assignments⟩
  exact ⟨result, j, out, live, withheld, withheld.committed, state, trace, assignments⟩

/-- The selected common branch preserves both assignment families. A
post-rewind ordinal is read from the fresh suffix, not from an old sibling
with the same block or proof bytes. -/
theorem kept_prefix_and_fresh_sites {sdk : Deployment} {i j : Index} {boundary native circuit winner}
    {chosen : Selection.Result} {result : Publication}
    {previous : MonetaryHistory boundary i.provider.script native circuit i.book.current.active}
    {security : MonetarySupply sdk previous winner}
    {next : MonetaryHistory boundary i.provider.script native circuit chosen.book.current.active}
    (money : MonetaryInstalledAt (j := j) (result := result) security next) :
    ∃ (common : Path) (prior removed fresh : List Edge),
      ∃ replay : SproutReplayCut i.book (Selection.ticket i.book winner) chosen common removed fresh,
      next.source.trace.take prior.length = previous.source.trace.take prior.length ∧
      KeepsSproutAssignments previous.sproutContext next.sproutContext replay.old replay.new ∧
      ∀ (k : Nat) (edge : Edge), common.records.reverse.length ≤ k →
        chosen.book.current.active.records.reverse[k]? = some edge →
        fresh[k - common.records.reverse.length]? = some edge ∧
        ReplayScope i.book (Selection.ticket i.book winner) chosen edge := by
  obtain ⟨_, common, prior, removed, fresh, replay, _, _, _, _, _, trace, _, _, keeps, _⟩ := money.lineage
  exact ⟨common, prior, removed, fresh, replay, trace, keeps, fun _ _ => replay.freshAt⟩

/-- Modeled sibling replays may designate different private assignments for
identical public inputs. Both sets of public ports are constrained, but
neither a common statement nor proof irrelevance may merge the returns. -/
theorem sibling_sprout_returns {p : Interpreters} {c book key₁ key₂ left right i j}
    (first : ReplaySproutReturns p c book key₁ left)
    (second : ReplaySproutReturns p c book key₂ right)
    (a : SproutProofAt p.blake left.book.current.active i j)
    (b : SproutProofAt p.blake right.book.current.active i j)
    (ma : ReplayScope book key₁ left a.edge) (mb : ReplayScope book key₂ right b.edge)
    (ok₁ : a.row.LocalGroth16) (ok₂ : b.row.LocalGroth16)
    (same : a.row.input.packed = b.row.input.packed)
    (different : (first a ma).assignment ≠ (second b mb).assignment) :
    let x := certifiedSproutExtract (p := p) c first a ma
    let y := certifiedSproutExtract (p := p) c second b mb
    let u : Zcash.Pools.Sapling.Circuit.R1CS.Assignment := x.assignment
    let v : Zcash.Pools.Sapling.Circuit.R1CS.Assignment := y.assignment
    u.publicInputs = v.publicInputs ∧ u ≠ v := by
  intro x y u v
  have ports₁ := (x.satisfies ok₁).2.2.2.1
  have ports₂ := (y.satisfies ok₂).2.2.2.1
  rw [same] at ports₁
  exact ⟨ports₁.trans ports₂.symm, different⟩

/-- A local Action opening cannot be moved to another transaction. Matching
bytes, public rows and balances would not establish the ordinal equality. -/
example {keys e p pool other plan ws} {out : Finished LocalDecision.check}
    {security : FullLocalOpeningSecurity keys p e}
    {source : Zcash.Validation.Historical.ActionAuthorization.Occurrence}
    (otherOrdinal : source.job.txIndex ≠ other) : ¬ JointActionSite out e p security pool other source plan ws :=
  JointActionSite.wrongOwner (.inr otherOrdinal)

/-- Contrast with the backed corollary: without public slack or skipped
outputs sufficient to absorb an inherited excess, later conservation
preserves the excess rather than proving the absolute bound. -/
theorem inherited_excess_not_erased {boundary script native circuit tip}
    (history : MonetaryHistory boundary script native circuit tip)
    (excess : scheduledTotal (sourceBlockSubsidy boundary.base.state.profile.consensus) boundary.base.state.height +
      storedNsmSeedCredit boundary.base.state.profile.consensus boundary.base.state.height -
      (trackedLedgerValue boundary.base.state + boundary.base.state.nsmValueBalance) + skippedValue history.edges <
      -(openedLedgerDeficit boundary.base.state boundary.initial boundary.initialSprout)) :
    scheduledTotal (sourceBlockSubsidy boundary.base.state.profile.consensus) tip.state.height +
      storedNsmSeedCredit boundary.base.state.profile.consensus tip.state.height < history.assets := by
  have accounting := history.conservation
  rw [history.loss_zero, Int.add_zero] at accounting
  unfold scheduledIssuance seedCredit at accounting
  unfold openedLedgerDeficit at excess
  omega

end TypedFacade

end Downstream.MonetaryPublication
