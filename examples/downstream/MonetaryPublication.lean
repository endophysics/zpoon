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
    (experiment : SproutExtractionExperiment WorkerLocalExecution.interpretations c)
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (host : PublishHost memory s sdk root h i winner current.registry nomination.chosen)
    (finish : Finalize memory s h i (publicationCommand i winner))
    (previous : MonetaryHistory cut.toMonetaryBoundary i.provider.script native
      (Zcash.Validation.Historical.JoinSplitPlan.selectedCircuit c.artifact) i.book.current.active)
    (commonBound : cut.base.records.length ≤ Selection.cut i.book.current.active winner.path)
    (security : CertifiedMonetarySupply sdk c experiment previous winner commonBound)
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
  install_certified_monetary_bound c experiment current nomination host finish previous commonBound security backed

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

open Zcash.Validation.Historical.JoinSplitPlan (selectedCircuit)

private theorem fresh_designation {p script native circuit sha512 book key chosen common removed fresh}
    (replay : SproutReplayCut book key chosen common removed fresh)
    (previous : SproutInventoryContext p script native circuit sha512 book.current.active)
    (route : ReturnedSproutReplay p script circuit sha512 book key chosen)
    {next : SproutInventoryContext p script native circuit sha512 chosen.book.current.active}
    (context : next = replay.returnedLifecycle previous route) (start : next.start = previous.start)
    {k r} (later : common.records.reverse.length ≤ k) (inScope : previous.start ≤ k)
    (original : SproutOriginalAt chosen.book.current.active k r) :
    let pick := next.assignments k r (start.symm ▸ inScope) original
    ∃ member : ReplayScope book key chosen pick.call.edge,
      pick.assignment = (route.extract pick.call member).assignment := by
  subst next
  let ctx := replay.returnedLifecycle previous route
  let call := Classical.choice (ctx.history.proofAt original)
  let member := replay.scope (SproutProofAt.fresh replay.new call later)
  have picked : ctx.assignments k r inScope original = route.select call member :=
    replay.returnedLifecycle_fresh previous route later inScope original
  let Designated (entry : SproutAssignment native circuit sha512 p.blake chosen.book.current.active k r) :=
    ∃ scope : ReplayScope book key chosen entry.call.edge,
      entry.assignment = (route.extract entry.call scope).assignment
  have reached : Designated (route.select call member) := ⟨member, rfl⟩
  exact picked.symm ▸ reached

/-- The committed rewind determines the retained monetary prefix and its
openings. At fresh ordinals the winning family's choices and Sprout returns
come from this installation's security supply, not the discarded sibling. -/
theorem kept_prefix_and_fresh_sites {sdk : Deployment} {i j : Index} {boundary native circuit winner}
    {chosen : Selection.Result} {result : Publication}
    {previous : MonetaryHistory boundary i.provider.script native circuit i.book.current.active}
    {security : MonetarySupply sdk previous winner}
    {next : MonetaryHistory boundary i.provider.script native circuit chosen.book.current.active}
    (money : MonetaryInstalledAt (j := j) (result := result) security next) :
    ∃ (selected : LocalSource.StartupSelection sdk i.provider) (common : Path) (prior removed fresh : List Edge),
      ∃ (replay : SproutReplayCut i.book (Selection.ticket i.book winner) chosen common removed fresh)
        (keeps : KeepsSproutAssignments previous.sproutContext next.sproutContext replay.old replay.new),
      let supplied := security selected money.installed money.replay
      rewind i.generation i.book.current.active (handles i.book winner) = .ok common ∧
      common.records.reverse = boundary.base.records.reverse ++ prior ∧
      previous.edges = prior ++ removed ∧ next.edges = prior ++ fresh ∧
      fresh.map Edge.source = (replacement i.book winner).map Candidate.source ∧
      next.source.trace.take prior.length = previous.source.trace.take prior.length ∧
      (∀ k < common.records.length, next.source.openingAt k = previous.source.openingAt k) ∧
      (∀ block ∈ next.source.trace.drop prior.length,
        (FullLocalReplay.extractionChoice supplied.extract).Chosen block.selected) ∧
      (∀ k edge, common.records.reverse.length ≤ k →
        chosen.book.current.active.records.reverse[k]? = some edge →
        fresh[k - common.records.reverse.length]? = some edge ∧
        ReplayScope i.book (Selection.ticket i.book winner) chosen edge) ∧
      (∀ k r (_later : common.records.reverse.length ≤ k) (inScope : previous.sproutContext.start ≤ k)
        (original : SproutOriginalAt chosen.book.current.active k r),
        let pick := next.sproutContext.assignments k r (keeps.start.symm ▸ inScope) original
        ∃ member : ReplayScope i.book (Selection.ticket i.book winner) chosen pick.call.edge,
          pick.assignment = (supplied.sproutExtract pick.call member).assignment) := by
  obtain ⟨selected, common, prior, removed, fresh, replay, route, rewound, oldEdges, newEdges, sources,
    trace, chosenFamily, context, keeps, returns⟩ := money.lineage
  have prefixEdges : common.records.reverse = boundary.base.records.reverse ++ prior := by
    have old := previous.source.history.suffix.sproutChronology
    rw [oldEdges, ← List.append_assoc, replay.old.sproutChronology] at old
    exact List.append_cancel_right old
  have openings k (before : k < common.records.length) :
      next.source.openingAt k = previous.source.openingAt k := by
    have length := congrArg List.length prefixEdges
    simp only [List.length_reverse, List.length_append] at length
    by_cases atBase : boundary.base.records.length ≤ k
    · have lt : k - boundary.base.records.length < prior.length := by omega
      have read := congrArg (fun (t : List (OpenedBlock WorkerLocalExecution.interpretations boundary.primitives)) =>
        t[k - boundary.base.records.length]?) trace
      simp only [List.getElem?_take, ite_eq_left lt] at read
      simp only [next.source.openingAt_trace, previous.source.openingAt_trace, ite_eq_left atBase, read]
    · simp only [next.source.openingAt_trace, previous.source.openingAt_trace, ite_eq_right atBase]
  refine ⟨selected, common, prior, removed, fresh, replay, keeps, rewound, prefixEdges, oldEdges,
    newEdges, sources, trace, openings, chosenFamily, fun _ _ => replay.freshAt, ?_⟩
  intro k r later inScope original
  obtain ⟨member, picked⟩ := fresh_designation replay previous.sproutContext route context keeps.start later inScope original
  exact ⟨member, picked.trans (congrArg SproutExtractionReturn.assignment (returns _ member))⟩

open Zcash.Pools.Sapling.Circuit.R1CS (Assignment)

/-- Compare the incumbent's discarded original proof to the fresh proof at
the same ordinal of the one committed winner. Equality of public ports
does not allow the old assignment to replace the winner's designated one. -/
theorem sibling_sprout_returns {sdk : Deployment} {i j : Index} {boundary native artifact winner}
    {chosen : Selection.Result} {result : Publication}
    {previous : MonetaryHistory boundary i.provider.script native (selectedCircuit artifact) i.book.current.active}
    {security : MonetarySupply sdk previous winner}
    {next : MonetaryHistory boundary i.provider.script native (selectedCircuit artifact) chosen.book.current.active}
    (money : MonetaryInstalledAt (j := j) (result := result) security next) {common : Path} {r : Nat}
    (rewound : rewind i.generation i.book.current.active (handles i.book winner) = .ok common)
    (oldScope : previous.sproutContext.start ≤ common.records.reverse.length)
    (newScope : next.sproutContext.start ≤ common.records.reverse.length)
    (oldRow : SproutOriginalAt i.book.current.active common.records.reverse.length r)
    (newRow : SproutOriginalAt chosen.book.current.active common.records.reverse.length r) :
    let k := common.records.reverse.length
    let old := previous.sproutContext.assignments k r oldScope oldRow
    let fresh := next.sproutContext.assignments k r newScope newRow
    let a : Assignment := old.assignment
    let b : Assignment := fresh.assignment
    old.call.row.input.packed = fresh.call.row.input.packed →
    (∀ selected (member : ReplayScope i.book (Selection.ticket i.book winner) chosen fresh.call.edge),
      a ≠ ((security selected money.installed money.replay).sproutExtract fresh.call member).assignment) →
    a.publicInputs = b.publicInputs ∧ a ≠ b := by
  intro k old fresh a b same distinct
  obtain ⟨selected, actual, _, _, _, _, _, cut, _, _, _, _, _, _, _, _, designation⟩ :=
    kept_prefix_and_fresh_sites money
  have commonEq := Except.ok.inj (cut.symm.trans rewound)
  subst actual
  obtain ⟨member, assigned⟩ := designation k r (Nat.le_refl _) oldScope newRow
  have ports₁ := old.satisfies.2.2.2.1
  have ports₂ := fresh.satisfies.2.2.2.1
  rw [same] at ports₁
  exact ⟨ports₁.trans ports₂.symm, fun swapped => distinct selected member (swapped.trans assigned)⟩

private theorem first_suffix_edge {base tip first rest} (suffix : Suffix base (first :: rest) tip) :
    tip.records.reverse[base.records.reverse.length]? = some first := by
  rw [suffix.sproutChronology, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Proof-level regression with supplied accepted model edges: one
nomination actually commits a different child of a nonempty post-cut
prefix. Read an opening and a Sprout assignment on the shared model edge,
and a separate designated assignment on the winning model edge. The typed
commit and the extraction/origin assumptions are not fabricated. -/
theorem divergent_winner_preserves_designated_sites
    {memory sdk root h i j s ticket winner result boundary native circuit common}
    {prefixEdge oldEdge newEdge : Edge} {prefixTail oldTail newTail : List Edge}
    {retainedRow freshRow : Nat} {retainedSite freshSite}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (installed : InstalledAt i j winner result)
    (previous : MonetaryHistory boundary i.provider.script native circuit i.book.current.active)
    (security : MonetarySupply sdk previous winner)
    (keptModel : Suffix boundary.base (prefixEdge :: prefixTail) common)
    (oldModel : Suffix common (oldEdge :: oldTail) i.book.current.active)
    (newModel : Suffix common (newEdge :: newTail) j.book.current.active)
    (ancestor : ticket.commonHeight = common.records.length)
    (diverges : oldEdge.source.raw ≠ newEdge.source.raw)
    (retained : prefixEdge.sproutSites[retainedRow]? = some retainedSite)
    (fresh : newEdge.sproutSites[freshRow]? = some freshSite) :
    ∃ (chosen : Selection.Result)
      (next : MonetaryHistory boundary i.provider.script native circuit chosen.book.current.active)
      (money : MonetaryInstalledAt (j := j) (result := result) security next)
      (selected : LocalSource.StartupSelection sdk i.provider)
      (replay : SproutReplayCut i.book (Selection.ticket i.book winner) chosen common
        (oldEdge :: oldTail) (newEdge :: newTail))
      (keeps : KeepsSproutAssignments previous.sproutContext next.sproutContext replay.old replay.new),
      Selection.nominate i.book = .ok winner ∧ result.committed = true ∧
      previous.edges = (prefixEdge :: prefixTail) ++ oldEdge :: oldTail ∧
      next.edges = (prefixEdge :: prefixTail) ++ newEdge :: newTail ∧
      (newEdge :: newTail).map Edge.source = (replacement i.book winner).map Candidate.source ∧
      (∃ opened, opened.1 = prefixEdge ∧
        previous.source.openingAt boundary.base.records.length = some opened ∧
        next.source.openingAt boundary.base.records.length = some opened) ∧
      (∃ block ∈ next.source.trace.drop (prefixEdge :: prefixTail).length,
        block.edge = newEdge ∧
          (FullLocalReplay.extractionChoice (security selected money.installed money.replay).extract).Chosen block.selected) ∧
      ∃ (scope : previous.sproutContext.start ≤ boundary.base.records.reverse.length)
        (original : SproutOriginalAt common boundary.base.records.reverse.length retainedRow)
        (newRow : SproutOriginalAt chosen.book.current.active common.records.reverse.length freshRow),
      let a := previous.sproutContext.assignments _ _ scope (replay.old.sproutOriginalInTip original)
      let b := next.sproutContext.assignments _ _ (keeps.start.symm ▸ scope) (replay.new.sproutOriginalInTip original)
      let c := next.sproutContext.assignments _ _
        (keeps.start.symm ▸ scope.trans (by rw [keptModel.sproutLength]; omega)) newRow
      a.call.edge = prefixEdge ∧ b.call.edge = prefixEdge ∧
      b.call.row = a.call.row ∧ b.assignment = a.assignment ∧ b.witness = a.witness ∧
      c.call.edge = newEdge ∧ c.call.edge.source.raw ≠ oldEdge.source.raw ∧
      ∃ member : ReplayScope i.book (Selection.ticket i.book winner) chosen c.call.edge,
        c.assignment = ((security selected money.installed money.replay).sproutExtract c.call member).assignment := by
  have strictly : boundary.base.records.length < common.records.length := by
    have length := keptModel.sproutLength
    simp only [List.length_reverse, List.length_cons] at length
    omega
  have selectedCut := nomination.cut.symm.trans ancestor
  have atOrAfter : boundary.base.records.length ≤ Selection.cut i.book.current.active winner.path :=
    selectedCut.symm ▸ strictly.le
  obtain ⟨chosen, next, money⟩ := installed.monetary current previous atOrAfter security
  obtain ⟨selected, actual, prior, removed, added, replay, keeps, rewound, priorEdges, oldEdges, newEdges, sources,
    _, openings, families, _, designated⟩ := kept_prefix_and_fresh_sites money
  have reversed := congrArg List.reverse oldModel.sproutChronology
  simp only [List.reverse_reverse, List.reverse_append] at reversed
  have handleList : handles i.book winner = (oldEdge :: oldTail).reverse.map (handle i.generation) := by
    simp only [handles, selectedCut, reversed, List.length_append,
      Nat.add_sub_cancel, List.take_left, Index.generation]
  have restored : rewind i.generation i.book.current.active (handles i.book winner) = .ok common := by
    simpa only [handleList] using oldModel.restore_all i.generation
  have sameCommon := Except.ok.inj (rewound.symm.trans restored)
  subst actual
  have samePrior := List.append_cancel_left (priorEdges.symm.trans keptModel.sproutChronology)
  subst prior
  have sameRemoved := List.append_cancel_left (replay.old.sproutChronology.symm.trans oldModel.sproutChronology)
  subst removed
  have model : Suffix common (newEdge :: newTail) chosen.book.current.active := by rw [money.book]; exact newModel
  have sameAdded := List.append_cancel_left (replay.new.sproutChronology.symm.trans model.sproutChronology)
  subst added
  have within : boundary.base.records.reverse.length ≤ common.records.reverse.length := by
    simpa only [List.length_reverse] using strictly.le
  have oldLength := oldModel.sproutLength
  obtain ⟨_, _, _, _, atBase, baseHistory⟩ := previous.sprout.at_length
    (n := boundary.base.records.reverse.length) (Nat.le_refl _) (by omega)
  have scope := baseHistory.inScope
  rw [atBase] at scope
  have prefixAt := first_suffix_edge keptModel
  have freshAt := first_suffix_edge replay.new
  have original : SproutOriginalAt common boundary.base.records.reverse.length retainedRow :=
    ⟨prefixEdge, retainedSite, prefixAt, retained⟩
  have newRow : SproutOriginalAt chosen.book.current.active common.records.reverse.length freshRow :=
    ⟨newEdge, freshSite, freshAt, fresh⟩
  have opening : ∃ opened, opened.1 = prefixEdge ∧
      previous.source.openingAt boundary.base.records.length = some opened ∧
      next.source.openingAt boundary.base.records.length = some opened := by
    have heads := congrArg (fun (t : List Edge) => t[0]?) (previous.source.trace_edges.trans oldEdges)
    rw [List.getElem?_map] at heads
    change (previous.source.trace[0]?).map OpenedBlock.edge = some prefixEdge at heads
    cases found : previous.source.trace[0]? with
    | none => rw [found] at heads; contradiction
    | some block =>
      have read : previous.source.openingAt boundary.base.records.length = some ⟨block.edge, block.family⟩ := by
        simp [previous.source.openingAt_trace, found]
      rw [found] at heads
      exact ⟨⟨block.edge, block.family⟩, Option.some.inj heads, read, (openings _ strictly).trans read⟩
  have freshFamily : ∃ block ∈ next.source.trace.drop (prefixEdge :: prefixTail).length,
      block.edge = newEdge ∧
        (FullLocalReplay.extractionChoice (security selected money.installed money.replay).extract).Chosen block.selected := by
    have edges : (next.source.trace.drop (prefixEdge :: prefixTail).length).map OpenedBlock.edge =
        newEdge :: newTail := by
      rw [List.map_drop, next.source.trace_edges, newEdges, List.drop_left]
    have heads := congrArg (fun (t : List Edge) => t[0]?) edges
    rw [List.getElem?_map] at heads
    change ((next.source.trace.drop (prefixEdge :: prefixTail).length)[0]?).map OpenedBlock.edge =
      some newEdge at heads
    cases found : (next.source.trace.drop (prefixEdge :: prefixTail).length)[0]? with
    | none => rw [found] at heads; contradiction
    | some block =>
      rw [found] at heads
      have member := List.mem_of_getElem? found
      exact ⟨block, member, Option.some.inj heads, families block member⟩
  have oldPrefix := (replay.sharedAt prefixAt).1
  have newPrefix := (replay.sharedAt prefixAt).2
  have assigned := keeps.same _ _ scope original
  have freshScope : previous.sproutContext.start ≤ common.records.reverse.length := scope.trans within
  have assignedFresh := designated _ _ (Nat.le_refl _) freshScope newRow
  have freshEdge := Option.some.inj
    ((next.sproutContext.assignments _ _ (keeps.start.symm ▸ freshScope) newRow).call.edgeAt.symm.trans freshAt)
  refine ⟨chosen, next, money, selected, replay, keeps, nomination.chosen, installed.committed,
    oldEdges, newEdges, sources, opening, freshFamily, scope, original, newRow, ?_, ?_, assigned.1,
    assigned.2.1, assigned.2.2, freshEdge, ?_, assignedFresh⟩
  · exact Option.some.inj ((previous.sproutContext.assignments _ _ _ _).call.edgeAt.symm.trans oldPrefix)
  · exact Option.some.inj ((next.sproutContext.assignments _ _ _ _).call.edgeAt.symm.trans newPrefix)
  · simpa only [freshEdge] using diverges.symm

/-- With pruning disabled, an actual winning extension can start its monetary
history at a positive cut: replay keeps the entire incumbent, even though
the operational retention floor does not certify that fact. -/
theorem unpruned_extension_at_monetary_cut
    {memory sdk root h i j s winner result boundary native circuit} {first : Edge} {rest : List Edge}
    (current : LiveAt memory sdk root h i s) (installed : InstalledAt i j winner result)
    (previous : MonetaryHistory boundary i.provider.script native circuit i.book.current.active)
    (unpruned : i.book.limits.retainedFrom = 0)
    (atTip : boundary.base = i.book.current.active) (positive : 0 < boundary.base.records.length)
    (extension : Suffix i.book.current.active (first :: rest) winner.path)
    (security : MonetarySupply sdk previous winner) :
    ¬ boundary.base.records.length ≤ i.book.limits.retainedFrom ∧
      ∃ chosen next, MonetaryInstalledAt (j := j) (chosen := chosen) (result := result) security next := by
  have length := extension.sproutLength
  simp only [List.length_reverse] at length
  have all : i.book.current.active.records.length ≤ Selection.cut i.book.current.active winner.path := by
    refine Selection.cut_greatest _ _ _ (Nat.le_refl _) (by omega) ?_
    have activeLength : (i.book.current.active.records.reverse.map Edge.source).length =
        i.book.current.active.records.length := by simp
    simp only [Selection.originals, extension.sproutChronology, List.map_append, ← activeLength,
      List.take_length, List.take_left]
  exact ⟨by omega, installed.monetary current previous (atTip.symm ▸ all) security⟩

/-- An installation can succeed with its ancestor just one record before the
private inventory cut. Its required rewind exceeds the certified monetary
suffix, so this history cannot justify monetary replay; no consensus rule
has been violated. -/
theorem ancestor_before_monetary_cut
    {h i j ticket winner result boundary native circuit}
    (nomination : NominatedAt h i ticket winner) (installed : InstalledAt i j winner result)
    (previous : MonetaryHistory boundary i.provider.script native circuit i.book.current.active)
    (before : ticket.commonHeight + 1 = boundary.base.records.length) :
    Selection.nominate i.book = .ok winner ∧ result.committed = true ∧
      ¬ i.book.current.active.records.length - (Selection.ticket i.book winner).ancestor ≤ previous.edges.length := by
  refine ⟨nomination.chosen, installed.committed, ?_⟩
  intro within
  have ancestor := (monetaryWithinCut_iff (winner := winner) previous.source.history.suffix).1 within
  rw [← nomination.cut] at ancestor
  omega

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
