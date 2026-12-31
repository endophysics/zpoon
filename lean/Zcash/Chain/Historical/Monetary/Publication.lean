module

public import Zcash.Chain.Historical.Monetary.Retained
public import Zcash.Chain.Historical.Monetary.ReplayTrees
public import Zcash.Chain.Historical.Monetary.CreatorResolution

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Branch Selection PoolLedger
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open UtxoProvenance Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Upgrades.Historical
open Zcash.Pools.Orchard.Statement (Primitives)
open Zcash.Pools.Sapling.NoteTree (Pedersen combine)
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Pools.Orchard.NoteTree (Plan)

/-- Read the native staged result on the same original bytes, receipts and
completion; no native proof truth is inferred from the receipt association. -/
theorem Installation.ofObserved {p : Interpreters} {edge : Edge}
    (observed : Observed p.sha p.blake p.sinsemilla p.pedersen edge)
    (prior : StateInvariant edge.before) : Installation edge := by
  have original := observed.note.observation
  obtain ⟨source, prepared, _⟩ := original.source
  obtain ⟨_, _, scope, rows, _, finished⟩ := original.noteCompletion
  obtain ⟨_, bound, _, folded, _, finalized⟩ :=
    MixedBlockValidation.finish_success_steps p.blake scope rows edge.result finished
  obtain ⟨_, compared, installed⟩ := CheckedHistory.finalize_success_completion finalized
  have same := Except.ok.inj (compared.symm.trans folded)
  exact Installation.ofCompletion source.1 prepared source.2.2.2.2
    (by simpa only [MixedBlockValidation.Accepted.prepared, bound, same, Edge.after] using installed) prior

/-- Same monetary readback for any selected local schedule. Neither the
native proof job list nor a reconstructed authorization receipt is needed. -/
theorem Installation.ofLocalObserved {p check mode keys edge}
    (observed : LocalProofObserved p check mode keys edge) (prior : StateInvariant edge.before) :
    Installation edge := by
  obtain ⟨out, same, done⟩ := observed
  exact Installation.ofCompletion (by simpa only [same] using done.source.preparation)
    (by simpa only [same] using done.source.prepareBlock)
    (by simpa only [same, Edge.after] using done.source.transition)
    (by simpa only [same, Edge.after] using done.source.installation) prior

/-- Geometry read from the exact selected Sapling computation. It is
independent of how that computation's proof jobs were authorized. -/
def SaplingAppended (pedersen : Pedersen) (edge : Edge) : Prop :=
  Plan.eval (combine pedersen) (SaplingTreeValidation.plan edge.result.prepared edge.result.commitments.projection) =
    .ok edge.after.sapling.current

theorem observedSaplingAppended {p : Interpreters} {edge : Edge}
    (seen : Observed p.sha p.blake p.sinsemilla p.pedersen edge) : SaplingAppended p.pedersen edge := by
  cases seen with
  | pure prepared completed =>
    exact (MixedBlockValidation.finish_saplingInstallation
      (MixedBlockValidation.prepare_success_source _ _ _ _ _ _ prepared) completed).computed
  | staged se be st bt he ht ne nt pe pt j n planned count bound ready done =>
    have prep := MixedBlockValidation.prepareExactM_success_source _ _ se be st bt j _ planned count bound _ _ ready
    have completed := MixedBlockValidation.finishM_success_truthful _ be bt he ht ne nt pe pt j n _ _ _ done
    exact (MixedBlockValidation.finish_saplingInstallation prep completed).computed

private theorem poolOutputCount (pool : ShieldedPool) (txs : List Transaction) :
    (txs.flatMap (PoolOutputKeys pool)).length =
      (txs.map fun tx =>
        match pool with
        | .sapling => tx.saplingCommitments.length
        | .orchard => Zcash.Pools.Orchard.Historical.actionCount tx.orchard
        | .ironwood => Zcash.Pools.Orchard.Historical.actionCount tx.ironwood).sum := by
  induction txs with
  | nil => rfl
  | cons tx rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
    cases pool
    · rfl
    · cases h : tx.orchard <;>
        simp [PoolOutputKeys, actionKeys, ActionAuthorization.Pool.projected, Zcash.Pools.Orchard.Historical.actionCount, h]
    · cases h : tx.ironwood <;>
        simp [PoolOutputKeys, actionKeys, ActionAuthorization.Pool.projected, Zcash.Pools.Orchard.Historical.actionCount, h]

theorem Installation.leafCounts {edge pedersen} (h : Installation edge) (era : ActionEra edge.result.prepared)
    (computed : SaplingAppended pedersen edge) (pool : ShieldedPool) :
    pool.leafCount edge.after = pool.leafCount edge.before +
      (edge.result.commitments.projection.block.transactions.flatMap (PoolOutputKeys pool)).length := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    sapling, orchard, ironwood⟩ := h.fold
  obtain ⟨_, _, _, _, _, _, _, _, _, _, orchardEffects, _, _, _, _, _, ironwoodEffects, _⟩ := h.completed
  cases pool with
  | sapling =>
    obtain ⟨input, source, same, _, _, _, built⟩ := MixedBlockValidation.computedSapling_cache h.binding.1 computed
    rw [poolOutputCount, ← sapling, ← source.needed]
    change edge.result.after.sapling.current.leafCount = edge.before.sapling.current.leafCount + input.leaves.length
    by_cases zero : input.leaves = []
    · rw [(SaplingTreeValidation.build_empty zero built).trans same, zero]
      rfl
    · obtain ⟨_, _, _, size, _⟩ := SaplingTreeValidation.build_checkedResult source.capacity zero built
      rwa [source.count, same] at size
  | orchard =>
    have active : edge.result.prepared.era.hasOrchard = true := by
      rcases era with a | a <;> simp [a, Era.hasOrchard]
    simp only [SourceOrchardEffects, active, ite_true] at orchardEffects
    have current := orchardEffects.2.2.2.1
    rw [poolOutputCount, ← orchard]
    simpa only [ShieldedPool.leafCount, current, h.binding.1] using orchardEffects.1
  | ironwood =>
    have active : edge.result.prepared.era.hasIronwood = true := by
      rcases era with a | a <;> simp [a, Era.hasIronwood]
    simp only [SourceIronwoodEffects, active, ite_true] at ironwoodEffects
    have current := ironwoodEffects.2.2.2.1
    rw [poolOutputCount, ← ironwood]
    simpa only [ShieldedPool.leafCount, current, h.binding.1] using ironwoodEffects.1

theorem CutObservation.installation {p edge} (seen : CutObservation p edge)
    (prior : StateInvariant edge.before) : Installation edge := by
  cases seen with
  | native observed => exact .ofObserved observed prior
  | localProofs observed => exact .ofLocalObserved observed prior

theorem CutObservation.saplingAppended {p edge} (seen : CutObservation p edge) :
    SaplingAppended p.pedersen edge := by
  cases seen with
  | native observed => exact observedSaplingAppended observed
  | localProofs observed =>
    obtain ⟨out, same, done⟩ := observed
    simpa only [SaplingAppended, Edge.after, same] using done.checks.sapling

theorem CutObservation.projection {p edge} (seen : CutObservation p edge) :
    MixedBlockProjection.Source p.sha p.blake ⟨edge.source.raw, 0, edge.source.raw.size⟩
      edge.result.commitments.projection := by
  cases seen with
  | native observed => exact observed.source.1.commitments.projection
  | localProofs observed =>
    obtain ⟨out, same, done⟩ := observed
    exact same ▸ done.source.preparation.commitments.projection

/-- A NU6.3 edge must be Sprout-free. On NU7 the freeze follows from
source admission. -/
structure ReplayDomain (edge : Edge) : Prop where
  era : ActionEra edge.result.prepared
  sprout : edge.result.prepared.era = .nu6_3 → SproutFrozen edge.result.commitments.projection.block

def ExtractedPrefix.creators {p primitives base notes witnesses subsequent tip edges live lookup}
    (cut : CertifiedCut p primitives base notes witnesses)
    (selected : ExtractedPrefix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) tip edges live lookup) :
    CreatorInventory p primitives base notes witnesses (cutAuthority notes witnesses subsequent) tip live :=
  match selected with
  | .here => .initial cut.openings (fun _ member => ite_eq_left (List.mem_map_of_mem member))
  | .next prior family _ original counts _ step _ =>
    .next (prior.creators cut) family.authorized.openings original step.installation counts

def ExtractedSuffix.creators {p primitives base notes witnesses subsequent tip edges live}
    (cut : CertifiedCut p primitives base notes witnesses)
    (selected : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) tip edges live) :
    CreatorInventory p primitives base notes witnesses (cutAuthority notes witnesses subsequent) tip live :=
  selected.certified.creators cut

/-- The replay resolver's installed inventory and the retained suffix read
the same selected opening, at every original block index. -/
theorem ExtractedSuffix.creators_openingAt {p primitives base notes witnesses subsequent tip edges live}
    (cut : CertifiedCut p primitives base notes witnesses)
    (selected : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) tip edges live) :
    (selected.creators cut).openingAt = selected.openingAt := by
  rcases selected with ⟨lookup, selected⟩
  unfold creators
  induction selected with
  | here => rfl
  | next _ _ _ _ _ _ _ _ ih =>
    simp only [ExtractedPrefix.creators, CreatorInventory.openingAt, ih]

/-- Open one actual edge after the already fixed inventory. Positions and
creator membership are derived here; the caller provides only the original
authorization, secure-era scope and cryptographic exclusions. -/
theorem ExtractedSuffix.extend {p primitives base notes witnesses subsequent common prior atCut tip fresh}
    {authorized : ∀ {e}, SelectedFamily p primitives e → Prop}
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) common prior atCut)
    (pedersen : p.pedersen = tree) (suffix : Suffix common fresh tip)
    (observed : ∀ e ∈ fresh, CutObservation p e)
    (domain : ∀ e ∈ fresh, ReplayDomain e)
    (select : ∀ e ∈ fresh, StateInvariant e.before → ActionEra e.result.prepared →
      ∃ family, authorized (e := e) family)
    (origin : ∀ {e}, e ∈ fresh → ∀ {parent edges current}
      (retained : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
        base (Inventory.initial notes) parent edges current),
      parent.state = e.before →
      (∃ after, Suffix ⟨e.after, e :: parent.records⟩ after tip) →
      retained.trace.take prior.length = incumbent.trace →
      (∀ block ∈ retained.trace.drop prior.length, authorized block.selected) →
      ∀ (family : SelectedFamily p primitives e), authorized family →
      OpeningSecurity p primitives base notes witnesses (cutAuthority notes witnesses subsequent)
        parent current (retained.creators cut) family.authorized.openings) :
    ∃ live, ∃ next : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) tip (prior ++ fresh) live,
      next.trace.take prior.length = incumbent.trace ∧
      ∀ block ∈ next.trace.drop prior.length, authorized block.selected := by
  induction suffix with
  | here =>
    have length := congrArg List.length incumbent.trace_edges
    simp only [List.length_map] at length
    rw [List.append_nil]
    refine ⟨atCut, incumbent, ?_, ?_⟩
    · simp [← length]
    · simp [← length]
  | @next earlier parent issued input result _ ih =>
    obtain ⟨current, retained, fixed, earlierAuthorized⟩ := ih
      (fun e mem => observed e (List.mem_append_left _ mem))
      (fun e mem => domain e (List.mem_append_left _ mem))
      (fun e mem => select e (List.mem_append_left _ mem))
      (fun {_} mem {_ _ _} kept same onPath fixed opens family auth => by
        obtain ⟨after, path⟩ := onPath
        exact origin (List.mem_append_left _ mem) kept same ⟨after ++ [_], path.next⟩ fixed opens family auth)
    let edge : Edge := ⟨issued, input, parent.state, result⟩
    have mem : edge ∈ earlier ++ [edge] := List.mem_append_right _ (List.mem_singleton_self _)
    have seen := observed edge mem
    have secured := domain edge mem
    have ancestry := retained.ancestry cut.accepted
    have installed := seen.installation ancestry.stateInvariant
    have proofHistory := retained.history
    have saplingRoot : SaplingTreeValidation.InitialRootAgreement p.pedersen parent.state.profile :=
      proofHistory.profile.symm ▸ cut.saplingRoot
    obtain ⟨trees, counts⟩ := ancestry.registeredTrees pedersen saplingRoot cut.modernRoot
    obtain ⟨selected, selectedProof⟩ := select edge mem ancestry.stateInvariant secured.era
    let family := selected.authorized.openings
    have frozen : SproutFrozen result.commitments.projection.block := by
      rcases secured.era with era | era
      · exact secured.sprout era
      · exact SproutFrozen.ofNu7 (era ▸ installed.admission)
    obtain ⟨origins, opened⟩ := family.openedObligation (parent_eq := rfl)
      (retained.creators cut) trees installed secured.era seen.projection
      (origin mem retained rfl ⟨[], .here⟩ fixed earlierAuthorized selected selectedProof)
    rw [retained.creators_openingAt cut] at opened
    have rows := family.readback installed.transactions
    have valid := proofHistory.valid cut.openings.valid
    have tracked := proofHistory.tracked cut.openings.tracked
    have nullifiers := proofHistory.parentNullifiers cut.openings.parentNullifiers
    have earlierOpened := retained.openedSpends (by simp [OpenedSpends, Inventory.initial])
    have interpreted : ∀ s ∈ current.spends ++ (openedBatch edge family.rows origins).spends,
        0 < s.value → ∃ n ∈ current.creations,
          OpenedConsumption (fun id => ((cutAuthority notes witnesses subsequent) id).key primitives) s n := by
      intro s member positive
      rcases List.mem_append.mp member with old | new
      · exact earlierOpened s old positive
      · obtain ⟨note, creator, linked⟩ := opened s new positive
        exact ⟨note, creator, linked.opened⟩
    obtain ⟨validStep, deltas⟩ := acceptedBatch secured.era installed.binding installed.admission
      installed.fold installed.completed rows valid tracked nullifiers interpreted
    obtain ⟨nextTracked, nextNullifiers⟩ := tracked.advance nullifiers
      (installedFreshEntries secured.era installed.binding installed.admission installed.fold installed.completed)
      rows (installed.leafCounts secured.era seen.saplingAppended)
    have step : Step edge current (openedBatch edge family.rows origins) :=
      ⟨installed, secured.era, frozen, deltas.saplingDelta, deltas.orchardDelta, deltas.ironwoodDelta,
        validStep, nextTracked, nextNullifiers⟩
    let next := ExtractedSuffix.next retained selected origins seen.projection counts (.step ancestry seen) step opened
    have length := congrArg List.length retained.trace_edges
    simp only [List.length_map, List.length_append] at length
    have bound : prior.length ≤ retained.trace.length := by omega
    have nextTrace : next.trace = retained.trace ++ [⟨edge, selected, origins⟩] := rfl
    have keeps : next.trace.take prior.length = incumbent.trace := by
      rwa [nextTrace, List.take_append_of_le_length bound]
    have freshAuthorized : ∀ block ∈ next.trace.drop prior.length, authorized block.selected := by
      intro block member
      rw [nextTrace, List.drop_append_of_le_length bound] at member
      rcases List.mem_append.mp member with old | new
      · exact earlierAuthorized block old
      · cases List.mem_singleton.mp new
        exact selectedProof
    rw [← List.append_assoc]
    exact ⟨_, next, keeps, freshAuthorized⟩

/-- An edge on the fresh replay of this ticket at the actual returned
path. This is independent of any (potentially ambiguous) inventory split. -/
def ReplayScope (book : Book) (key : Ticket) (result : Result) (edge : Edge) : Prop :=
  ∃ tip common fresh, key = ticket book tip ∧
    rewind book.current.generation book.current.active (handles book tip) = .ok common ∧
    Suffix common fresh result.book.current.active ∧ edge ∈ fresh

/-- A fixed choice of extraction for each original replay edge. The worker
adapter must prove that the set of authorized families is nonempty before
this choice can be used. No inventory or conservation fact is an input. -/
structure ExtractionChoice (p : Interpreters) (primitives : Primitives)
    (authorized : ∀ {e}, SelectedFamily p primitives e → Prop) where
  pick : ∀ e : Edge, (∃ f : SelectedFamily p primitives e, authorized f) →
    {f : SelectedFamily p primitives e // authorized f}

namespace ExtractionChoice

variable {p : Interpreters} {primitives : Primitives}
  {authorized : ∀ {e}, SelectedFamily p primitives e → Prop}

/-- Use when no particular choice of the source-authorized rows is preferred. -/
noncomputable def arbitrary (route : ∀ {e}, SelectedFamily p primitives e → Prop) :
    ExtractionChoice p primitives route :=
  ⟨fun _ existsFamily => ⟨existsFamily.choose, existsFamily.choose_spec⟩⟩

def Chosen (selection : ExtractionChoice p primitives authorized) {e}
    (family : SelectedFamily p primitives e) : Prop :=
  ∃ available, (selection.pick e available).val = family

theorem Chosen.authorizedAt {selection : ExtractionChoice p primitives authorized} {e}
    {family : SelectedFamily p primitives e} (chosen : selection.Chosen family) : authorized family := by
  obtain ⟨available, rfl⟩ := chosen
  exact (selection.pick e available).property

/-- Proofs of availability cannot select different raw representatives.
Equal projected amounts or equal commitments alone would not suffice. -/
theorem Chosen.unique {selection : ExtractionChoice p primitives authorized} {e}
    {a b : SelectedFamily p primitives e} (left : selection.Chosen a) (right : selection.Chosen b) : a = b := by
  obtain ⟨_, rfl⟩ := left
  obtain ⟨_, rfl⟩ := right
  rfl

end ExtractionChoice

/-- The incumbent is fixed up to the cut. For each later original edge,
both creator lookup and the current spend use the designated extraction,
not all alternative assignments capable of verifying the same proofs. -/
structure ReplayEdgeSecurity {p primitives base notes witnesses subsequent} {book : Book} {priorEdges priorInventory}
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory)
    (key : Ticket) (result : Result)
    {authorized : ∀ {e}, SelectedFamily p primitives e → Prop}
    (selection : ExtractionChoice p primitives authorized) (edge : Edge) : Prop extends ReplayDomain edge where
  origin : ∀ {parent edges current}
    (retained : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) parent edges current),
    parent.state = edge.before →
    (∃ after, Suffix ⟨edge.after, edge :: parent.records⟩ after result.book.current.active) →
    let k := priorEdges.length - (book.current.active.records.length - key.ancestor)
    retained.trace.take k = incumbent.trace.take k →
    (∀ block ∈ retained.trace.drop k, selection.Chosen block.selected) →
    ∀ (family : SelectedFamily p primitives edge), selection.Chosen family →
    OpeningSecurity p primitives base notes witnesses (cutAuthority notes witnesses subsequent)
      parent current (retained.creators cut) family.authorized.openings

/-- The selected result contains the exact rewound source prefix, the
fresh authorized source families, and accounting at the worker's actual
returned state. The old prefix is restricted, never re-extracted. -/
def Published {p primitives base notes witnesses subsequent} {book : Book} {priorEdges priorInventory}
    (key : Ticket) (result : Result)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory)
    (priorAuthorized authorized : ∀ {e}, SelectedFamily p primitives e → Prop) : Prop :=
  let initial := Inventory.initial notes
  ∃ tip common prior atCut removed fresh live,
    ∃ (kept : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent) base initial common prior atCut)
      (next : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
        base initial result.book.current.active (prior ++ fresh) live),
    key = ticket book tip ∧ Greatest book.tips book.limits book.current.active tip ∧
    Matches result.book.current.active tip.path ∧
    rewind book.current.generation book.current.active (handles book tip) = .ok common ∧
    Suffix common removed book.current.active ∧ priorEdges = prior ++ removed ∧
    removed.length = (handles book tip).length ∧ Suffix common fresh result.book.current.active ∧
    fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
    kept.trace = incumbent.trace.take prior.length ∧ next.trace.take prior.length = kept.trace ∧
    (∀ block ∈ next.trace.drop prior.length, authorized block.selected) ∧
    (∀ block ∈ next.trace, priorAuthorized block.selected) ∧
    CutAgreement base.state initial result.book.current.active.state live (skippedValue (prior ++ fresh)) ∧
    assetValue result.book.current.active.state live + skippedValue (prior ++ fresh) + permittedLoss (prior ++ fresh) =
      assetValue base.state initial + scheduledIssuance base.state result.book.current.active.state +
        seedCredit base.state result.book.current.active.state

/-- Compose a worker's original observations and opening constructors with
the restriction of a particular incumbent source inventory. -/
theorem publication_of_suffix {p primitives base notes witnesses subsequent} {book : Book}
    {key result priorInventory priorEdges tip common fresh}
    {priorAuthorized authorized : ∀ {e}, SelectedFamily p primitives e → Prop}
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory)
    (old : ∀ block ∈ incumbent.trace, priorAuthorized block.selected)
    (extendAuthorization : ∀ {e} (family : SelectedFamily p primitives e), authorized family → priorAuthorized family)
    (pedersen : p.pedersen = tree)
    (withinCut : book.current.active.records.length - key.ancestor ≤ priorEdges.length)
    (owns : key = ticket book tip) (best : Greatest book.tips book.limits book.current.active tip)
    (agreement : Matches result.book.current.active tip.path)
    (rewindOk : rewind book.current.generation book.current.active (handles book tip) = .ok common)
    (suffix : Suffix common fresh result.book.current.active)
    (sources : fresh.map Edge.source = (replacement book tip).map Candidate.source)
    (seen : ∀ e ∈ fresh, CutObservation p e)
    (selection : ExtractionChoice p primitives authorized)
    (security : ∀ e, ReplayScope book key result e → ReplayEdgeSecurity cut incumbent key result selection e)
    (select : ∀ e ∈ fresh, StateInvariant e.before → ActionEra e.result.prepared →
      ∃ family, authorized (e := e) family) :
    Published key result incumbent priorAuthorized selection.Chosen := by
  have within : (handles book tip).length ≤ priorEdges.length := by
    rw [owns] at withinCut
    simpa [handles, ticket, Nat.min_eq_left (Nat.sub_le _ _)] using withinCut
  obtain ⟨prior, atCut, removed, kept, gone, order, count, fixed⟩ := incumbent.restrict within rewindOk
  have scope e (mem : e ∈ fresh) : ReplayScope book key result e := ⟨tip, common, fresh, owns, rewindOk, suffix, mem⟩
  have handlesCount : (handles book tip).length = book.current.active.records.length - key.ancestor := by
    rw [owns]
    simp [handles, ticket]
  have len : priorEdges.length - (book.current.active.records.length - key.ancestor) = prior.length := by
    rw [← handlesCount, ← count, order, List.length_append, Nat.add_sub_cancel]
  obtain ⟨live, next, retains, opens⟩ := kept.extend (authorized := selection.Chosen) cut pedersen suffix seen
    (fun e mem => (security e (scope e mem)).toReplayDomain) (fun e mem parent era =>
      let available := select e mem parent era
      ⟨(selection.pick e available).val, available, rfl⟩) (by
      intro e mem parent edges current retained same onPath unchanged authorizedPrefix family auth
      apply (security e (scope e mem)).origin retained same onPath
      · rw [len, unchanged, fixed]
      · simpa only [len] using authorizedPrefix
      · exact auth)
  have authorizedNext : ∀ block ∈ next.trace, priorAuthorized block.selected := by
    intro block member
    rw [← List.take_append_drop prior.length next.trace] at member
    rcases List.mem_append.mp member with earlier | freshBlock
    · rw [retains, fixed] at earlier
      exact old block (List.mem_of_mem_take earlier)
    · exact extendAuthorization block.selected (opens block freshBlock).authorizedAt
  exact ⟨tip, common, prior, atCut, removed, fresh, live, kept, next, owns, best, agreement, rewindOk, gone, order, count,
    suffix, sources, fixed, retains, opens, authorizedNext, next.history.agreement cut.openings.valid,
    next.history.conservation cut.openings.valid⟩

end Zcash.Chain.Historical.Monetary
