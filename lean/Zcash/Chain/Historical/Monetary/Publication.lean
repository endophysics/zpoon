module

public import Zcash.Chain.Historical.Monetary.Retained
public import Zcash.Chain.Historical.Monetary.OpeningMatch
public import Zcash.Chain.Historical.Ironwood.LocalRetained

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Branch Selection PoolLedger
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open UtxoProvenance Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Upgrades.Historical
open Zcash.Pools.Orchard.Statement (Primitives)
open Zcash.Pools.Sapling.NoteTree (Pedersen combine)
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

/-- Exact ordered source witness choices for the actual fresh suffix.
No installation, inventory transition or monetary equality is assumed.
The scoped opening relation is only for positive spends. -/
inductive ExtractedSuffix (primitives : Primitives) (hash : Blake2b256.Interpretation)
    (authority : Occurrence → InitialWitness) (consumed : Occurrence → Prop)
    (base : Path) (initial : Inventory) : Path → List Edge → Inventory → Prop where
  | here : ExtractedSuffix primitives hash authority consumed base initial base [] initial
  | next {parent earlier current issued source result origins}
      (prior : ExtractedSuffix primitives hash authority consumed base initial parent earlier current)
      (family : BlockOpenings ⟨issued, source, parent.state, result⟩ Zcash.Primitives.Pallas.group primitives hash)
      (era : ActionEra result.prepared) (frozen : SproutFrozen result.commitments.projection.block)
      (created : ∀ n ∈ (openedBatch ⟨issued, source, parent.state, result⟩ family.rows origins).creations,
        consumed n.occurrence → CreationAuthority family n (authority n.occurrence))
      (opened : ∀ s ∈ (openedBatch ⟨issued, source, parent.state, result⟩ family.rows origins).spends,
        0 < s.value → ∃ n ∈ current.creations, consumed n.occurrence ∧ SourceOpenedConsumption family parent authority s n) :
      ExtractedSuffix primitives hash authority consumed base initial
        ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩
        (earlier ++ [⟨issued, source, parent.state, result⟩])
        (current.advance (openedBatch ⟨issued, source, parent.state, result⟩ family.rows origins))

/-- Prior consumptions are preserved under the one selected authority
family. No raw nullifier equality for the new transactions is assumed. -/
def OpenedSpends (primitives : Primitives) (authority : Occurrence → InitialWitness) (inventory : Inventory) : Prop :=
  ∀ s ∈ inventory.spends, 0 < s.value →
    ∃ n ∈ inventory.creations, OpenedConsumption (fun id => (authority id).key primitives) s n

theorem ExtractedSuffix.checked {primitives hash authority consumed base initial tip edges live}
    {observed : Edge → Prop} {pedersen : Pedersen}
    (extracted : ExtractedSuffix primitives hash authority consumed base initial tip edges live)
    (seen : ∀ edge ∈ edges, observed edge)
    (install : ∀ {edge}, observed edge → StateInvariant edge.before → Installation edge)
    (sapling : ∀ {edge}, observed edge → SaplingAppended pedersen edge)
    (parent : StateInvariant base.state) (valid : initial.Valid)
    (tracked : InventoryTracked base.state initial) (nullifiers : ParentNullifiers base.state)
    (earlierOpenings : OpenedSpends primitives authority initial) :
    History base initial tip edges live ∧ OpenedSpends primitives authority live := by
  induction extracted with
  | here => exact ⟨.here, earlierOpenings⟩
  | @next prior earlier current issued source result origins _ family era frozen _ opened ih =>
    obtain ⟨cut, earlier⟩ := ih (fun edge mem => seen edge (List.mem_append_left _ mem))
    have returned := seen ⟨issued, source, prior.state, result⟩ (by simp)
    have h := install returned (cut.stateInvariant parent)
    have rows := family.readback h.transactions
    have p := cut.parentNullifiers nullifiers
    have tracks := cut.tracked tracked
    have interpreted : ∀ s ∈ current.spends ++
        (openedBatch ⟨issued, source, prior.state, result⟩ family.rows origins).spends, 0 < s.value →
        ∃ n ∈ current.creations, OpenedConsumption (fun id => (authority id).key primitives) s n := by
      intro s member positive
      rcases List.mem_append.mp member with old | new
      · exact earlier s old positive
      · obtain ⟨n, creator, _, linked⟩ := opened s new positive
        exact ⟨n, creator, linked.opened⟩
    obtain ⟨validStep, deltas⟩ := acceptedBatch era h.binding h.admission h.fold h.completed
      rows (cut.valid valid) tracks p interpreted
    obtain ⟨nextTracked, nextNullifiers⟩ := tracks.advance p
      (installedFreshEntries era h.binding h.admission h.fold h.completed) rows
      (h.leafCounts era (sapling returned))
    refine ⟨.next cut ⟨h, era, frozen, deltas.saplingDelta, deltas.orchardDelta, deltas.ironwoodDelta,
      validStep, nextTracked, nextNullifiers⟩, ?_⟩
    intro s member positive
    obtain ⟨n, creator, linked⟩ := interpreted s member positive
    exact ⟨n, List.mem_append_left _ creator, linked⟩

theorem ExtractedSuffix.append {primitives hash authority consumed base initial common prior atCut tip fresh live}
    (retained : ExtractedSuffix primitives hash authority consumed base initial common prior atCut)
    (freshOpened : ExtractedSuffix primitives hash authority consumed common atCut tip fresh live) :
    ExtractedSuffix primitives hash authority consumed base initial tip (prior ++ fresh) live := by
  induction freshOpened with
  | here => simpa only [List.append_nil] using retained
  | next _ family era frozen created opened ih =>
    simpa only [List.append_assoc] using ExtractedSuffix.next ih family era frozen created opened

/-- The positive consumptions of a retained prefix use the same authority
family as its subsequent suffix. This follows from the original witness
selection, without asking the caller for normalized spend matches. -/
theorem ExtractedSuffix.openedSpends {primitives hash authority consumed base initial tip edges live}
    (extracted : ExtractedSuffix primitives hash authority consumed base initial tip edges live)
    (prior : OpenedSpends primitives authority initial) : OpenedSpends primitives authority live := by
  induction extracted with
  | here => exact prior
  | next _ _ _ _ _ opened ih =>
    intro s member positive
    rcases List.mem_append.mp member with earlier | current
    · obtain ⟨note, creator, interpreted⟩ := ih s earlier positive
      exact ⟨note, List.mem_append_left _ creator, interpreted⟩
    · obtain ⟨note, creator, _, linked⟩ := opened s current positive
      exact ⟨note, List.mem_append_left _ creator, linked.opened⟩

/-- Before-cut authority is fixed by the certified initial opening, not
chosen a second time when the claimant supplies a suffix. -/
def cutAuthority (notes : List Note) (initial subsequent : Occurrence → InitialWitness)
    (id : Occurrence) : InitialWitness :=
  if id ∈ notes.map Note.occurrence then initial id else subsequent id

/-- Start a source-checked suffix from an accepted cut with any certified
initial inventory. There are no earlier post-cut consumptions to supply. -/
theorem ExtractedSuffix.atCertifiedCut {p primitives base notes witnesses authority consumed tip edges live}
    {observed : Edge → Prop} (cut : CertifiedCut p primitives base notes witnesses)
    (extracted : ExtractedSuffix primitives p.blake (cutAuthority notes witnesses authority) consumed
      base (Inventory.initial notes) tip edges live)
    (seen : ∀ edge ∈ edges, observed edge)
    (install : ∀ {edge}, observed edge → StateInvariant edge.before → Installation edge)
    (sapling : ∀ {edge}, observed edge → SaplingAppended p.pedersen edge) :
    History base (Inventory.initial notes) tip edges live := by
  exact (extracted.checked seen install sapling
    (acceptedHistory_stateInvariant _ cut.accepted.ledgerEpoch.1) cut.openings.valid cut.openings.tracked
    cut.openings.parentNullifiers (by simp [OpenedSpends, Inventory.initial])).1

/-- The selected result contains the exact rewound prefix and fresh checked
suffix, its branch-local inventory, and accounting at the actual returned
state. Greatest work is restricted to the represented admissible tips. -/
def Published (p : Interpreters) (primitives : Primitives) (base : Path) (notes : List Note)
    (witnesses : Occurrence → InitialWitness) (book : Book) (key : Ticket) (result : Result) : Prop :=
  let initial := Inventory.initial notes
  ∃ tip common prior atCut removed fresh live,
    key = ticket book tip ∧ Greatest book.tips book.limits book.current.active tip ∧
    Matches result.book.current.active tip.path ∧
    rewind book.current.generation book.current.active (handles book tip) = .ok common ∧
    History base initial common prior atCut ∧ Suffix common removed book.current.active ∧
    Suffix common fresh result.book.current.active ∧
    fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
    (∃ (authority : Occurrence → InitialWitness) (consumed : Occurrence → Prop),
      ExtractedSuffix primitives p.blake (cutAuthority notes witnesses authority) consumed
        base initial result.book.current.active (prior ++ fresh) live) ∧
    History base initial result.book.current.active (prior ++ fresh) live ∧
    CutAgreement base.state initial result.book.current.active.state live (skippedValue (prior ++ fresh)) ∧
    assetValue result.book.current.active.state live + skippedValue (prior ++ fresh) + permittedLoss (prior ++ fresh) =
      assetValue base.state initial + scheduledIssuance base.state result.book.current.active.state +
        seedCredit base.state result.book.current.active.state

/-- Extraction is scoped to the particular rewound prefix and actual fresh
observations returned by the worker, including every successful completion
on that suffix. The initial authority family is tied to the certified cut. -/
def ReplayExtraction (p : Interpreters) (primitives : Primitives) (base : Path)
    (notes : List Note) (witnesses : Occurrence → InitialWitness)
    (book : Book) (key : Ticket) (result : Result) (priorEdges : List Edge) (priorInventory : Inventory)
    (observed : Edge → Prop) : Prop :=
  ∀ {winner common fresh}, key = ticket book winner →
    rewind book.current.generation book.current.active (handles book winner) = .ok common →
    Suffix common fresh result.book.current.active → (∀ edge ∈ fresh, observed edge) →
    ∀ {prior atCut removed}, History base (Inventory.initial notes) common prior atCut →
      History common atCut book.current.active removed priorInventory → priorEdges = prior ++ removed →
      ∃ (authority : Occurrence → InitialWitness) (consumed : Occurrence → Prop) (live : Inventory),
        ExtractedSuffix primitives p.blake (cutAuthority notes witnesses authority) consumed
          base (Inventory.initial notes) common prior atCut ∧
        ExtractedSuffix primitives p.blake (cutAuthority notes witnesses authority) consumed
          common atCut result.book.current.active fresh live

/-- Attach the monetary proof to an actual selected result independently of
the authority checker used by the selector. -/
theorem publication_of_suffix {p primitives base notes witnesses book key result priorInventory priorEdges tip common fresh}
    {observed : Edge → Prop} (cut : CertifiedCut p primitives base notes witnesses)
    (history : History base (Inventory.initial notes) book.current.active priorEdges priorInventory)
    (withinCut : book.current.active.records.length - key.ancestor ≤ priorEdges.length)
    (owns : key = ticket book tip) (best : Greatest book.tips book.limits book.current.active tip)
    (agreement : Matches result.book.current.active tip.path)
    (rewindOk : rewind book.current.generation book.current.active (handles book tip) = .ok common)
    (suffix : Suffix common fresh result.book.current.active)
    (sources : fresh.map Edge.source = (replacement book tip).map Candidate.source)
    (checked : ∀ e ∈ fresh, observed e)
    (install : ∀ {edge}, observed edge → StateInvariant edge.before → Installation edge)
    (sapling : ∀ {edge}, observed edge → SaplingAppended p.pedersen edge)
    (openings : ReplayExtraction p primitives base notes witnesses book key result priorEdges priorInventory observed) :
    Published p primitives base notes witnesses book key result := by
  have within : (handles book tip).length ≤ priorEdges.length := by
    rw [owns] at withinCut
    simpa [handles, ticket, Nat.min_eq_left (Nat.sub_le _ _)] using withinCut
  have valid := cut.openings.valid
  obtain ⟨prior, atCut, removed, retained, old, order, _⟩ := history.restrict within rewindOk
  obtain ⟨authority, consumed, live, earlier, extracted⟩ := openings owns rewindOk suffix checked retained old order
  have freshHistory := (extracted.checked checked install sapling
    (retained.stateInvariant (acceptedHistory_stateInvariant _ cut.accepted.ledgerEpoch.1))
    (retained.valid valid) (retained.tracked cut.openings.tracked) (retained.parentNullifiers cut.openings.parentNullifiers)
    (earlier.openedSpends (by simp [OpenedSpends, Inventory.initial]))).1
  have next := retained.append freshHistory
  exact ⟨tip, common, prior, atCut, removed, fresh, live, owns, best, agreement, rewindOk, retained, old.suffix,
    suffix, sources, ⟨authority, consumed, earlier.append extracted⟩, next, next.agreement valid, next.conservation valid⟩

end Zcash.Chain.Historical.Monetary
