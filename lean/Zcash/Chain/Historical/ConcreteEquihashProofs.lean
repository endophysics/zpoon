module

public import Zcash.Chain.Historical.SelectionProofs
public import Zcash.Validation.Historical.ConcreteEquihashProofs

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Primitives.Historical
open ConcreteEquihash
open Zcash.Chain.Historical.PoolLedger

/-- Source residual of the actual checked step: no full native header interpretation. -/
def EquihashResidual (primitives : HistoricalPrimitives) (edge : Edge) : Prop :=
  FaithfulBlockProjection primitives edge.source.raw edge.result.commitments.projection.block ∧
  ProviderResidual primitives edge.source.raw edge.before edge.result.commitments.projection.block
    edge.result.prepared edge.result.receipts

abbrev EquihashChecked (e : Edge) : Prop := checkCandidate e.result.checked.scope e.result.receipts = .ok ()

theorem validateEquihash_observed {p c candidate ok}
    (accepted : validateEquihash p c candidate = .ok ok) :
    Observed p.sha p.blake p.sinsemilla p.pedersen (recorded ok) ∧ EquihashChecked (recorded ok) := by
  obtain ⟨scope, ready, verified, finished⟩ := validateEquihash_steps accepted
  obtain ⟨_, same, rows, _, _, _⟩ :=
    MixedBlockValidation.finish_success_steps p.blake scope candidate.receipts ok.result finished
  exact ⟨.pure ready finished, by simpa only [EquihashChecked, recorded, same, rows] using verified⟩

theorem validateEquihash_refines (p : Interpreters) : Refines p (validateEquihash p) :=
  fun _ _ _ accepted => (validateEquihash_observed accepted).1

/-- The selected local gate discharges exactly solution validity on the bytes of this actual
    source-bound accepted transition. All unrelated receipt and contextual rules stay intact. -/
theorem Observed.localEquihashTransition {sha hash sinsemilla pedersen e primitives}
    (observed : Observed sha hash sinsemilla pedersen e) (parent : AcceptedHistory e.before)
    (checked : EquihashChecked e) (residual : EquihashResidual primitives e) :
    Solution (nextNativeContext e.source.raw e.before e.result.commitments.projection.block e.result.prepared.era) ∧
      SourceRawBlockTransition (realized primitives) e.source.raw e.before
        e.result.commitments.projection.block e.source.receivedAt e.result.receipts e.after := by
  have solution := checkCandidate_source observed.source.1 checked
  have step := (observed.ledgerStep parent).1.accepted
  have provider : HistoricalProviderContract (realized primitives) e.source.raw e.before
      e.result.commitments.projection.block e.result.prepared e.result.receipts := by
    intro j r jmem rmem good
    exact (residual.2 j r jmem rmem good).realize solution
  exact ⟨solution, matching_projection residual.1, e.result.prepared, step,
    native_meanings_from_exact_shapes _ _ _ _ _ _ step.exactReceiptShapes provider⟩

/-- Real local genesis initialization creates the fully sourced root, without a prior history
    or opaque Equihash theorem. Header target, Merkle, sigops and full DTO faithfulness remain. -/
theorem localEquihashGenesis {primitives profile raw block receipt state}
    (accepted : initializeRaw profile raw block receipt = .ok state)
    (projection : FaithfulBlockProjection primitives raw block)
    (header : HeaderResidual primitives (genesisNativeContext raw profile block) receipt) :
    FullSource (realized primitives) ⟨state, []⟩ := by
  have h := initializeRaw_success accepted
  exact .genesis raw profile block receipt state
    (initializeGenesis_success_origin profile block receipt state h.1) (matching_projection projection) ⟨h.2.1, header⟩

/-- Composition along exactly the chronological replacement suffix. An optional retained earlier
    prefix is a separate origin hypothesis, not a local execution claim about earlier blocks. -/
theorem Forward.localEquihashHistory {sha hash sinsemilla pedersen base edges tip primitives}
    (forward : Forward sha hash sinsemilla pedersen base edges tip)
    (history : BranchHistory sha hash sinsemilla pedersen base)
    (origin : FullSource (realized primitives) base)
    (checks : ∀ e ∈ edges, EquihashChecked e ∧ EquihashResidual primitives e) :
    FullSource (realized primitives) tip := by
  induction forward with
  | here => exact origin
  | @next earlier parent issued input result path observed ih =>
    have prior := ih (fun e he => checks e (List.mem_append_left _ he))
    obtain ⟨checked, residual⟩ := checks ⟨issued, input, parent.state, result⟩ (by simp)
    exact .step prior (observed.localEquihashTransition (path.history history).ledgerEpoch.1 checked residual).2

/-- The very result installed by the opt-in checker has both the full independent source
    transition and the local solution predicate, and extends the exact retained history. -/
theorem localEquihashInstalled {p c candidate ok primitives}
    (accepted : validateEquihash p c candidate = .ok ok) (history : Certified p c.active)
    (origin : FullSource (realized primitives) c.active)
    (residual : EquihashResidual primitives (recorded ok)) :
    FullSource (realized primitives) (install ok).active ∧
      Certified p (install ok).active ∧
      Solution (nextNativeContext candidate.source.raw c.active.state
        ok.result.commitments.projection.block ok.result.prepared.era) := by
  obtain ⟨observed, checked⟩ := validateEquihash_observed accepted
  obtain ⟨solution, transition⟩ := observed.localEquihashTransition history.ledgerEpoch.1 checked residual
  exact ⟨.step origin transition, .step history observed, solution⟩

end Zcash.Chain.Historical.Branch

namespace Zcash.Chain.Historical.Selection

open Zcash.Validation.Historical Zcash.Primitives.Historical Branch ConcreteEquihash

/-- The selected greatest-work result uses the actual registry, permitted comparison set and
    checked original edges. Every eligible suffix from the locally checked genesis is covered. -/
theorem localEquihashGreatest {p : Interpreters} {s : Book} {t : Tip} {state profile raw block receipt primitives}
    (registry : Registry p ⟨state, []⟩ s) (winner : winner s = some t)
    (genesis : initializeRaw profile raw block receipt = .ok state)
    (projection : FaithfulBlockProjection primitives raw block)
    (header : HeaderResidual primitives (genesisNativeContext raw profile block) receipt)
    (checked : ∀ u ∈ eligible s, ∀ e ∈ u.path.records, EquihashChecked e ∧ EquihashResidual primitives e) :
    Greatest s.tips s.limits s.current.active t ∧
      ∀ u ∈ eligible s, FullSource (realized primitives) u.path ∧ SourceAcceptedHistory (realized primitives) u.path.state := by
  refine ⟨greatest registry winner, ?_⟩
  intro u member
  obtain ⟨edges, forward⟩ := registry.rooted u ((eligible_iff.mp member).1)
  have source := forward.localEquihashHistory registry.rootHistory
    (localEquihashGenesis genesis projection header) (fun e he => checked u member e (by
      simpa [forward.records] using he))
  exact ⟨source, source.accepted⟩

end Zcash.Chain.Historical.Selection
