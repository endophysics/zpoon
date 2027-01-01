import Zcash.Runtime.Historical.LocalHistoryExecution
import Zcash.Runtime.Historical.WorkerLocalExecution

namespace Zcash.Runtime.Historical.BranchProbe.LocalHistory

open WorkerReplay WorkerPublication WorkerAttempt WorkerAuthorization
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Primitives

/-- The selected worker's proof and state inventories refer to this actual
installed edge. These are readback, not completeness hypotheses. -/
abbrev Observed (p : Interpreters) (providers : Providers) (edge : Edge) : Prop :=
  LocalProofObserved p LocalDecision.check .fullLocal providers.localSapling edge ∧
    LocalStateObserved p providers.state providers.receiptMode edge

theorem checkedDelivery_configured {source ready checked limit providers equihash replay p}
    (selected : WorkerLocalExecution.LocalSelection p providers) (sprout : providers.localSprout = true)
    (step : CheckedDelivery ready checked source (fun _ => True) limit
      (attemptWith providers limit (configured providers equihash replay))) :
    CheckedDelivery ready checked source (Observed p providers) limit
      (attemptWith providers limit (configured providers equihash replay)) := by
  have observed := checkedDelivery_readback (additional := Observed p providers) step (fun _ _ _ done =>
    WorkerLocalExecution.configured_attempt (equihash := equihash) (replay := replay) selected sprout done)
  intro c x tail after s job bytes permitted live room
  obtain ⟨ok,t,ran,next,state,_,seen⟩ := observed c x tail after s job bytes permitted live room
  exact ⟨ok,t,ran,next,state,seen⟩

/-- Stored normalized receipts are not externally supplied again. Their
authoritative ordered job list is read from the contender's own original
scope, then projected by the actual replay backend to the empty schedule. -/
theorem replay_receipts_empty {p providers sdk edge}
    (selection : BranchProbe.LocalSelection LocalDecision.check (.local sdk) providers)
    (observed : LocalProofObserved p LocalDecision.check .fullLocal providers.localSapling edge) :
    replayReceipts providers edge.result.receipts = [] := by
  obtain ⟨out,same,done⟩ := observed
  rw [← same]
  have empty : (replayReceipts providers out.result.receipts).map (·.job) = [] := by
    rw [replayReceipts_jobs, LocalState.receipt_jobs_eq done.source.residual]
    have mode : ProofMode.receiptMode .fullLocal providers.localSapling.isSome = providers.receiptMode := by
      rw [Providers.receiptMode,selection.action]
    rw [mode]
    exact WorkerInventory.configured_wire selection done.source.prepareBlock
  exact List.map_eq_nil_iff.mp empty

/-- Every stored replacement candidate corresponds to one actual source
occurrence on the nominated path. The filtering does not erase the raw
buffer or receipt time with the internal proof rows. -/
theorem replacement_receipts_empty {p providers sdk book tip}
    (selection : BranchProbe.LocalSelection LocalDecision.check (.local sdk) providers)
    (observed : ∀ e ∈ tip.path.records, LocalProofObserved p LocalDecision.check .fullLocal providers.localSapling e)
    {x : Candidate} (entered : x ∈ replacement book tip) : replayReceipts providers x.receipts = [] := by
  obtain ⟨edge,member,rfl⟩ := List.mem_map.mp entered
  exact replay_receipts_empty selection (observed edge (List.mem_reverse.mp (List.mem_of_mem_drop member)))

/-- Source header work is accumulated on the retained edge list itself;
this projection does not require the genesis to have a native certificate. -/
theorem SourceSpine.work {source root path p check mode keys}
    (spine : SourceSpine source root path) (genesis : GenesisWork root root.chainWork)
    (checked : ∀ e ∈ path.records, LocalProofObserved p check mode keys e) :
    SourceTotal path path.state.chainWork := by
  have work {base fresh tip} (journal : Suffix base fresh tip)
      (initial : SourceTotal base base.state.chainWork)
      (checked : ∀ e ∈ tip.records, LocalProofObserved p check mode keys e) :
      SourceTotal tip tip.state.chainWork := by
    induction journal with
    | here => exact initial
    | @next earlier parent issued input result _ ih =>
      obtain ⟨out, same, proof⟩ := checked ⟨issued,input,parent.state,result⟩ (by simp)
      change out.result = result at same
      subst result
      have bound := proof.source.preparation.binding
      obtain ⟨_,_,⟨_,_,_,_,_,canonical,_⟩⟩ := proof.source.preparation.admission.header
      obtain ⟨target,decoded,_⟩ := canonical
      change Zcash.Header.Compact.decodeCompact out.result.commitments.projection.block.nBits = some target at decoded
      have hw : Zcash.Header.Compact.workFor out.result.prepared.block.nBits = some (2 ^ 256 / (target + 1)) := by
        rw [show out.result.prepared.block = out.result.commitments.projection.block from bound.2.1]
        simp [Zcash.Header.Compact.workFor,decoded]
      obtain ⟨_,_,_,_,_,_,_,_,_,effects,_⟩ := proof.source.transition
      have score := effects.2.2.2.1
      change out.result.after.chainWork = out.result.prepared.before.chainWork +
        (Zcash.Header.Compact.workFor out.result.prepared.block.nBits).getD 0 at score
      rw [show out.result.prepared.before = parent.state from bound.1,hw] at score
      change SourceTotal _ out.result.after.chainWork
      rw [score]
      exact .step (ih fun e mem => checked e (List.mem_cons_of_mem _ mem))
        ((Zcash.Header.Compact.workFor_eq_some_iff _ _).mp hw)
  exact work spine.records (.genesis genesis) checked

theorem invariant_of_suffix {base fresh tip p check mode keys} (journal : Suffix base fresh tip)
    (initial : StateInvariant base.state) (checked : ∀ e ∈ fresh, LocalProofObserved p check mode keys e) :
    StateInvariant tip.state := by
  induction journal with
  | here => exact initial
  | @next earlier parent issued input result _ ih =>
    obtain ⟨out,same,seen⟩ := checked ⟨issued,input,parent.state,result⟩ (by simp)
    have prior := ih (fun e mem => checked e (List.mem_append_left _ mem))
    simpa only [same] using seen.source.invariant prior

theorem derived_of_suffix {base fresh tip p check mode keys profile} (journal : Suffix base fresh tip)
    (initial : GenesisDerived profile base.state) (checked : ∀ e ∈ fresh, LocalProofObserved p check mode keys e) :
    GenesisDerived profile tip.state := by
  induction journal with
  | here => exact initial
  | @next earlier parent issued input result _ ih =>
    obtain ⟨out,same,seen⟩ := checked ⟨issued,input,parent.state,result⟩ (by simp)
    have prior := ih (fun e mem => checked e (List.mem_append_left _ mem))
    have step := (acceptPrepared_success_state_effects _ _ _ seen.source.installation).1
    change ParentExtension out.result.checked.scope.prepared.before out.result.after out.result.prepared.block at step
    rw [seen.source.preparation.binding.1] at step
    change out.result = result at same
    simpa only [same] using GenesisDerived.extend (profile := profile) parent.state out.result.after out.result.prepared.block prior step

/-- The same freshly issued state transitions expose their installed monetary
operations. Private backing still requires the separate cut and opening
hypotheses of `streamedFullLocalOpened`. -/
theorem Observed.installation {p providers edge} (seen : Observed p providers edge)
    (prior : StateInvariant edge.before) : Zcash.Chain.Historical.Monetary.Installation edge :=
  seen.2.monetary prior

theorem installations_of_suffix {base fresh tip p providers} (journal : Suffix base fresh tip)
    (initial : StateInvariant base.state) (checked : ∀ e ∈ fresh, Observed p providers e) :
    ∀ e ∈ fresh, Zcash.Chain.Historical.Monetary.Installation e := by
  induction journal with
  | here => simp
  | @next earlier parent issued input result prior ih =>
    have old : ∀ e ∈ earlier, Observed p providers e := fun e mem => checked e (List.mem_append_left _ mem)
    have parentInvariant := invariant_of_suffix prior initial (fun e mem => (old e mem).1)
    intro e mem
    rcases List.mem_append.mp mem with oldMem | newest
    · exact ih old e oldMem
    · rcases List.mem_singleton.mp newest with rfl
      exact (checked _ (by simp)).installation parentInvariant

/-- Finite source checks from a supplied checked cut extend the invariant
and expose the inventory of every actual attempt in the installed prefix. -/
theorem configured_cut {source ready checked limit providers equihash replay p c blocks final s job bytes rows context spool failed}
    (selected : WorkerLocalExecution.LocalSelection p providers) (sprout : providers.localSprout = true)
    (prior : StateInvariant c.active.state) (route : Itinerary source c.active.state blocks final)
    (limitEq : limit = c.generation + blocks.length)
    (step : CheckedDelivery (Live ready HistoryStaged.jobBound (rows.quota bytes))
      (fun input => Live (checked input) HistoryStaged.jobBound (rows.quota bytes)) source (fun _ => True) limit
      (attemptWith providers limit (configured providers equihash replay)))
    (storage : AttemptStorage ready checked ⟨c,[],blocks,job,bytes,s⟩ rows
      (attemptWith providers limit (configured providers equihash replay)) context spool failed)
    (initial : ready c blocks job bytes s)
    (issuances : blocks.length ≤ WorkerResources.availableJobs HistoryStaged.jobBound job)
    (measured : rows.attempts.length = blocks.length) :
    At (switchM (persistAttempt context spool failed (attemptWith providers limit (configured providers equihash replay)))
      c [] blocks) s (fun out t =>
      out.failure = none ∧ out.progress = blocks.length ∧ out.published.active.state = final ∧
      out.published.generation = c.generation + max blocks.length 1 ∧ StateInvariant out.published.active.state ∧
      (∃ nextBytes, ready ⟨out.published.active,c.generation + blocks.length⟩ [] (job + blocks.length) nextBytes t) ∧
      ∃ fresh, Suffix c.active fresh out.published.active ∧ fresh.map Edge.source = blocks.map Candidate.source ∧
        ∀ edge ∈ fresh, Observed p providers edge) := by
  subst limit
  refine (checked_cut route (checkedDelivery_configured selected sprout step) storage initial issuances measured).weaken ?_
  rintro _ _ ⟨ok,count,state,generation,⟨bytes,live⟩,fresh,suffix,originals,seen⟩
  exact ⟨ok,count,state,generation,invariant_of_suffix suffix prior (fun e mem => (seen e mem).1),
    ⟨bytes,live.1.1⟩,fresh,suffix,originals,seen⟩

end Zcash.Runtime.Historical.BranchProbe.LocalHistory
