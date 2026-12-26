module

public import Zcash.Chain.Historical.Lifecycle.Origin

@[expose] public section

namespace Zcash.Chain.Historical.Lifecycle

open Zcash.Types Zcash.Validation.Historical ShieldedHistory ShieldedEvents
open Zcash.Pools.Orchard.Statement ActionAuthorization
open NoteTreeValidation (InitialRootAgreement)

/-- The selected child and its owning Action share the very same edge. -/
abbrev Step (parent : Branch.Path) (issued : Nat) (input : Branch.Input)
    (result : MixedBlockValidation.Accepted) : Branch.Edge := ⟨issued, input, parent.state, result⟩

def child (parent : Branch.Path) (e : Branch.Edge) : Branch.Path := ⟨e.after, e :: parent.records⟩

variable {h : Branch.Interpreters} {parent : Branch.Path} {issued : Nat} {input : Branch.Input}
  {result : MixedBlockValidation.Accepted} {pool : Pool} {m : Model} {assign : Assignment}
  {s : Site (Step parent issued input result) pool} {call : Call} {w : AuxiliaryInputs}

/-- This is an assurance result, not a consensus input. The output path and
insertion concern this Action; no creator, old-leaf equality or root inverse
is part of its inputs. -/
structure AcceptedLifecycle (h : Branch.Interpreters) (m : Model) (a : Assignment)
    {parent issued input result pool} (s : Site (Step parent issued input result) pool)
    (call : Call) (w : AuxiliaryInputs) : Prop where
  history : Branch.Certified h parent
  step : Branch.Observed h.sha h.blake h.sinsemilla h.pedersen (Step parent issued input result)
  facts : Structural h parent issued input result pool s.txIndex s.index s.tx s.bundle s.action
  accounted : Accounted h m a s call w

theorem compose (history : Branch.Certified h parent)
    (edge : Branch.Observed h.sha h.blake h.sinsemilla h.pedersen (Step parent issued input result))
    (initial : InitialRootAgreement h.sinsemilla) (auth : Authorized h m s call)
    (laws : GroupLaws m.group) (returned : Returned m call (s.rows assign)) :
    ∃ aux, AcceptedLifecycle h m assign s call aux := by
  obtain ⟨aux, net⟩ := account edge history.mixed.poolHistory.1 auth laws returned
  exact ⟨aux, history, edge, structural history edge initial pool s.atTx s.selected s.atAction, net⟩

/-- From a real controller success, select the exact accepted job first. The
caller can supply a returned inventory for that plan, not for an equal-valued
transaction or a separately chosen signature use. -/
theorem checked {controller : Branch.Controller} {candidate : Branch.Candidate}
    {ok : Branch.Checked controller candidate} {check : Branch.Checker Id} {native}
    (sound : Branch.Refines h check) (history : Branch.Certified h controller.active)
    (success : check controller candidate = .ok ok) (initial : InitialRootAgreement h.sinsemilla)
    (site : Site (Step controller.active (controller.generation + 1) candidate.source ok.result) pool)
    (meaning : Meanings h m site native) :
    Structural h controller.active (controller.generation + 1) candidate.source ok.result pool
      site.txIndex site.index site.tx site.bundle site.action ∧
    ∃ selected, Authorized h m site selected ∧ ∀ a : Assignment, GroupLaws m.group →
      Returned m selected (site.rows a) → ∃ aux, AcceptedLifecycle h m a site selected aux := by
  have edge := sound controller candidate ok success
  obtain ⟨selected, auth⟩ := authorize history.mixed edge meaning
  exact ⟨structural history edge initial pool site.atTx site.selected site.atAction, selected, auth,
    fun _ laws returned => compose history edge initial auth laws returned⟩

namespace AcceptedLifecycle

variable (accepted : AcceptedLifecycle h m assign s call w)
include accepted

theorem insertion :
    UseAt m.group m.primitives pool (Branch.occurrences (child parent (Step parent issued input result)))
      (s.position parent) w := by
  obtain ⟨_, _, eq, canonical, _⟩ := accepted.facts.output
  have selected := canonical.1
  rw [eq] at selected
  exact ⟨s.event, call.source.revision, call.use.inputs, selected, accepted.accounted.auth.key,
    accepted.accounted.relation⟩

/-- Across every connected extension, including steps in different MMR epochs,
this concrete key is still installed and can occur only at its original index. -/
theorem persists {edges tip}
    (extension : Branch.Extension h (child parent (Step parent issued input result)) edges tip) :
    (poolState pool tip.state).nullifiers[s.action.nullifier]? = some s.action.nullifier ∧
    ∀ index (event : Event), (events pool (Branch.occurrences tip))[index]? = some event →
      event.action.nullifier = s.action.nullifier → index = s.position parent := by
  obtain ⟨_, _, eq, canonical, _⟩ := accepted.facts.output
  have selected := canonical.1
  rw [eq] at selected
  exact (persisted (pool := pool) (.step accepted.history accepted.step) extension selected).2

/-- Compare two actual uses, taking both to the same later accepted inventory.
An abandoned suffix cannot furnish either of these forward extensions. -/
theorem connected {edges tip} {parent' : Branch.Path} {issued' input' result' otherEdges}
    {other : Site (Step parent' issued' input' result') pool} {second aux}
    (later : AcceptedLifecycle h m assign other second aux)
    (left : Branch.Extension h (child parent (Step parent issued input result)) edges tip)
    (right : Branch.Extension h (child parent' (Step parent' issued' input' result')) otherEdges tip) :
    (preimage w = preimage aux → s.position parent = other.position parent') ∧
    (w.oldCommitment m.primitives ≠ none → old w = old aux → w.nk = aux.nk →
      s.position parent = other.position parent') := by
  have firstAt := accepted.insertion.extend (edges.map Branch.occurrence)
  have otherAt := later.insertion.extend (otherEdges.map Branch.occurrence)
  rw [← Witness.Observer.extension_occurrences left] at firstAt
  rw [← Witness.Observer.extension_occurrences right] at otherAt
  have inv := (left.history (.step accepted.history accepted.step)).inventories.2 pool
  exact ⟨exclude_repeat inv firstAt otherAt, exclude_same_note inv firstAt otherAt⟩

/-- No creator premise is needed, even for this conditional result. The public
Action, zero/nonzero flags, signature, nullifier and net are not waived. -/
theorem zero_or_path :
    (w.oldValue = 0 ∨ (call.use.inputs.enableSpends = true ∧
      w.path.Valid m.primitives w.cmOld.extract call.use.inputs.anchor)) ∧
    (w.newValue = 0 ∨ call.use.inputs.enableOutputs = true) ∧
    (call.source.revision = .postNu63 → call.use.inputs.disableCrossAddress = some false ∨ w.SameReceiver) ∧
    Insertion parent result pool s.txIndex s.index s.action.nullifier ∧
    Installed (Step parent issued input result) pool s.txIndex (totalNet (s.rows assign)) := by
  have rel := accepted.accounted.relation
  refine ⟨?_, rel.enableOutputCondition, rel.crossAddressCondition, accepted.facts.insertion, accepted.accounted.installed⟩
  by_cases zero : w.oldValue = 0
  · exact .inl zero
  · exact .inr ⟨rel.enableSpendCondition.resolve_left zero, rel.path_of_nonzero zero⟩

/-- Applies to *any* backed eligible cut, not only the first matching root. -/
theorem atCut {k} (cut : ParentCut h parent pool s.bundle.anchor k)
    (compatible : CompressionAgreement h.sinsemilla m.primitives) (positive : w.oldValue ≠ 0) :
    (∃ c, Earlier h parent pool k w c) ∨ OriginFailure h m.primitives parent pool k w :=
  origin_or_failure accepted.history cut accepted.accounted.auth.anchor compatible accepted.accounted.relation positive

/-- The conditional lifecycle consumer. The creator is derived before any
assumption is made about its verifier, authorities, or private opening. -/
theorem origin (compatible : CompressionAgreement h.sinsemilla m.primitives) (positive : w.oldValue ≠ 0) :
    ∃ k, ParentCut h parent pool s.bundle.anchor k ∧
      ((∃ c, Earlier h parent pool k w c) ∨ OriginFailure h m.primitives parent pool k w) := by
  obtain ⟨k, cut⟩ := accepted.facts.anchor
  exact ⟨k, cut, accepted.atCut cut compatible positive⟩

/-- Secure-revision creator route. The creator and spender consume one
assignment. Old rho is the *creator's* nullifier; no public mapping from
commitments to the spender's nullifier is asserted. -/
theorem matchCreator {k} {c : Creator pool} {other : Call}
    (cut : ParentCut h parent pool s.bundle.anchor k) (creation : Earlier h parent pool k w c)
    (auth : Authorized h m c.site other) (returned : Returned m other (c.site.rows assign)) :
    c.blockIndex < parent.records.length ∧ KnowledgeRevision other.source.revision ∧
    ∃ aux, (c.site.rows assign)[c.site.index]? = some aux ∧
      ActionRelation m.group m.primitives other.source.revision other.use.inputs aux ∧
      ((created other.use.inputs aux = old w ∧ w.oldCommitment m.primitives = some w.cmOld ∧
        decodeBase c.site.action.nullifier = some w.rhoOld) ∨ OpeningFailure m.primitives other.use.inputs aux w) := by
  have supported := returned.supported
  obtain ⟨_, _, _, _, order⟩ := returned
  exact ⟨Nat.lt_of_lt_of_le creation.beforeCut cut.within, supported,
    creation.opening accepted.accounted.relation auth order⟩

/-- Independent old-leaf provenance and the current original-byte insertion,
not the new output's inclusion path used backwards. -/
theorem consume (compatible : CompressionAgreement h.sinsemilla m.primitives) (positive : w.oldValue ≠ 0)
    (exclude : ∀ k, ParentCut h parent pool s.bundle.anchor k → ¬ OriginFailure h m.primitives parent pool k w) :
    ∃ k c, ParentCut h parent pool s.bundle.anchor k ∧ Earlier h parent pool k w c ∧
      Witness.Absent pool (Branch.occurrences parent) 0 (Branch.occurrences parent).length s.action.nullifier ∧
      Insertion parent result pool s.txIndex s.index s.action.nullifier ∧
      Installed (Step parent issued input result) pool s.txIndex (totalNet (s.rows assign)) := by
  obtain ⟨k, cut, outcome⟩ := accepted.origin compatible positive
  obtain ⟨c, earlier⟩ := outcome.resolve_right (exclude k cut)
  exact ⟨k, c, cut, earlier, accepted.facts.parentFresh, accepted.facts.insertion, accepted.accounted.installed⟩

end AcceptedLifecycle
end Zcash.Chain.Historical.Lifecycle
