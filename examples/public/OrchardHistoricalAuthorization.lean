import Zcash.Runtime.Historical.LocalPublication

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Primitives.Ironwood
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Pools.Orchard.Statement
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Runtime.Historical.BranchProbe Zcash.Runtime.Historical.RedJubjub

/-- Read the verifier revision and original proof span at a covered ordinal
in the actual installed child. This is authorization, not extraction. -/
example {keys before frame step out raw sinsemilla pedersen} {slot : Nat} {job : Job}
    (ran : Returned (historicalStep LocalDecision.check .fullLocal keys before frame) step)
    (success : step.finished = some out) (original : frame.original raw)
    (prepare : ∀ scope, frame.admits scope → frame.prepared Sha256.hash Blake2b256.hash before scope)
    (exchanges : frame.exchanges Blake2b256.hash sinsemilla pedersen) (parent : StateInvariant before)
    (state : frame.stateMode.enabled = true)
    (covered : (LocalAuthorization.jobs out.result.checked.scope)[slot]? = some job) :
    step.installed = out.result.after ∧
      HistoricalStatePlacement frame (ProofMode.fullLocal.receiptMode keys.isSome) out.result ∧
      ∃ inventory site, out.action = some inventory ∧ inventory.val[slot]? = some site ∧ site.source.job = job ∧
        site.source.pool.revision out.result.prepared.era = some site.source.revision ∧
        Selected.Accepted (input site.source site.plan) ∧
        (input site.source site.plan).proof = site.source.tail.proof.extract raw ∧
        (∀ use ∈ site.plan.actions, use.inputs.instanceValues.length = instanceArity site.source.revision) ∧
        ActionAuthorization.Verification (RedPallas.algorithms LocalDecision.aggregate) site.source site.plan := by
  obtain ⟨installed, done, placed⟩ :=
    historicalState_installed ran success original prepare exchanges state
  obtain ⟨inventory, site, found, indexed, owner, source, _, _, accepted, signed, _, _⟩ :=
    done.source.selectedAuthorizationAt parent covered
  exact ⟨installed, placed, inventory, site, found, indexed, owner, source.selected.revision, accepted,
    congrArg site.source.tail.proof.extract source.bytes, fun _ => site.logicalArity, signed⟩

/-- With native authorization retained, the state-only actor reads the same
original wire rows. The caller does not provide a successful collection or
placement, including when RedPallas attachment comparison is enabled. -/
example {before frame step out raw sinsemilla pedersen}
    (ran : Returned (historicalStateOnlyStep before frame) step)
    (success : step.finished = some out) (original : frame.original raw)
    (prepare : ∀ scope, frame.admits scope → frame.prepared Sha256.hash Blake2b256.hash before scope)
    (exchanges : frame.exchanges Blake2b256.hash sinsemilla pedersen) (state : frame.stateMode.enabled = true) :
    step.installed = out.after ∧
      ∃ (scope : MixedBlockValidation.Prepared),
        let plan : LocalState.Plan := ⟨frame.stateMode, .native, scope⟩
        ∃ (wire residual : List Receipt) (packet : LocalState.Materialized plan),
          frame.wireRows wire ∧ frame.normalizedRows plan wire residual ∧ LocalState.Installed plan packet out := by
  obtain ⟨installed, _, placed⟩ := historicalStateOnly_installed ran success original prepare exchanges state
  obtain ⟨scope, wire, residual, _, packet, decoded, normalized, _, _, placement⟩ := placed
  exact ⟨installed, scope, wire, residual, packet, decoded, normalized, placement⟩

/-- The branch worker returns both inventories with the installed child; a
caller does not need to re-run authorization after choosing to install it. -/
example {p providers realize sprout limit c x} {ok : Checked c x}
    (laws : LocalIOExchanges p providers realize .fullLocal)
    (ran : Returned (attemptWith providers limit realize sprout (standaloneAction .fullLocal) c x) (.ok ok))
    (parent : StateInvariant c.active.state) :
    ∃ (out : Finished LocalDecision.check) (same : out.result = ok.result),
      (install ok).active.state = out.result.after ∧
      ok.localAction = same ▸ out.action.map (⟨LocalDecision.check, ·⟩) ∧
      out.SaplingChecked providers.localSapling ∧ out.FullActions x.source.raw providers.localSapling := by
  obtain ⟨out, same, installed, _, action, done, authorized⟩ :=
    attemptWithLocalAuthorization_installed laws ran parent
  exact ⟨out, same, installed, action, done.source.sapling, authorized⟩

/-- The selected replacement is the greatest eligible tip. Each fresh edge
replays under its own parent and retains its own original authorization. -/
example {p providers realize sprout limit book owner result}
    (laws : LocalIOExchanges p providers (replayBackend providers realize) .fullLocal)
    (active : RetainedProofs p LocalDecision.check .fullLocal providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book, RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (ran : Returned (publishRetained providers limit realize sprout (standaloneAction .fullLocal) book owner) result)
    (success : result.status = .published) :
    ∃ tip base fresh, Greatest book.tips book.limits book.current.active tip ∧
      Matches result.book.current.active tip.path ∧
      rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
      Suffix base fresh result.book.current.active ∧ fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
      ∀ edge ∈ fresh, ∃ out : Finished LocalDecision.check,
        out.result = edge.result ∧ out.FullActions edge.source.raw providers.localSapling := by
  obtain ⟨_, tip, base, fresh, _, greatest, agrees, cut, suffix, sources, _, checked⟩ :=
    publishLocalAuthorizationM laws active contenders ran success
  refine ⟨tip, base, fresh, greatest, agrees, cut, suffix, sources, fun edge member => ?_⟩
  obtain ⟨out, same, _, authorized⟩ := checked edge member
  exact ⟨out, same, authorized⟩

/-- A fixed-revision creator can enter an opening argument on its own
revision only with the caller's separate extraction and security premises.
No corresponding `KnowledgeRevision` evidence exists for the original key. -/
example {prepared projection raw source plan primitives} {T : Type} {transcript : T}
    (original : ActionAuthorization.Occurrence.Original source prepared projection raw)
    (fixed : source.revision = .fixedPostNu62)
    (inputs : ActionAuthorization.SourcePlan Pallas.group Blake2b256.hash source plan)
    (verified : ActionAuthorization.Verification (RedPallas.algorithms LocalDecision.aggregate) source plan)
    (extraction : ActionAuthorization.FiniteExtraction Pallas.group primitives
      (RedPallas.algorithms LocalDecision.aggregate) source plan transcript) :
    ∃ ws, OrderedActions (ActionRelation Pallas.group primitives .fixedPostNu62)
      (plan.actions.map ActionAuthorization.ActionUse.inputs) ws ∧ source.tail.balance = totalNet ws := by
  obtain ⟨ws, ordered, balance⟩ := verified.hiddenBalance original inputs Pallas.laws extraction
  exact ⟨ws, fixed ▸ ordered, balance⟩
