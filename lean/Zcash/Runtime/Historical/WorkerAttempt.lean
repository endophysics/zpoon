module

public import Zcash.Runtime.Historical.WorkerAuthorization
public import Zcash.Runtime.Historical.WorkerReplayProofs
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Chain.Historical.BranchExec
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerAttempt

open WorkerPreparation WorkerReplay WorkerAuthorization Zcash.Chain.Historical.Branch Zcash.Validation.Historical

private theorem transport_bind_raw (act : Transport α) (next : α → Transport β) (s : WorkerReplay.World) :
    (act >>= next) s = EST.bind act.run (ExceptT.bindCont next) s := rfl

/-- Issuance, the named mode dispatch and diagnostic delivery are consecutive
operations of the actual worker. The capacity guard is tested *before* any
of them. This is not a statement about a second validation run. -/
theorem attempt_at {p realize c x limit b s u v w} {ok : Checked c x}
    (room : c.generation < limit) (issued : backend p s = .ok b u)
    (checked : (selectedChecker p (realize b) c x).run u = .ok (.ok (.ok ok)) v)
    (diagnostic : reportAttempt p c ok v = .ok () w) :
    attemptWith p limit realize c x s = .ok (.ok ok) w := by
  simp only [attemptWith, Nat.not_le_of_lt room, ↓reduceIte]
  simp only [bind, instMonadEIO._aux_13, EST.bind, tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    instMonadExceptOfEIO._aux_3, EST.tryCatch, issued, checked, diagnostic, EarlyReturn.runK, EarlyReturnT.return, EST.pure]
  rfl

/-- Full-local, partial local and comparison dispatch use the original
prepared scope and the one locally selected preauthorization token. The
result retains both inventories returned by the real staged finisher. -/
theorem local_at {providers : Providers} {b : Backend Transport} {c : Controller} {x : Candidate}
    {scope : MixedBlockValidation.Prepared} {calls : Exchanges Transport}
    {sprout : Option (MixedBlockValidation.SproutReady scope)}
    {token : Ironwood.Preauthorized providers.checkAction providers.actionMode scope}
    {out : Ironwood.Finished providers.checkAction} {s u v w z}
    (prepared : (prepareM b c x.source).run s = .ok (.ok (.ok scope)) u)
    (sprouted : (if providers.localSprout then some <$> MixedBlockValidation.prepareSprout scope else .ok none) = .ok sprout)
    (authorized : Ironwood.preauthorize providers.checkAction providers.actionMode scope = .ok token)
    (supplied : (b.authorize scope x.receipts).run u = .ok (.ok calls) v)
    (script : providers.script.check calls.receipts = true)
    (finished : (Ironwood.finishLocalProofsM providers.checkAction providers.actionMode providers.localSapling
      calls.blake calls.history calls.note calls.sapling b.job calls.noteJob scope calls.receipts sprout).run v =
        .ok (.ok (.ok out)) w)
    (inspection : (calls.inspect (.ok out.result)).run w = .ok (.ok ()) z) :
    ∃ (ok : Checked c x),
      (validateLocalProofsM providers.checkAction providers.actionMode providers.localSapling b
        providers.script providers.localSprout c x).run s = .ok (.ok (.ok ok)) z ∧
      ∃ same : out.result = ok.result, ok.localAuthorization = same ▸ out.sapling ∧
        ok.localAction = same ▸ out.action.map (⟨providers.checkAction, ·⟩) := by
  refine ⟨Checked.ofLocalProofs out, ?_, rfl,rfl,rfl⟩
  change prepareM b c x.source s = _ at prepared
  change b.authorize scope x.receipts u = _ at supplied
  change Ironwood.finishLocalProofsM providers.checkAction providers.actionMode providers.localSapling
    calls.blake calls.history calls.note calls.sapling b.job calls.noteJob scope calls.receipts sprout v = _ at finished
  change calls.inspect (.ok out.result) w = _ at inspection
  unfold validateLocalProofsM
  change EST.bind _ _ s = _
  simp only [transport_bind_raw, ExceptT.run, EST.bind, prepared, ExceptT.bindCont, sprouted, authorized, supplied, script,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Ironwood.finishPreauthorizedM_eq token, finished, inspection]
  rfl

/-- One source witness fixes the original plan, all normalization slots and
the final receipt vector. Nothing requires service for an unselected
scope or an arbitrary predicate on possible receipt vectors. -/
structure LocalPlan (p : Interpreters) (providers : Providers) (equihash replay : Bool)
    (parent : State) (x : Candidate) (after : State) where
  scope : MixedBlockValidation.Prepared
  prepared : MixedBlockValidation.prepare p.sha p.blake parent ⟨x.source.raw,0,x.source.raw.size⟩ x.source.receivedAt = .ok scope
  plan : MixedBlockProjection.Plan
  planned : MixedBlockProjection.planExact ⟨x.source.raw,0,x.source.raw.size⟩ = .ok plan
  supported : MixedBlockCommitments.Staged.ResourceBound plan
  sprout : Option (MixedBlockValidation.SproutReady scope)
  token : Ironwood.Preauthorized providers.checkAction providers.actionMode scope
  sprouted : (if providers.localSprout then some <$> MixedBlockValidation.prepareSprout scope else .ok none) = .ok sprout
  preauthorized : Ironwood.preauthorize providers.checkAction providers.actionMode scope = .ok token
  header : equihash = true → ConcreteEquihash.checkCandidate scope (suppliedRows providers replay x.receipts) = .ok ()
  proofRows : List Zcash.Primitives.Historical.Receipt
  signedRows : List Zcash.Primitives.Historical.Receipt
  finishedRows : List Zcash.Primitives.Historical.Receipt
  proofSchedule : JoinSplitPlan.Groth16Route.Source scope
    (JoinSplitSignatures.wireJobs providers.joinSplitSignatures
      (externalJobs providers.state (providers.receiptMode.jobs scope)))
    providers.sproutGroth16 (suppliedRows providers replay x.receipts) proofRows
  positive : proofRows.all (·.ok) = true
  signatureSchedule : SignatureSource providers scope proofRows signedRows
  scripts : providers.script.check finishedRows = true
  permitted : ∀ job noteJob, job < HistoryStaged.jobBound → noteJob < NoteTree.Wire.jobBound → ∃ out,
    WorkerCompletion.localModel p providers job noteJob scope finishedRows sprout = .ok out ∧ out.result.after = after

def LocalSource (p : Interpreters) (providers : Providers) (equihash replay : Bool)
    (parent : State) (x : Candidate) (after : State) : Prop :=
  Nonempty (LocalPlan p providers equihash replay parent x after)

/-- Availability at the individual backend stages reached by the source.
The selected backend fixes primitive turns, normalized receipts and
postflight; source feasibility rather than the backend adapter fixes the
candidate state. -/
structure LocalServices (p : Interpreters) (providers : Providers)
    (equihash replay : Bool) (live : WorkerReplay.World → Prop) : Prop where
  selected : (providers.actionMode != .native || providers.localSapling.isSome) = true
  issue : ∀ s, live s → At (backend providers) s (fun b t => live t ∧
    (configured providers equihash replay b).job < HistoryStaged.jobBound)
  prepare : ∀ (c : Controller) (x : Candidate) (after : State) (b : Backend Transport) s u,
    LocalSource p providers equihash replay c.active.state x after →
    backend providers s = .ok b u → live u →
      (demand p (configured providers equihash replay b) x.source).needs u live
  authorize : ∀ (c : Controller) (x : Candidate) (after : State) (b : Backend Transport) s,
    LocalSource p providers equihash replay c.active.state x after →
    Returned (backend providers) b → live s →
    ∃ (source : LocalPlan p providers equihash replay c.active.state x after)
      (prior : Exchanges Transport → WorkerReplay.World → Prop),
      (∀ base, b = withSproutGroth16 providers base →
        WorkerAuthorization.Turns providers base.job base.blake source.scope source.signedRows s prior) ∧
      StateTurns providers source.scope (fun calls t => calls.receipts = source.finishedRows ∧
        ∃ (before after : WorkerReplay.World → Prop), before t ∧
          WorkerCompletion.Turns before after p calls providers.receiptMode
            (configured providers equihash replay b).job source.scope ∧
          ∀ result u, after u → TransportAt (calls.inspect (.ok result)) () u live) prior
  diagnostic : ∀ c x (ok : Checked c x) s, live s → At (reportAttempt providers c ok) s (fun _ t => live t)

/-- Execute the selected one-edge worker from source feasibility and
scoped provider effects. No whole-checker result, installed state or budget
inequality is assumed as a provider fact. -/
theorem localDelivery {p providers equihash replay live} (services : LocalServices p providers equihash replay live) :
    EdgeDelivery live (LocalSource p providers equihash replay) (fun _ => True)
      (fun limit => attemptWith providers limit (configured providers equihash replay)) := by
  intro c x after s limit permitted alive room
  obtain ⟨b,u,host,alive,jobABI⟩ := services.issue s alive
  have turns := services.prepare c x after b s u permitted host alive
  obtain ⟨original⟩ := permitted
  obtain ⟨v,ready,alive⟩ := prepare_at original.prepared
    (fun plan exactPlan => Except.ok.inj (original.planned.symm.trans exactPlan) ▸ original.supported) turns
  have issued : Returned (backend providers) b := ⟨s,u,host⟩
  obtain ⟨source,prior,turns,state⟩ := services.authorize c x after b v ⟨original⟩ issued alive
  have sameScope := Except.ok.inj (original.prepared.symm.trans source.prepared)
  rw [sameScope] at ready
  obtain ⟨calls,w,supplied,noteABI,rows,_,_,readyFinish,completion,inspect⟩ :=
    configured_authorize_from_source issued source.header (proofRows_from_source source.proofSchedule)
      source.signatureSchedule.complete turns source.positive state
  obtain ⟨out,valid,after⟩ := source.permitted (configured providers equihash replay b).job calls.noteJob jobABI noteABI
  rw [← rows] at valid
  have script : providers.script.check calls.receipts = true := rows.symm ▸ source.scripts
  obtain ⟨z,finished,alive⟩ := completion.finishLocal source.sprout out w valid readyFinish
  obtain ⟨y,inspected,alive⟩ := inspect out.result z alive
  obtain ⟨ok,checked,same,_,_⟩ :=
    local_at ready source.sprouted source.preauthorized supplied script finished inspected
  obtain ⟨_,t,diagnostic,alive⟩ := services.diagnostic c x ok y alive
  have exactCheck : (selectedChecker providers (configured providers equihash replay b) c x).run u =
      .ok (.ok (.ok ok)) y := by
    simpa only [selectedChecker, services.selected, ↓reduceIte] using checked
  exact ⟨ok,t,attempt_at room host exactCheck diagnostic,alive,by simpa only [install, ← same] using after,trivial⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerAttempt
