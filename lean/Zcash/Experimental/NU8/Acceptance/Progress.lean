module

public import Zcash.Experimental.NU8.Acceptance.AuthorizationProgress
public import Zcash.Experimental.NU8.Acceptance.CheckedConstruction
public import Zcash.Experimental.NU8.Acceptance.Ancestry

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Primitives Zcash.Validation.Historical AuthorizationProgress

/-- Source derivations are indexed by the exact scopes of the original
transactions. The witnesses include VM event traces, action folds and note
recovery calls. They assert validity of each demanded operation, not success
of a transaction checker or of the aggregate authorization pass. -/
structure Obligations (m : Meaning) (q : Scope) (x : Prescription) (plan : MixedShielded.Plan)
    (build : Authorization.PQ.Build) (r : Answers) : Prop where
  schedule : ShieldedPreparation.Planned (x.view q) plan
  modern : ModernInputs (x.view q) build r.scripts
  resources : Resources (x.view q) r.scripts
  historical : OldSource Blake2b256.Model.hash m.transparent.script (x.view q) r.old
  shielded : MixedShielded.Verified m.shielded.meaning (MixedShielded.jobs plan) r.shielded
  addresses : MixedShielded.Addresses plan r.shielded
  actionAddresses : MixedShielded.actionOwners plan.prepared none MixedShielded.Evidence.action?
    0 (MixedShielded.jobs plan) r.shielded = true
  truth : Evidence m build plan r
  verdicts : ∀ (i : Nat) j e, (MixedShielded.jobs plan)[i]? = some j → r.shielded[i]? = some e →
    TruthfulReceipt m.shielded.meaning j e
  recoveryOwner : r.recovery.job = Economics.recoveryJob (x.view q)
  recovery : let job := Economics.recoveryJob (x.view q)
    Economics.CompleteRows m.recovery job.source.bytes job.rawSha256 job.branchId 0
      job.actions r.recovery.ironwoodRecovery r.recovery.recoveredOutputs

/-- The converse premise. This relation contains no `Ready`, successful
preparation, successful Script replay, successful block check or supplied
parent representation. Local time and operational availability are separate. -/
structure Admitted (m : Meaning) (q : Scope) (x : Prescription) (plan : MixedShielded.Plan)
    (build : Authorization.PQ.Build) (r : Answers) : Prop extends PreparedSource m q x where
  construction : ConstructibleState m q x
  obligations : Obligations m q x plan build r

private theorem realize_shielded {meaning js es}
    (source : MixedShielded.Verified meaning js es)
    (truth : ∀ (i : Nat) j e, js[i]? = some j → es[i]? = some e → TruthfulReceipt meaning j e) :
    ShieldedReplies meaning js es := by
  induction source with
  | nil => exact .nil
  | cons associated valid _ ih =>
    refine .cons associated (truth 0 _ _ rfl rfl) valid (ih ?_)
    intro i j e hj he
    exact truth (i+1) j e (by simpa using hj) (by simpa using he)

theorem Admitted.authorized {m q x plan build r c} (s : Admitted m q x plan build r)
    (d : Demanded q x c) (e : ShieldedState.Prepared) :
    MixedShielded.prepare c.prepared = .ok plan ∧
    ∃ a, authorize build c ⟨x.header,e,plan⟩ r = .ok a ∧ a.ledger.candidate = c := by
  have t := s.obligations
  have owner : r.recovery.job = c.job := t.recoveryOwner.trans d.job.symm
  have job : c.job = Economics.recoveryJob c.prepared := by rw [d.job,d.prepared]
  have coinbase : RecoveryCoinbase c.prepared := d.prepared.symm ▸ s.coinbase
  have rows : Economics.CompleteRows m.recovery c.job.source.bytes c.job.rawSha256 c.job.branchId 0
      c.job.actions r.recovery.ironwoodRecovery r.recovery.recoveredOutputs := by
    rw [d.job]; exact t.recovery
  have paid : Economics.Payouts c.schedule.required c.prepared.proposal.rows := by
    rw [d.schedule,d.prepared]; exact s.paid
  obtain ⟨ledger,finish,candidate,_⟩ := finish_resolution owner job coinbase rows paid
  have scripts := transparent_complete t.modern t.resources t.historical
  have shielded := shielded_finish_complete (realize_shielded t.shielded t.verdicts) t.addresses t.actionAddresses
  refine ⟨by rw [d.prepared]; exact ShieldedPreparation.planned_complete t.schedule,
    ⟨⟨(x.view q).flight.context,x.block.fingerprint,x.block.headerId,charges (x.view q) r.scripts⟩,ledger,
      r.shielded.filterMap MixedShielded.Evidence.local?,r.shielded.filterMap MixedShielded.Evidence.action?⟩,
    ?_,candidate⟩
  simp only [authorize,authorizeWith,d.prepared,scripts,shielded,finish,Except.mapError,bind,Except.bind,pure,Except.pure]
  rfl

/-- Both maintained routes produce exactly the prescribed state, including
the same typed inventory, pool caches, lockboxes, reserve, work and prefix.
No soundness assumption about success on arbitrary requests implies liveness. -/
theorem scoped_complete {m q x plan r} {b : Backend Id}
    (s : Admitted m q x plan b.build r) (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (eligible : Header.Eligible q x.block) (available : Realizes m q x plan r b) :
    ScopedProgress m q x b r := by
  obtain ⟨c,pureOk,stageOk,demand⟩ := s.toPreparedSource.complete
  obtain ⟨inputs,effect,trees,ran,history⟩ := s.construction.complete available prior initialS initialM demand
  obtain ⟨planned,a,auth,money⟩ := s.authorized demand
    ⟨x.block,(x.view q).request,x.proposal,x.proposal.rows.map ShieldedState.events,x.fresh,inputs⟩
  exact issue_progress s.toPreparedSource eligible available demand pureOk stageOk effect rfl rfl
    planned auth money trees ran history

/-- Ideal availability is constructive. No existentially chosen provider or
validator success is required as a premise of this form. -/
theorem admitted_progress {m q x plan build r}
    (s : Admitted m q x plan build r) (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (eligible : Header.Eligible q x.block) :
    ∃ b : Backend Id, b.build = build ∧ Realizes m q x plan r b ∧ Faithful m q b ∧ ScopedProgress m q x b r := by
  obtain ⟨b,rfl,available,truth⟩ := realizing_provider m q x plan r build s.toRawTransition s.obligations.truth
  exact ⟨b,rfl,available,truth,scoped_complete s prior initialS initialM eligible available⟩

/-- The actual ticket gives the full existing soundness theorem, not just
an extensional state projection. Only evidence for its own schedule is used. -/
theorem Admitted.successor {m q x plan build r}
    (s : Admitted m q x plan build r) (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (eligible : Header.Eligible q x.block) :
    (∃ b : Backend Id, b.build = build ∧ ScopedProgress m q x b r) ∧ Source m q (x.after q.before) := by
  obtain ⟨b,rfl,_,truth,progress⟩ := admitted_progress s prior initialS initialM eligible
  refine ⟨⟨b,rfl,progress⟩,?_⟩
  obtain ⟨ticket,_,staged,post⟩ := progress
  rw [← post]
  exact validateM_sound prior truth staged

/-- Newest first, as in the actual retained stack. The only parent in a
step is the previous result. The source relation cannot supply a new cut or
a new fidelity witness, nor can it change primitive meanings mid-history. -/
inductive OriginalSuffix (m : Meaning) (build : Authorization.PQ.Build) (start : State) :
    List Zcash.Chain.Historical.Branch.Input → State → Prop where
  | nil : OriginalSuffix m build start [] start
  | next {inputs parent generation raw x plan r} :
      OriginalSuffix m build start inputs parent →
      Admitted m (scope parent generation raw) x plan build r →
      Header.Eligible (scope parent generation raw) x.block →
      OriginalSuffix m build start (raw :: inputs) (x.after parent)

/-- A finite history of actual successes, not just the existence of
unrelated tickets. The input equality includes both bytes and check time. -/
inductive ValidatedSuffix (m : Meaning) (build : Authorization.PQ.Build) (start : State) :
    List Zcash.Chain.Historical.Branch.Input → State → Prop where
  | nil : ValidatedSuffix m build start [] start
  | next {inputs parent generation raw x r} {b : Backend Id} :
      ValidatedSuffix m build start inputs parent → b.build = build →
      ScopedProgress m (scope parent generation raw) x b r →
      ValidatedSuffix m build start (raw :: inputs) (x.after parent)

theorem activation_history {m pr path build inputs tip} (o : Origin m pr path)
    (source : OriginalSuffix m build (embed path.state) inputs tip) :
    ValidatedSuffix m build (embed path.state) inputs tip ∧ Fidelity m tip ∧
    tip.profile = path.state.profile ∧
    ∃ xs, Chain m (embed path.state) xs tip ∧
      xs.map (fun e => Zcash.Chain.Historical.Branch.Input.mk
        e.request.input.cursor.bytes e.request.receivedAt) = inputs := by
  induction source with
  | nil => exact ⟨.nil,o.fidelity,rfl,[],.origin,rfl⟩
  | @next inputs parent generation raw x plan r _ step eligible ih =>
    obtain ⟨done,prior,profile,xs,chain,order⟩ := ih
    have initial : SaplingTreeValidation.InitialRootAgreement m.pedersen parent.profile := profile.symm ▸ o.initialS
    obtain ⟨⟨b,buildEq,progress⟩,_,_,_,_,_,_,_,transition⟩ :=
      step.successor prior initial o.initialM eligible
    have extended := Chain.next chain transition
    exact ⟨.next done buildEq progress,extended.fidelity o.fidelity,profile,_,extended,
      by simp only [List.map_cons,order]; rfl⟩

end Zcash.Experimental.NU8.Acceptance
