module
import all Zcash.Experimental.NU8.Acceptance.Ready
import all Zcash.Experimental.NU8.Acceptance.ReadyProofs

public import Zcash.Experimental.NU8.Acceptance.Proofs
public import Zcash.Experimental.NU8.Acceptance.ReadyIO

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Batch

open Parallel.SpendBatch Authorization.Shielded Zcash.Primitives
open Zcash.Transaction.V7.Shielded.Laws (bind_ok map_ok pure_ok)

/-- The nonaggregate premises concern actual observed calls only. The final
field relates the independent concrete individual RedPallas predicate to
this consumer's selected Ironwood SpendAuth meaning. -/
structure Boundary (m : Meaning) (build : Authorization.PQ.Build) (p : Parallel.Plan)
    (r : Answers p) : Prop where
  scripts : Transparent.Truthful m.transparent build r.scripts r.old
  recovery : Economics.truthful m.recovery r.recovery
  calls : MixedShielded.NativeMeaning m.shielded.meaning p.shielded (r.shielded.map Reply.observed)
  folds : MixedShielded.NativeFoldMeaning m.group p.shielded (r.shielded.map Reply.observed)
  encoding : ∀ (i : Nat) (j : MixedShielded.Job) (answer : Reply p),
    p.shielded[i]? = some j → r.shielded[i]? = some answer → j.EphemeralMeaning
  spend : ∀ member : Member,
    Zcash.Primitives.RedPallas.Valid .spendAuth member.key.toWireBytes member.message.val member.signature →
      m.shielded.actionSignature .ironwood member.key member.message member.signature

structure Faithful (m : Meaning) (q : Scope) (b : BatchBackend Id) : Prop where
  hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job b.ordinary.send)
  header : ∀ request owner, b.ordinary.header request = Header.Reply.result owner true → m.equihash owner
  observations : ∀ p r, b.collect p = .ok r → Boundary m b.ordinary.build p r
  sapling : Zcash.Validation.Historical.SaplingTreeStaged.Truthful m.pedersen b.ordinary.sapling
  action : Zcash.Validation.Historical.NoteTreeStaged.Truthful m.sinsemilla b.ordinary.action

theorem scan_at {p : Parallel.Plan} {i : Nat} {js : List MixedShielded.Job} {rs : List (Reply p)}
    (ok : scan i js rs = .ok ()) {n : Nat} {j : MixedShielded.Job} {answer : Reply p}
    (jobAt : js[n]? = some j) (replyAt : rs[n]? = some answer) :
    check (i+n) j answer = .ok () := by
  induction js generalizing i rs n with
  | nil => simp at jobAt
  | cons j₀ js ih =>
    cases rs with
    | nil => simp at replyAt
    | cons r rs =>
      simp only [scan,bind_ok] at ok
      obtain ⟨_,head,tail⟩ := ok
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at jobAt replyAt
        subst j
        subst answer
        simpa using head
      | succ n =>
        have atTail := ih tail (n := n) (by simpa using jobAt) (by simpa using replyAt)
        have eq : i + (n+1) = i+1+n := by omega
        simpa only [Nat.succ_eq_add_one,eq] using atTail

private theorem aggregate_at {p : Parallel.Plan} {r : Answers p} {i : Nat} {j : MixedShielded.Job}
    {g : Group p} {e : Residual} {cert : Positive g}
    (ok : finish p r.shielded = .ok ()) (jobAt : p.shielded[i]? = some j)
    (replyAt : r.shielded[i]? = some (.aggregate g e cert)) : j = .modern g.modern := by
  have checked := scan_at (finish_scan ok) jobAt replyAt
  simp only [Nat.zero_add,check] at checked
  split at checked
  · rename_i associated
    simp only [Bool.and_eq_true] at associated
    have pos := beq_iff_eq.mp associated.1.1
    rw [← pos,group_at g] at jobAt
    exact (Option.some.inj jobAt).symm
  · contradiction

theorem localAggregate_at {p : Parallel.Plan} {r : Answers p} {i : Nat} {j : MixedShielded.Job}
    {g : Group p} {a : LocalActionCheck.Residual} {cert : Positive g}
    (ok : finish p r.shielded = .ok ()) (jobAt : p.shielded[i]? = some j)
    (replyAt : r.shielded[i]? = some (.localAggregate g a cert)) : j = .modern g.modern := by
  have checked := scan_at (finish_scan ok) jobAt replyAt
  simp only [Nat.zero_add,check] at checked
  split at checked
  · rename_i associated
    simp only [Bool.and_eq_true] at associated
    have pos := beq_iff_eq.mp associated.1.1.1
    rw [← pos,group_at g] at jobAt
    exact (Option.some.inj jobAt).symm
  · contradiction

theorem localAggregate_spendCalls {p : Parallel.Plan} {r : Answers p} {i : Nat} {j : MixedShielded.Job}
    {g : Group p} {a : LocalActionCheck.Residual} {cert : Positive g}
    (ok : finish p r.shielded = .ok ()) (jobAt : p.shielded[i]? = some j)
    (replyAt : r.shielded[i]? = some (.localAggregate g a cert)) :
    a.spendCalls = g.members.map Member.call := by
  have checked := scan_at (finish_scan ok) jobAt replyAt
  simp only [check] at checked
  split at checked
  · rename_i associated
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp associated).2
  · contradiction

theorem localAggregate_spends {p : Parallel.Plan} {r : Answers p} {i : Nat} {j : MixedShielded.Job}
    {g : Group p} {a : LocalActionCheck.Residual} {cert : Positive g}
    (ok : finish p r.shielded = .ok ()) (jobAt : p.shielded[i]? = some j)
    (replyAt : r.shielded[i]? = some (.localAggregate g a cert))
    (safe : ¬ TranscriptBad r.observations) :
    ∀ c ∈ a.spendCalls, LocalActionCheck.ValidSpend c := by
  have safeCert : ¬ TranscriptBad cert.observations := by
    rintro ⟨o,seen,bad⟩
    exact safe ⟨o,List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? replyAt,seen⟩,bad⟩
  have accepted := cert.all_individual safeCert
  intro c mem
  rw [localAggregate_spendCalls ok jobAt replyAt] at mem
  obtain ⟨member,seen,rfl⟩ := List.mem_map.mp mem
  exact List.all_eq_true.mp accepted _ seen

noncomputable def Answers.counterfactual (r : Answers p) : Acceptance.Answers :=
  ⟨r.scripts,r.old,r.shielded.map Reply.counterfactual,r.recovery⟩

/-- Only use this adapter for actual full individual observations, never to
fill a gap in a conditional reply. The mark is diagnostic only. -/
def Answers.individuals (r : Acceptance.Answers) (mark : MixedShielded.Evidence → Bool) : Answers p :=
  ⟨r.scripts,r.old,r.shielded.map (fun e => .individual e (mark e)),r.recovery⟩

/-- Given the same reached individual decisions and the same original jobs,
audit uses exactly the serial authorization verdict, inclusive of negative
decisions and foreign or missing rows. This does not equate collection
availability, draw aborts, or quota refusals. -/
theorem authorize_audit_serial (build : Authorization.PQ.Build) (c : Economics.Candidate) (w : Work)
    (session realization limits) (r : Acceptance.Answers) (mark : MixedShielded.Evidence → Bool)
    (sessions : MixedShielded.ActionSessions session r.shielded) :
    authorizeBatch build (Parallel.Plan.ofPrepared session realization limits c w.plan) (Answers.individuals r mark) =
      authorize build c w r := by
  simp only [authorizeBatch,authorize,Answers.individuals,finish,MixedShielded.finish]
  simp only [scan_individual,MixedShielded.owners_map,MixedShielded.actionOwners_map,List.filterMap_map,
    Function.comp_def,Reply.action?,Reply.local?]
  change authorizeWith build c r.scripts r.old (do
    let _ ← MixedShielded.scan (MixedShielded.jobs w.plan) r.shielded
    if MixedShielded.owners w.plan.prepared MixedShielded.Evidence.local? 0 (MixedShielded.jobs w.plan) r.shielded &&
        MixedShielded.actionOwners w.plan.prepared (some session) MixedShielded.Evidence.action?
          0 (MixedShielded.jobs w.plan) r.shielded then
      .ok ()
    else .error .association) r.recovery _ _ = _
  rw [MixedShielded.actionOwners_session_eq sessions]

/-- Compare just the reached rows of a completed strict audit with the
ordinary provider's individual observations. The strict collector checks
each row before returning it; the ordinary native collector can return even
a negative receipt for its later finisher. The suffix after such a receipt
does not participate in this comparison. -/
inductive AuditRows (p : Parallel.Plan) :
    Nat → List MixedShielded.Job → List MixedShielded.Evidence →
      Except MixedShielded.Failure (List (Reply p)) → Prop
  | nil : AuditRows p i [] [] (.ok [])
  | next (checked : check i j (.individual e mark : Reply p) = .ok ())
      (tail : AuditRows p (i+1) js es result) :
      AuditRows p i (j :: js) (e :: es) (result.map (.individual e mark :: ·))
  | negative (checked : check i j (.individual e mark : Reply p) = .error (.invalid j.occurrence)) :
      AuditRows p i (j :: js) (e :: es) (.error (.invalid j.occurrence))
  | residualNegative {g : Group p} {e : Residual} {spends : List Receipt}
      (slot : g.position = i) (eligible : eligible g = true)
      (associated : Residual.associated g e = true) (negative : e.accepted = false)
      (ordinary : MixedShielded.association (.modern g.modern)
        (.mk e.derived (e.proof :: (spends ++ [e.binding]))) = true) :
      AuditRows p i (.modern g.modern :: js) (.mk e.derived (e.proof :: (spends ++ [e.binding])) :: es)
        (.error (.invalid g.occurrence))

private theorem ordinary_cons {p} (i j e mark js es) :
    (check i j (.individual e mark : Reply p)).bind (fun _ => MixedShielded.scan js es) =
      MixedShielded.scan (j :: js) (e :: es) := by
  simp only [MixedShielded.scan,check]
  split <;> try rfl
  split <;> rfl

/-- On original jobs, the ordinary ordered scan cannot continue past the
first strict negative. This also covers a negative proof or Binding receipt
that prevents the strict collector from even asking for SpendAuth decisions. -/
theorem AuditRows.scan_eq {p i js es result} (matched : AuditRows p i js es result) :
    result.bind (scan i js) = MixedShielded.scan js es := by
  induction matched with
  | nil => rfl
  | @next i j e mark js es result checked tail ih =>
    rw [← ordinary_cons (p := p) i j e mark, checked]
    cases result <;> simpa [Except.map,Except.bind,scan,checked,bind] using ih
  | @negative i j e mark js es checked =>
    rw [← ordinary_cons (p := p) i j e mark, checked]
    rfl
  | @residualNegative i js es g e spends _ _ _ negative ordinary =>
    have invalid : (e.proof :: (spends ++ [e.binding])).all Receipt.accepted = false := by
      cases h : e.proof.accepted <;> cases b : e.binding.accepted <;>
        simp_all [Residual.accepted]
    simp only [Except.bind, MixedShielded.scan, ordinary, MixedShielded.Evidence.receipts, invalid,
      ↓reduceIte, Bool.false_eq_true, Group.occurrence, Parallel.Task.occurrence, g.modernAt,
      MixedShielded.Job.occurrence]

private theorem AuditRows.owners_eq {p : Parallel.Plan} {i js es result rows}
    (matched : AuditRows p i js es result) (ok : result = .ok rows) :
    MixedShielded.owners p.mixed.prepared Reply.local? i js rows =
      MixedShielded.owners p.mixed.prepared MixedShielded.Evidence.local? i js es := by
  induction matched generalizing rows with
  | nil => cases ok; rfl
  | @next i j e mark js es result checked tail ih =>
    cases result with
    | error => contradiction
    | ok rest =>
      cases ok
      simp only [MixedShielded.owners,Reply.local?]
      rw [ih rfl]
  | negative => contradiction
  | residualNegative => contradiction

private theorem AuditRows.locals_eq {p : Parallel.Plan} {i js es result rows}
    (matched : AuditRows p i js es result) (ok : result = .ok rows) :
    rows.filterMap Reply.local? = es.filterMap MixedShielded.Evidence.local? := by
  induction matched generalizing rows with
  | nil => cases ok; rfl
  | @next i j e mark js es result checked tail ih =>
    cases result with
    | error => contradiction
    | ok rest =>
      cases ok
      simp only [List.filterMap_cons,Reply.local?]
      rw [ih rfl]
  | negative => contradiction
  | residualNegative => contradiction

private theorem AuditRows.actions_eq {p : Parallel.Plan} {i js es result rows}
    (matched : AuditRows p i js es result) (ok : result = .ok rows) :
    rows.map Reply.action? = es.map MixedShielded.Evidence.action? := by
  induction matched generalizing rows with
  | nil => cases ok; rfl
  | @next i j e mark js es result checked tail ih =>
    cases result with
    | error => contradiction
    | ok rest =>
      cases ok
      simp only [List.map_cons,Reply.action?]
      rw [ih rfl]
  | negative => contradiction
  | residualNegative => contradiction

private theorem AuditRows.actionOwners_eq {p : Parallel.Plan} {i js es result rows}
    (matched : AuditRows p i js es result) (ok : result = .ok rows) :
    MixedShielded.actionOwners p.mixed.prepared (some p.owner.session) Reply.action? i js rows =
      MixedShielded.actionOwners p.mixed.prepared (some p.owner.session)
        MixedShielded.Evidence.action? i js es := by
  have observed := matched.actions_eq ok
  simpa only [MixedShielded.actionOwners_map,Function.id_comp] using
    congrArg (MixedShielded.actionOwners p.mixed.prepared (some p.owner.session) id i js) observed

/-- Only primitive observations and reached gates are matched. In particular
`negative` pairs an early strict error with a *successful ordinary
collection* containing a negative and therefore not yet authorized row.
Matching recovery is needed only if every shielded row passed. -/
inductive AuditCollection (build : Authorization.PQ.Build) (p : Parallel.Plan) :
    Except Failure (Answers p) → Except Failure Acceptance.Answers → Prop
  | commonRefusal (failure : Failure) : AuditCollection build p (.error failure) (.error failure)
  | complete (matched : AuditRows p 0 p.shielded es (.ok rows))
      (sessions : MixedShielded.ActionSessions p.owner.session es) :
      AuditCollection build p (.ok ⟨scripts,old,rows,recovery⟩) (.ok ⟨scripts,old,es,recovery⟩)
  | negative (transparent : Transparent.check p.owner.candidate.prepared build r.scripts r.old = .ok checked)
      (matched : AuditRows p 0 p.shielded r.shielded (.error (.invalid tx))) :
      AuditCollection build p (.error (mixedError (.invalid tx))) (.ok r)

/-- A negative primitive is a consensus refusal only after the actual row
association has checked. The other receipts need not all be positive. -/
theorem AuditRows.negative_of_receipt {p : Parallel.Plan} {i j js e es}
    (associated : MixedShielded.association j e = true)
    (mark : Bool) {receipt : Receipt} (seen : receipt ∈ e.receipts)
    (negative : receipt.accepted = false) :
    AuditRows p i (j :: js) (e :: es) (.error (.invalid j.occurrence)) := by
  apply AuditRows.negative (mark := mark)
  have notAll : e.receipts.all Receipt.accepted ≠ true := by
    intro all
    rw [List.all_eq_true.mp all receipt seen] at negative
    contradiction
  simp [check,associated,notAll]

/-- Internal decisions are compared without equating assurance journals,
which have different operational interpretations. -/
theorem AuditCollection.authorize_eq {build c w session realization limits strict ordinary}
    (matched : AuditCollection build (Parallel.Plan.ofPrepared session realization limits c w.plan)
      strict ordinary) :
    strict.bind (authorizeBatch build _) = ordinary.bind (authorize build c w) := by
  cases matched with
  | commonRefusal => rfl
  | complete rows sessions =>
    have shielded := rows.scan_eq
    have owner := rows.owners_eq rfl
    have actionOwner := rows.actionOwners_eq rfl
    simp only [Except.bind,authorizeBatch,authorize,finish,MixedShielded.finish]
    have locals := rows.locals_eq rfl
    have actions := congrArg (List.filterMap id) (rows.actions_eq rfl)
    simp only [List.filterMap_map,Function.id_comp] at actions
    simp only [Except.bind] at shielded
    rw [owner,actionOwner,MixedShielded.actionOwners_session_eq sessions,shielded,locals,actions]
    rfl
  | @negative checked tx r passed rows =>
    have shielded := rows.scan_eq
    have rejected : MixedShielded.finish w.plan r.shielded = .error (.invalid tx) := by
      have scan : MixedShielded.scan (MixedShielded.jobs w.plan) r.shielded = .error (.invalid tx) := shielded.symm
      simp [MixedShielded.finish,scan,bind,Except.bind]
    simp only [Except.bind,authorize,authorizeWith,rejected]
    change Transparent.check c.prepared build r.scripts r.old = .ok checked at passed
    rw [passed]
    rfl

private theorem keep_authorization (decision : Except Failure Authorized) (assurance : Assurance) :
    ((decision.map (·,assurance)).map Prod.fst) = decision := by
  cases decision <;> rfl

/-- Under matched reached primitives, the default and strict validator
agree on completed decisions and the full installed state. Availability,
transport, interrupted runs and audit debits are not asserted equivalent. -/
theorem validate_audit_serial (b : BatchBackend Id) (q : Scope)
    (matched : ∀ c (w : Work), Economics.staged b.ordinary.send q = .ok c →
      beginWithHeader q c (Header.checkM b.ordinary.header q c.prepared.block) = .ok w →
      AuditCollection b.ordinary.build (Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan)
        (b.collect (Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan))
        (b.ordinary.collect c w.plan)) :
    (validateBatchM b q).map Ready.after = (validateM b.ordinary q).map Ready.after := by
  apply validateM_authorization_agrees
  intro c w prepared planned
  have h := (matched c w prepared planned).authorize_eq
  simp only [readBatch,readOrdinary,bind,pure]
  split <;> split <;> simp_all [Except.bind,keep_authorization]
  all_goals first | exact h | rfl

private theorem reply_at {p : Parallel.Plan} {r : Answers p} {i : Nat} {e : MixedShielded.Evidence}
    (atE : r.counterfactual.shielded[i]? = some e) :
    ∃ answer : Reply p, r.shielded[i]? = some answer ∧ answer.counterfactual = e := by
  simp only [Answers.counterfactual,List.getElem?_map] at atE
  exact Option.map_eq_some_iff.mp atE

private theorem observed_at {p : Parallel.Plan} {r : Answers p} {i : Nat} {answer : Reply p}
    (atR : r.shielded[i]? = some answer) :
    (r.shielded.map Reply.observed)[i]? = some answer.observed := by
  simp [List.getElem?_map,atR]

private theorem counterfactual_derived (a : Reply p) : a.counterfactual.derived = a.observed.derived := by
  cases a <;> rfl

theorem Boundary.interpreted {m build p r} (b : Boundary m build p r)
    (ok : finish p r.shielded = .ok ()) : Acceptance.Evidence m build p.mixed r.counterfactual := by
  refine ⟨b.scripts,?_,?_,?_,b.recovery⟩
  · intro i j e jobAt atE call member yes
    obtain ⟨answer,atR,rfl⟩ := reply_at atE
    have reached := b.calls i j answer.observed jobAt (observed_at atR)
    cases answer with
    | individual => exact reached call member yes
    | aggregate g e cert =>
      have same := aggregate_at ok jobAt atR
      simp only [Reply.counterfactual,MixedShielded.Evidence.receipts,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at member
      rcases member with (rfl | calls) | rfl
      · exact reached e.proof (by simp [Reply.observed,MixedShielded.Evidence.receipts]) yes
      · obtain ⟨mbr,_,rfl⟩ := List.mem_map.mp calls
        have pool : j.pool = .ironwood := by simp [same,MixedShielded.Job.pool,g.bundleAt,g.ironwood]
        simpa [MixedShielded.Primitives.meaning,pool,Member.receipt,Member.call] using
          b.spend mbr ((mbr.individual_iff).mp yes)
      · exact reached e.binding (by simp [Reply.observed,MixedShielded.Evidence.receipts]) yes
    | localAggregate g a cert =>
      have same := localAggregate_at ok jobAt atR
      simp only [Reply.counterfactual,MixedShielded.Evidence.receipts,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at member
      rcases member with (rfl | calls) | rfl
      · exact reached _ (by simp [Reply.observed,MixedShielded.Evidence.receipts]) yes
      · obtain ⟨mbr,_,rfl⟩ := List.mem_map.mp calls
        have pool : j.pool = .ironwood := by simp [same,MixedShielded.Job.pool,g.bundleAt,g.ironwood]
        simpa [MixedShielded.Primitives.meaning,pool,Member.receipt,Member.call] using
          b.spend mbr ((mbr.individual_iff).mp yes)
      · exact reached _ (by simp [Reply.observed,MixedShielded.Evidence.receipts]) yes
  · intro i j e jobAt atE
    obtain ⟨answer,atR,rfl⟩ := reply_at atE
    simpa only [MixedShielded.Job.BindingFold,counterfactual_derived] using
      b.folds i j answer.observed jobAt (observed_at atR)
  · intro i j e jobAt atE _ _
    obtain ⟨answer,atR,_⟩ := reply_at atE
    exact b.encoding i j answer jobAt atR

private theorem authorize_checked {build p r a} (done : authorizeBatch build p r = .ok a) :
    finish p r.shielded = .ok () := by
  simp only [authorizeBatch,authorizeWith,bind_ok,map_ok,pure_ok] at done
  obtain ⟨_,_,⟨⟩,done,_⟩ := done
  exact done

private theorem authorize_counterfactual {build c w session realization limits a}
    {r : Answers (Parallel.Plan.ofPrepared session realization limits c w.plan)}
    (done : authorizeBatch build _ r = .ok a) (safe : ¬ TranscriptBad r.observations) :
    authorize build c w r.counterfactual = .ok a := by
  have admissible := authorize_checked done
  have shielded : MixedShielded.finish w.plan (r.shielded.map Reply.counterfactual) = .ok () :=
    finish_counterfactual admissible safe
  simp only [authorize,Answers.counterfactual,shielded,List.filterMap_map,Function.comp_def,
    Reply.counterfactual_local,Reply.counterfactual_action]
  unfold authorizeBatch at done
  rw [admissible] at done
  exact done

/-- The public indexed conclusion is about the actually returned state. The
exception is precisely a positive with a false concrete individual decision
at a used site, not an assumption of aggregate validity or of plan coverage. -/
theorem validate_sound {m q} {b : BatchBackend Id} {out : Ready q}
    (truth : Faithful m q b) (prior : Fidelity m q.before)
    (ok : validateBatchM b q = .ok out) (safe : ¬ TranscriptBad out.batch) :
    Source m q out.after := by
  obtain ⟨c,w,a,trees,mmr,r,domain,prepared,checked,collected,authorized,built,
    history,same,result,charges,assurance⟩ := validateBatchM_steps truth.hashes truth.sapling truth.action ok
  have safe' : ¬ TranscriptBad r.observations := by
    simpa [Ready.batch,Assurance.batch,assurance,r.entries_exact] using safe
  have serial := authorize_counterfactual authorized safe'
  have executed : Execution m.sha m.pedersen m.sinsemilla b.ordinary.build q
      (b.ordinary.header (Header.request q c.prepared.block)) r.counterfactual out c w a trees mmr :=
    ⟨domain,prepared,checked,serial,built,history,same,result,charges⟩
  exact ⟨_,_,_,_,_,_,_,executed.sound prior (truth.header _)
    ((truth.observations _ _ collected).interpreted (authorize_checked authorized))⟩

/-- Truth conditions for reached IO exchanges. Tree and native correctness
and the bad-event exclusion are separate; none asserts a publication verdict. -/
structure FaithfulIO (m : Meaning) (q : Scope) (b : BatchBackend IO) : Prop where
  hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job b.ordinary.send)
  header : ∀ request owner, Returned (b.ordinary.header request) (.result owner true) → m.equihash owner
  observations : ∀ p r, Returned (b.collect p) (.ok r) → Boundary m b.ordinary.build p r
  trees : ∀ (c : Economics.Candidate) (w : Work) trees,
    Returned (ShieldedState.Trees.run b.ordinary.sapling b.ordinary.action
      (saplingContext q b.ordinary.treeJob c) (actionContext q b.ordinary.treeJob c) w.effects.inputs) (.ok trees) →
    ShieldedState.Trees.construct m.pedersen m.sinsemilla w.effects.inputs = .ok trees

/-- Apply the source result to an actual IO return, with the exact typed
batch answers recovered from that invocation's reached collect transition. -/
theorem validateIO_sound {m q} {b : BatchBackend IO} {out : Ready q}
    (truth : FaithfulIO m q b) (prior : Fidelity m q.before)
    (ok : Returned (validateBatchM b q) (.ok out)) (safe : ¬ TranscriptBad out.batch) :
    Source m q out.after := by
  obtain ⟨c,w,reply,a,trees,mmr,r,stages,collected,authorized,assurance⟩ := validateBatchIO_steps ok
  have safe' : ¬ TranscriptBad r.observations := by
    simpa [Ready.batch,Assurance.batch,assurance,r.entries_exact] using safe
  have executed : Execution m.sha m.pedersen m.sinsemilla b.ordinary.build q
      reply r.counterfactual out c w a trees mmr :=
    ⟨stages.domain,Economics.staged_sound truth.hashes stages.prepared,stages.plan,
      authorize_counterfactual authorized safe',truth.trees c w trees stages.built,
      stages.history,stages.same,stages.result,stages.charges⟩
  refine ⟨_,_,_,_,_,_,_,executed.sound prior ?_
    ((truth.observations _ _ collected).interpreted (authorize_checked authorized))⟩
  intro owner h
  exact truth.header _ owner (h ▸ stages.observedHeader)

/-- No coverage or identity promise is requested from a public caller. The
candidate and job roster come from the same successful preparation. -/
theorem validate_origin {m q} {b : BatchBackend Id} {out : Ready q}
    (truth : Faithful m q b) (ok : validateBatchM b q = .ok out) :
    ∀ o ∈ out.batch, ∃ (p : Parallel.Plan) (g : Group p) (cert : Positive g),
      p.Coverage m.sha q ∧ o ∈ cert.observations ∧ o.opportunity.plan = p ∧
      o.opportunity.group.position = g.position := by
  obtain ⟨c,w,_,_,_,r,_,prepared,checked,_,_,_,_,_,_,_,assurance⟩ :=
    validateBatchM_steps truth.hashes truth.sapling truth.action ok
  have source := (Parallel.Plan.coverage_of_begin prepared checked b.session b.realization b.limits).1
  intro o found
  simp only [Ready.batch,assurance,Assurance.batch,r.entries_exact] at found
  obtain ⟨row, _, used⟩ := List.mem_flatMap.mp found
  cases row with
  | individual => simp [Reply.observations] at used
  | aggregate g e cert => exact ⟨_,g,cert,source,used,cert.bound o used⟩
  | localAggregate g a cert => exact ⟨_,g,cert,source,used,cert.bound o used⟩

end Zcash.Experimental.NU8.Acceptance.Batch
