module

import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.TypedCoinReport
import all Zcash.Runtime.WireV7.DigestObservation
public import Zcash.Runtime.NU8Acceptance
public import Zcash.Runtime.TypedCoinReport
public import Zcash.Runtime.WireV7.DigestObservation
public import Zcash.Runtime.NU8AttemptCapacity
public import Zcash.Runtime.NU8SelectedEvidence
public import Zcash.Experimental.NU8.Acceptance.PreparationProgress
public import Zcash.Experimental.NU8.Acceptance.RedPallas.Trace
import all Zcash.Experimental.NU8.Authorization.Shielded.Pallas.Plan
import all Zcash.Experimental.NU8.Acceptance.RedPallas.Check

@[expose] public section

namespace Zcash.Runtime.NU8GateSupply

open Zcash.Experimental.NU8 Acceptance NU8AttemptCapacity
open Zcash.Experimental.NU8.Authorization.Shielded (Call Receipt)
open Zcash.Runtime.WireV7

section CoinReport

open Zcash.Transaction.Digest.V7 Zcash.Primitives.Blake2b256

/-- The report accepts only primitive observations whose role is the actual
request index, and one result digest per selected signing site. -/
structure DigestReportable (out : Computed) : Prop where
  cardinality : (out.work.elim [] Prod.snd).length = out.result.signatures.length
  roles : ∀ o ∈ out.result.trace, o.request.stage = .primitive ∧ o.request.index = Staged.roleIndex o.role

private def Roles (rows : List Observation) : Prop :=
  ∀ o ∈ rows, o.request.stage = .primitive ∧ o.request.index = Staged.roleIndex o.role

private theorem roles_append {a b} : Roles (a ++ b) ↔ Roles a ∧ Roles b := by
  simp [Roles, List.mem_append, forall_and, or_imp]
  aesop

private theorem role_request (scope : Zcash.Transaction.Digest.V7.Scope) (role : Role)
    (person : Personalization) (input : ByteArray) (digest : Digest) (index : Option Nat := none) :
    Roles [⟨role, Staged.request scope role person input index, digest⟩] := by
  simp [Roles, Staged.request]

private theorem message_roles (hash : Interpretation) (scope : Zcash.Transaction.Digest.V7.Scope)
    (msg : Message) : Roles (Staged.pureMessage hash scope msg).2 := by
  induction msg with
  | bytes b => simp [Staged.pureMessage, Roles]
  | cat a b ah bh =>
    cases ha : Staged.pureMessage hash scope a
    cases hb : Staged.pureMessage hash scope b
    simpa [Staged.pureMessage, ha, hb, roles_append] using And.intro ah bh
  | hash role person body ih =>
    cases hb : Staged.pureMessage hash scope body with
    | mk bytes trace =>
      simpa only [Staged.pureMessage, hb, roles_append] using
        And.intro ih (role_request scope role person bytes (hash person bytes))

private theorem root_roles (hash : Interpretation) (scope : Zcash.Transaction.Digest.V7.Scope)
    (root : Root) : Roles (Staged.pureRoot hash scope root).2 := by
  have child := message_roles hash scope root.body
  cases h : Staged.pureMessage hash scope root.body with
  | mk bytes rows =>
    simpa only [Staged.pureRoot, h, roles_append] using
      And.intro child (role_request scope root.role root.person bytes (hash root.person bytes))

private theorem plan_roles (hash : Interpretation) (scope : Zcash.Transaction.Digest.V7.Scope)
    (plan : Zcash.Transaction.Digest.V7.Plan) : Roles (purePlan hash scope plan).trace := by
  have tx := root_roles hash scope plan.txid
  have auth := root_roles hash scope plan.auth
  cases htx : Staged.pureRoot hash scope plan.txid
  cases hau : Staged.pureRoot hash scope plan.auth
  cases hs : plan.signing with
  | none => simpa [purePlan, htx, hau, hs, roles_append] using And.intro tx auth
  | some signing =>
    have amounts := root_roles hash scope signing.amounts
    have scripts := root_roles hash scope signing.scripts
    have pq := root_roles hash scope signing.pqSpent
    cases ha : Staged.pureRoot hash scope signing.amounts
    cases hsc : Staged.pureRoot hash scope signing.scripts
    cases hpq : Staged.pureRoot hash scope signing.pqSpent
    simp only [purePlan, htx, hau, hs, ha, hsc, hpq, roles_append]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa only [htx] using tx
    · simpa only [hau] using auth
    · simpa only [ha] using amounts
    · simpa only [hsc] using scripts
    · simpa only [hpq] using pq
    · intro o mem
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp mem
      exact ⟨rfl, rfl⟩

theorem digest_reportable {hash q out} (source : Computation hash q out) : DigestReportable out := by
  refine ⟨?_, ?_⟩
  · rw [source.messages.signatures]
    cases out.work <;> simp
  · rw [source.observed]
    exact plan_roles hash q.scope _

private theorem reportRole {o : Observation} (stage : o.request.stage = .primitive)
    (index : o.request.index = Staged.roleIndex o.role) :
    ∃ name, DigestObservation.checkedRole o = .ok name := by
  have named : ∃ name, DigestObservation.roles[Staged.roleIndex o.role]? = some name := by
    cases o.role <;> exact ⟨_, rfl⟩
  obtain ⟨name, found⟩ := named
  refine ⟨name, ?_⟩
  simp [DigestObservation.checkedRole, index, stage, found, pure, Except.pure]

private theorem digestLoop {rows : List Observation} (roles : Roles rows) :
    (do for o in rows do discard (DigestObservation.checkedRole o) : Except String Unit) = .ok () := by
  induction rows with
  | nil => rfl
  | cons o rows ih =>
    obtain ⟨name, report⟩ := reportRole (roles o List.mem_cons_self).1 (roles o List.mem_cons_self).2
    have tail := ih (fun o mem => roles o (List.mem_cons_of_mem _ mem))
    simp [List.forIn_cons, report, bind, Except.bind, pure, Except.pure, discard] at tail ⊢
    exact tail

theorem DigestReportable.check {out} (source : DigestReportable out) : DigestObservation.check out = .ok () := by
  unfold DigestObservation.check
  simp only [source.cardinality, ↓reduceIte]
  exact digestLoop source.roles

private theorem signingReports {p rs ss} (signed : Coins.SignedRows p rs ss)
    (src : ∀ r ∈ rs, ∃ x, Coins.Original p x r.frame ∧ Coins.Aligned r.frame.inputs r.spent) :
    ∀ out, some out ∈ ss → DigestObservation.check out = .ok () := by
  induction signed with
  | nil => simp
  | @cons r rs s ss signed rest ih =>
    intro out mem
    rcases List.mem_cons.mp mem with first | tail
    · subst s
      obtain ⟨x, original, aligned⟩ := src r List.mem_cons_self
      cases body : r.frame.body with
      | old b => simp [Coins.Signed, body] at signed
      | modern view roots =>
        have agreement := Coins.signed_original original aligned body ((Coins.sign_iff p r _).mpr signed)
        exact (digest_reportable agreement.2.2.2.1).check
    · exact ih (fun r mem => src r (List.mem_cons_of_mem _ mem)) out tail

private theorem coinLoop (economic : List Coins.EconomicRow) (resolved : List Coins.Resolved)
    (signatures : List (Option Computed))
    (signatureChecks : ∀ out, some out ∈ signatures → DigestObservation.check out = .ok ()) :
    (do
      let mut signatures := signatures
      let mut rows := resolved
      for _ in economic do
        let s :: more := signatures | break
        let _ :: remaining := rows | break
        if let some x := s then DigestObservation.check x
        signatures := more
        rows := remaining : Except String Unit) = .ok () := by
  induction economic generalizing resolved signatures with
  | nil => rfl
  | cons row economic ih =>
    cases signatures with
    | nil => rfl
    | cons signing signatures =>
      cases resolved with
      | nil => rfl
      | cons resolvedHead resolved =>
        have tail := ih resolved signatures (fun out mem => signatureChecks out (List.mem_cons_of_mem _ mem))
        cases signing with
        | none =>
          simp [List.forIn_cons, bind, Except.bind, pure, Except.pure] at tail ⊢
          exact tail
        | some out =>
          have yes := signatureChecks out List.mem_cons_self
          simp [List.forIn_cons, yes, bind, Except.bind, pure, Except.pure] at tail ⊢
          exact tail

private theorem reportChecked {profile request proposal} (source : Coins.Component profile request proposal) :
    TypedCoinReport.checked proposal = .ok () := by
  obtain ⟨_, _, _, _, _, _, _, walked, signed, _⟩ := source
  have atResolved : ∀ r ∈ proposal.rows, ∃ x, Coins.Original request.parameters x r.frame ∧
      Coins.Aligned r.frame.inputs r.spent := by
    intro r mem
    obtain ⟨i, atRow⟩ := List.getElem?_of_mem mem
    have atInput : request.transactions[i]? = some r.frame.request := by
      rw [← walked.coverage.1, List.getElem?_map, atRow]; rfl
    obtain ⟨row, exactRow, _, original, aligned, _⟩ := walked.coverage.2 i r.frame.request atInput
    have same := Option.some.inj (exactRow.symm.trans atRow)
    subst row
    exact ⟨_, original, aligned⟩
  exact coinLoop _ _ _ (signingReports signed atResolved)

/-- The actual selected candidate's mandatory coin document exists because
its original resolved/signing rows pass the report checks. This is the
construction gate, not a promise of successful output I/O. -/
theorem coin_report {m q x c} (source : PreparedSource m q x) (candidate : Demanded q x c) (session : Nat) :
    ∃ coins, TypedCoinReport.reportDocument (collectorId session c) c.prepared.request.parent c.prepared.proposal = .ok coins := by
  have checked := reportChecked source.resolution.component
  have atCandidate : TypedCoinReport.checked c.prepared.proposal = .ok () := by
    rw [candidate.prepared]
    exact checked
  simp only [TypedCoinReport.reportDocument, atCandidate, Except.map]
  exact ⟨_, rfl⟩

end CoinReport

open MixedShielded (Job Evidence)

/-- The concrete decoder/fold and signature judgments for one reached
Action. Sapling needs no extra Pallas witness. No whole scan (or even
`checkJob` success) is included in this contract. -/
structure PallasInput (i : Nat) (j : Job) (e : Evidence) : Prop where
  variant : RedPallas.supported j = true
  prepared : ∃ localJob : Pallas.PreparedJob Zcash.Validation.Historical.Pallas.realization j,
    Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j = .ok localJob ∧
    ∃ expected, localJob.expected = some expected ∧ expected.derived = e.derived ∧
      expected.calls = e.receipts.map Receipt.call
  signatures : ∀ op ∈ RedPallas.operations i j (e.receipts.map Receipt.call), op.Valid

/-- Exact source-order Pallas obligations for the selected rows, only for
non-Sapling jobs. Association and accepted bits come from selected evidence. -/
def PallasInputs (plan : MixedShielded.Plan) (rows : List Evidence) : Prop :=
  ∀ i j e, (MixedShielded.jobs plan)[i]? = some j → rows[i]? = some e → j.pool ≠ .sapling → PallasInput i j e

private theorem callsAgree_of {cs : List Call} {rs : List Receipt} (same : cs = rs.map Receipt.call) :
    Pallas.callsAgree cs rs = true := by
  subst cs
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [Pallas.callsAgree, ih]

private theorem pallasCalls {i j} (rs : List Receipt) (accepted : rs.all Receipt.accepted = true)
    (signatures : ∀ op ∈ RedPallas.operations i j (rs.map Receipt.call), op.Valid) :
    (RedPallas.checkCalls i j (rs.map Receipt.call) rs).result = .ok () := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨yes, tailYes⟩ := Bool.and_eq_true_iff.mp accepted
    have tail := ih tailYes (fun op mem => signatures op (by
      simp only [RedPallas.operations, List.map_cons, List.filterMap_cons] at mem ⊢
      cases hit : RedPallas.operation i j r.call with
      | none => simpa only [hit] using mem
      | some _ =>
        simp only [List.mem_cons]
        exact .inr mem))
    cases atOp : RedPallas.operation i j r.call with
    | none => simpa [RedPallas.checkCalls, atOp, yes] using tail
    | some op =>
      have good := signatures op (by simp [RedPallas.operations, atOp])
      have verifies := op.verify_iff.mpr good
      simpa [RedPallas.checkCalls, atOp, yes, verifies] using tail

private theorem saplingJob {i j e} (pool : j.pool = .sapling)
    (associated : MixedShielded.association j e = true) (accepted : e.receipts.all Receipt.accepted = true) :
    (RedPallas.checkJob i j e).result = .ok () := by
  cases j with
  | old r q =>
    cases q <;> try contradiction
    simp [RedPallas.checkJob, RedPallas.supported, Pallas.prepareJob, Pallas.PreparedJob.check,
      MixedShielded.Job.pool, associated, accepted]
  | modern j =>
    obtain ⟨cut, tag, ordinal, txid, auth, bundle⟩ := j
    cases bundle with
    | sapling b =>
      simp [RedPallas.checkJob, RedPallas.supported, Pallas.prepareJob, Pallas.PreparedJob.check,
        MixedShielded.Job.pool, associated, accepted]
    | protocol b => cases h : b.pool <;> simp [MixedShielded.Job.pool, h] at pool

private theorem localJob {i j e} (source : PallasInput i j e)
    (associated : MixedShielded.association j e = true) (accepted : e.receipts.all Receipt.accepted = true) :
    (RedPallas.checkJob i j e).result = .ok () := by
  obtain ⟨localJob, prepared, expected, opened, key, calls⟩ := source.prepared
  have binding : localJob.check e = true := by
    simp [Pallas.PreparedJob.check, opened, key, callsAgree_of calls]
  simp only [RedPallas.checkJob, source.variant, ↓reduceIte, prepared, binding, associated, Bool.and_self, opened, calls]
  exact pallasCalls e.receipts accepted source.signatures

private theorem pallasScan {js rows start} (covered : MixedShielded.Covered js rows)
    (source : ∀ i j e, js[i]? = some j → rows[i]? = some e → j.pool ≠ .sapling → PallasInput (start + i) j e) :
    (RedPallas.scan start js rows).result = .ok () := by
  induction covered generalizing start with
  | nil => rfl
  | @cons j e js rows associated accepted tail ih =>
    have head : (RedPallas.checkJob start j e).result = .ok () := by
      by_cases sapling : j.pool = .sapling
      · exact saplingJob sapling associated accepted
      · exact localJob (by simpa only [Nat.add_zero] using source 0 j e rfl rfl sapling) associated accepted
    have rest := ih (start := start + 1) (fun i j e hj he action => by
      simpa only [Nat.add_assoc, Nat.add_comm 1] using source (i + 1) j e hj he action)
    simpa [RedPallas.scan, RedPallas.Report.before, head] using rest

/-- Run the real inspector from source evidence, with the original aligned
receipt list and concrete local primitive judgments. -/
theorem pallas_inspect {plan rows} (covered : MixedShielded.Covered (MixedShielded.jobs plan) rows)
    (source : PallasInputs plan rows) : (RedPallas.inspect plan rows).result = .ok () :=
  pallasScan (start := 0) covered (fun i j e hj he action => by
    simpa only [Nat.zero_add] using source i j e hj he action)

/-- The runtime's selected early ordinary Pallas branch. -/
@[no_expose] def earlyPallas (p : NU8Acceptance.Providers) : Bool := NU8Acceptance.pallasBeforeRecovery p

theorem earlyPallas_eq (p : NU8Acceptance.Providers) :
    earlyPallas p =
      ((p.recoveryMode.mode != .native && !p.localRedJubjub && p.localSapling.isNone) &&
        (p.localSinsemilla || p.redpallas.isSome)) := by
  simp only [earlyPallas, NU8Acceptance.pallasBeforeRecovery, NU8Acceptance.gateBeforeRecovery]

/-- Exactly the reached ordinary inspector, before or after recovery.
All other ordinary modes and a selected local Action gate have no such
obligation. -/
structure OrdinaryGate (p : NU8Acceptance.Providers) (action : Action)
    (plan : MixedShielded.Plan) (rows : List Evidence) : Prop where
  before : action = none → earlyPallas p = true → PallasInputs plan rows
  after : Setup.earlyGate p action = false → Setup.postPallas p = true → PallasInputs plan rows

/-- The selected Action collector uses its owned local gate, never the
ordinary Pallas inspector on the same returned rows. -/
theorem OrdinaryGate.local_action (p : NU8Acceptance.Providers) (check : NU8Acceptance.ActionCheck)
    (plan : MixedShielded.Plan) (rows : List Evidence) : OrdinaryGate p (some check) plan rows := by
  constructor
  · intro impossible
    cases impossible
  · simp [Setup.earlyGate]

private theorem preGate_of {p action plan rows session}
    (finish : MixedShielded.finish plan rows = .ok ())
    (selected : ∀ check, action = some check → ActionLocalSelection.check session plan rows = .ok ())
    (ordinary : OrdinaryGate p action plan rows) : Setup.preGate p action session plan rows = .ok () := by
  cases branch : action with
  | some check => simpa only [Setup.preGate, branch] using selected check branch
  | none =>
    simp only [Setup.preGate, NU8Acceptance.shieldedCheck]
    split
    · rename_i h
      exact pallas_inspect (MixedShielded.finish_sound finish) (ordinary.before branch h)
    · split
      · simp [finish, Except.mapError]
      · rfl

theorem pre_gate {m action session q x plan build original r} {p : NU8Acceptance.Providers}
    (selected : NU8SelectedEvidence.Selected m p.localSapling action session q x plan build original r)
    (ordinary : OrdinaryGate p action plan r.shielded) : Setup.preGate p action session plan r.shielded = .ok () :=
  preGate_of selected.finish selected.actionGate ordinary

theorem post_gate {m action session q x plan build original r} {p : NU8Acceptance.Providers}
    (selected : NU8SelectedEvidence.Selected m p.localSapling action session q x plan build original r)
    (ordinary : OrdinaryGate p action plan r.shielded) (late : Setup.earlyGate p action = false)
    (sinsemilla : Setup.postPallas p = true) : (RedPallas.inspect plan r.shielded).result = .ok () :=
  pallas_inspect (MixedShielded.finish_sound selected.finish) (ordinary.after late sinsemilla)

theorem selected_gates {m action session q x plan build original r} {p : NU8Acceptance.Providers}
    (selected : NU8SelectedEvidence.Selected m p.localSapling action session q x plan build original r)
    (ordinary : OrdinaryGate p action plan r.shielded) :
    Setup.preGate p action session plan r.shielded = .ok () ∧
    (Setup.earlyGate p action = false → Setup.postPallas p = true →
      (RedPallas.inspect plan r.shielded).result = .ok ()) :=
  ⟨pre_gate selected ordinary, post_gate selected ordinary⟩

end Zcash.Runtime.NU8GateSupply
