module

public import Zcash.Validation.Historical.LocalScript
public import Zcash.Validation.Historical.ScriptLocalProofs
public import Zcash.Validation.Historical.SigopsExec
public import Zcash.Block.Supported.Proofs
public import Zcash.Pools.Transparent.Script.VM.EventBounds
public import Zcash.Validation.Historical.MixedBlockProjectionProofs
public import Zcash.Validation.Historical.V5PreparedContextProofs

@[expose] public section

namespace Zcash.Validation.Historical.LocalScript

open Zcash.Pools.Transparent.Script Zcash.Primitives.Historical
open Zcash.Transaction.Transparent.Wire (InputView)
open ScriptDigest (TxView)

abbrev blake := Zcash.Primitives.Blake2b256.hash
abbrev primitives := ScriptLocal.primitives

structure Trace (tx : TxView) (previous : List Output) (i : Nat) (plan : VM.Plan Unit)
    (events signing : List VM.Event) (verdict : Except VM.Failure Unit) : Prop where
  run : VM.Runs plan events verdict
  eventsTruth : ∀ e ∈ events, VM.Meaning primitives e
  signingTruth : ∀ e ∈ signing, VM.Meaning primitives e
  messages : ScriptDigest.check blake tx previous i events signing = .ok ()

theorem Trace.evaluation (trace : Trace tx previous i (ScriptExecution.program tx i wire coin) events signing verdict) :
    VM.Evaluation (ScriptExecution.context tx i wire) (wire.scriptSig.extract tx.bytes)
      coin.scriptPubKey events verdict :=
  (VM.execute_iff _ _ _ _ _).mp trace.run

theorem Trace.verify_bounds
    (trace : Trace tx previous i (ScriptExecution.program tx i wire coin) events signing verdict)
    (reached : VM.Event.verify trial digest accepted ∈ events) :
    VM.VerifyBounded trial digest :=
  trace.evaluation.verify_shape reached

theorem Trace.hash_bounds
    (trace : Trace tx previous i (ScriptExecution.program tx i wire coin) events signing verdict)
    (reached : VM.Event.hash site algorithm input output ∈ events) :
    VM.SiteBounded site ∧ input.size ≤ 520 :=
  trace.evaluation.hash_shape reached

private theorem demand_width (d : ScriptDigest.Demand) : (d.value primitives).size = 32 := by
  cases d with
  | sha256d => exact (primitives.hash .hash256 _).property
  | ready d => exact d.property

private theorem check_verify (made : ScriptDigest.message blake tx previous i trial = .ok d)
    (rest : ScriptDigest.check blake tx previous i es ss = .ok ()) :
    ScriptDigest.check blake tx previous i
      (.verify trial (d.value primitives) valid :: es)
      (match d with | .ready _ => ss
                    | .sha256d raw => .hash trial.candidate.site .hash256 raw (d.value primitives) :: ss) = .ok () := by
  cases d with
  | ready => simp [ScriptDigest.check, ScriptDigest.consume, ScriptDigest.Demand.value, made, rest, bind, Except.bind]
  | sha256d raw =>
    have width : (primitives.hash .hash256 raw).val.size = 32 := (primitives.hash .hash256 raw).property
    simp [ScriptDigest.check, ScriptDigest.consume, ScriptDigest.Demand.value, made, rest, width, bind, Except.bind]

/-- The suffix originated in the reached continuations, rather than in a
replayed external result; even a rejected VM path has truthful events. -/
theorem drive_sound {tx previous i plan es ss events signing verdict}
    (ran : drive tx previous i plan es ss = .ok (events, signing, verdict)) :
    ∃ tail hashes, events = es.reverse ++ tail ∧ signing = ss.reverse ++ hashes ∧
      Trace tx previous i plan tail hashes verdict := by
  induction plan generalizing es ss with
  | done result =>
    simp only [drive, Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl, rfl⟩ := ran
    exact ⟨[], [], by simp, by simp, .mk .done (by simp) (by simp) rfl⟩
  | attempt candidate next ih =>
    obtain ⟨tail, hashes, he, hs, trace⟩ := ih ran
    exact ⟨.attempt candidate :: tail, hashes, by simpa using he, hs,
      ⟨.attempt trace.run, List.forall_mem_cons.mpr ⟨trivial, trace.eventsTruth⟩, trace.signingTruth,
        trace.messages⟩⟩
  | hash site algorithm input next ih =>
    obtain ⟨tail, hashes, he, hs, trace⟩ := ih _ ran
    exact ⟨.hash site algorithm input (primitives.hash algorithm input).val :: tail, hashes,
      by simpa using he, hs, ⟨.hash (primitives.hash algorithm input).property trace.run,
        List.forall_mem_cons.mpr ⟨rfl, trace.eventsTruth⟩, trace.signingTruth, trace.messages⟩⟩
  | verify trial next ih =>
    rw [drive] at ran
    cases made : ScriptDigest.message blake tx previous i trial with
    | error e => simp [made] at ran
    | ok demand =>
      let digest := demand.value primitives
      let valid := primitives.verify trial.candidate.key trial.der digest
      have finish {tail hashes} (trace : Trace tx previous i (next valid) tail hashes verdict) :
          Trace tx previous i (.verify trial next) (.verify trial digest valid :: tail)
            (match demand with
             | .ready _ => hashes
             | .sha256d raw => .hash trial.candidate.site .hash256 raw digest :: hashes) verdict := by
        refine ⟨.verify (demand_width demand) trace.run, List.forall_mem_cons.mpr ⟨rfl, trace.eventsTruth⟩,
          ?_, check_verify made trace.messages⟩
        cases demand with
        | ready => exact trace.signingTruth
        | sha256d => exact List.forall_mem_cons.mpr ⟨rfl, trace.signingTruth⟩
      cases demand with
      | ready d =>
        rw [made] at ran
        obtain ⟨tail, hashes, he, hs, trace⟩ := ih _ ran
        exact ⟨.verify trial digest valid :: tail, hashes, by simpa using he, hs, finish trace⟩
      | sha256d raw =>
        rw [made] at ran
        obtain ⟨tail, hashes, he, hs, trace⟩ := ih _ ran
        exact ⟨.verify trial digest valid :: tail, .hash trial.candidate.site .hash256 raw digest :: hashes,
          by simpa using he, by simpa using hs, finish trace⟩

/-- Source answers determine the same path, including every negative trial.
No external exchange, signing ordinal envelope or positive-signature
assumption is needed to realize it. -/
theorem drive_complete {tx : TxView} {previous i plan events verdict} (wire : tx.Wire)
    (run : VM.Runs plan events verdict)
    (truth : ∀ e ∈ events, VM.Meaning primitives e)
    (messages : ∀ trial digest valid, VM.Event.verify trial digest valid ∈ events →
      ScriptDigest.DigestSpec blake primitives tx previous i trial digest)
    (es ss : List VM.Event) :
    ∃ signing, drive tx previous i plan es ss = .ok (es.reverse ++ events, signing, verdict) := by
  induction run generalizing es ss with
  | done => exact ⟨ss.reverse, by simp [drive]⟩
  | attempt _ ih =>
    obtain ⟨signing, ran⟩ := ih (fun e h => truth e (List.mem_cons_of_mem _ h))
      (fun t d b h => messages t d b (List.mem_cons_of_mem _ h)) (_ :: es) ss
    exact ⟨signing, by simpa [drive] using ran⟩
  | hash width run ih =>
    have answer := truth _ List.mem_cons_self
    simp only [VM.Meaning] at answer
    subst_vars
    obtain ⟨signing, ran⟩ := ih (fun e h => truth e (List.mem_cons_of_mem _ h))
      (fun t d b h => messages t d b (List.mem_cons_of_mem _ h)) (_ :: es) ss
    exact ⟨signing, by simpa [drive] using ran⟩
  | verify width run ih =>
    have answer := truth _ List.mem_cons_self
    simp only [VM.Meaning] at answer
    subst_vars
    rename_i k tail result t digest
    obtain ⟨d, made, eq⟩ := (ScriptDigest.message_iff wire).mpr (messages _ _ _ List.mem_cons_self)
    subst digest
    let value := d.value primitives
    let valid := primitives.verify t.candidate.key t.der value
    let nextSigning := match d with
      | .ready _ => ss
      | .sha256d raw => .hash t.candidate.site .hash256 raw value :: ss
    obtain ⟨signing, ran⟩ := ih (fun e h => truth e (List.mem_cons_of_mem _ h))
      (fun u dg b h => messages u dg b (List.mem_cons_of_mem _ h))
      (.verify t value valid :: es) nextSigning
    refine ⟨signing, ?_⟩
    rw [drive, show ScriptDigest.message Zcash.Primitives.Blake2b256.hash tx previous i t = .ok d from made]
    change drive tx previous i (k valid) (.verify t value valid :: es) nextSigning =
      .ok (es.reverse ++ .verify t value valid :: tail, signing, result)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ran

/-- Each paired original input and resolved output must finish successfully
under the selected era. No receipt or execution of the producer is assumed. -/
inductive ValidInputs (tx : TxView) (previous : List Output) :
    Nat → List InputView → List Output → Prop where
  | nil : ValidInputs tx previous i [] []
  | next : VM.Evaluation (ScriptExecution.context tx i wire) (wire.scriptSig.extract tx.bytes)
      coin.scriptPubKey events (.ok ()) →
      (∀ e ∈ events, VM.Meaning primitives e) →
      (∀ trial digest valid, VM.Event.verify trial digest valid ∈ events →
        ScriptDigest.DigestSpec blake primitives tx previous i trial digest) →
      ValidInputs tx previous (i + 1) wires coins →
      ValidInputs tx previous i (wire :: wires) (coin :: coins)

/-- The selected occurrence is tied both to the original view and to the
prepared fold's exact resolution. `PreparedSource` supplies original-wire
and checked-parent provenance for that prepared fold. -/
structure Site (scope : MixedBlockValidation.Prepared) (job : Job) (tx : TxView)
    (coins : List Output) : Prop where
  selected : ScriptExecution.selected scope.commitments.projection scope.prepared job = some tx
  admitted : ScriptExecution.admitted scope.prepared tx = true
  coinsAt : scope.prepared.scriptContexts[job.txIndex]? = some coins
  original : job = originalJob scope job.txIndex coins

theorem Site.kind (site : Site scope job tx coins) : job.kind = .scripts :=
  congrArg Job.kind site.original

theorem Site.previous (site : Site scope job tx coins) : job.previousOutputs = coins :=
  congrArg Job.previousOutputs site.original

theorem Site.occurrence (site : Site scope job tx coins) :
    scope.commitments.projection.view.transactions[job.txIndex]? = some tx.supported := by
  have selected := site.selected
  simp only [ScriptExecution.selected, site.kind, ite_true] at selected
  cases original : scope.commitments.projection.view.transactions[job.txIndex]? with
  | none => simp [original] at selected
  | some view =>
    simp only [original, Option.map_some, Option.some.injEq] at selected
    simp [← selected]

/-- The selected view itself carries the original enclosing bytes; no digest
or subsequent Script field is read from the projected DTO. -/
theorem Site.wire (site : Site scope job tx coins)
    (prepared : MixedBlockValidation.PreparedSource sha projectionHash state cursor receivedAt scope) :
    tx.Wire ∧ tx.bytes = scope.commitments.projection.view.cursor.bytes := by
  obtain ⟨plan, transactions, wire, _, _, assembled⟩ := prepared.commitments.projection
  have fixed : Zcash.Block.Supported.ViewWireSpec cursor scope.commitments.projection.view
      { cursor with position := cursor.limit } := by
    rw [assembled]
    exact wire
  have original := fixed.transaction_at site.occurrence
  exact ⟨original.1, original.2.1.trans (congrArg (·.bytes) fixed.1).symm⟩

def InputSource (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  ∃ tx coins, Site scope job tx coins ∧ tx.Wire ∧
    ValidInputs tx coins 0 (ScriptExecution.spends tx job.txIndex) coins

/-- Entire successful input inventory, including successful no-call programs.
The running count charges the original input's redeem alone. -/
inductive Inputs (tx : TxView) (job : Job) :
    Nat → List InputView → List Output → List ScriptInput → Nat → Prop where
  | nil : Inputs tx job i [] [] [] 0
  | next : Trace tx job.previousOutputs i (ScriptExecution.program tx i wire coin) events signing (.ok ()) →
      Inputs tx job (i + 1) wires coins rows additional →
      Inputs tx job i (wire :: wires) (coin :: coins) (⟨i, events, signing⟩ :: rows)
        (additionalFor (wire.scriptSig.extract tx.bytes) coin.scriptPubKey + additional)

def Source (scope : MixedBlockValidation.Prepared) (job : Job) (w : Witness) : Prop :=
  ∃ tx coins rows, Site scope job tx coins ∧
    w.execution = ⟨job, ScriptExecution.version tx, tx.branch, rows⟩ ∧
    Inputs tx job 0 (ScriptExecution.spends tx job.txIndex) coins rows w.additional

private theorem inputs_sound {tx job i wires coins es ss rows count}
    (ran : inputs tx job i wires coins es ss = .ok (rows, count)) :
    ∃ tail additional, rows = es.reverse ++ tail ∧ count = ss + additional ∧
      Inputs tx job i wires coins tail additional := by
  induction wires generalizing i coins es ss with
  | nil =>
    cases coins with
    | nil =>
      simp only [inputs, Except.ok.injEq, Prod.mk.injEq] at ran
      exact ⟨[], 0, by simpa using ran.1.symm, by simpa using ran.2.symm, .nil⟩
    | cons => contradiction
  | cons wire wires ih =>
    cases coins with
    | nil => contradiction
    | cons coin coins =>
      rw [inputs] at ran
      change (match drive tx job.previousOutputs i (ScriptExecution.program tx i wire coin) [] [] with
        | .error e => Except.error (Error.signing e)
        | .ok (events, signing, verdict) =>
          match verdict with
          | .error cause => Except.error (Error.script job.txIndex cause ⟨i, events, signing⟩)
          | .ok () => inputs tx job (i + 1) wires coins (⟨i, events, signing⟩ :: es)
              (ss + additionalFor (wire.scriptSig.extract tx.bytes) coin.scriptPubKey)) = .ok (rows, count) at ran
      cases driven : drive tx job.previousOutputs i (ScriptExecution.program tx i wire coin) [] [] with
      | error e => simp [driven] at ran
      | ok x =>
        obtain ⟨events, signing, verdict⟩ := x
        cases verdict with
        | error cause => simp [driven] at ran
        | ok u =>
          cases u
          rw [driven] at ran
          obtain ⟨tail, additional, he, hc, traced⟩ := ih ran
          obtain ⟨_, _, he', hs', trace⟩ := drive_sound driven
          simp only [List.reverse_nil, List.nil_append] at he' hs'
          subst_vars
          exact ⟨_, _, by simp, Nat.add_assoc .., .next trace traced⟩

private theorem inputs_complete {tx : TxView} {job : Job} {i wires coins}
    (wire : tx.Wire) (valid : ValidInputs tx job.previousOutputs i wires coins)
    (es : List ScriptInput) (ss : Nat) :
    ∃ rows count, inputs tx job i wires coins es ss = .ok (rows, count) := by
  induction valid generalizing es ss with
  | nil => exact ⟨es.reverse, ss, rfl⟩
  | next evaluated truth message _ ih =>
    rename_i i input events wires coins coin validTail
    have run := (VM.execute_iff _ _ _ _ _).mpr evaluated
    obtain ⟨signing, ran⟩ := drive_complete wire run truth message [] []
    simp only [List.reverse_nil, List.nil_append] at ran
    obtain ⟨rows, count, done⟩ := ih (⟨i, events, signing⟩ :: es)
      (ss + additionalFor (input.scriptSig.extract tx.bytes) coin.scriptPubKey)
    refine ⟨rows, count, ?_⟩
    simp only [inputs, ran]
    exact done

theorem produce_sound {scope job w} (made : produce scope job = .ok w) : Source scope job w := by
  unfold produce at made
  cases selected : ScriptExecution.selected scope.commitments.projection scope.prepared job with
  | none => simp [selected] at made
  | some tx =>
    simp only [selected] at made
    split at made <;> try contradiction
    rename_i allowed
    cases atCoins : scope.prepared.scriptContexts[job.txIndex]? with
    | none => simp [atCoins] at made
    | some coins =>
      simp only [atCoins] at made
      split at made <;> try contradiction
      rename_i original
      cases ran : inputs tx job 0 (ScriptExecution.spends tx job.txIndex) coins [] 0 with
      | error e => simp [ran, bind, Except.bind] at made
      | ok pair =>
        obtain ⟨rows, count⟩ := pair
        simp only [ran, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at made
        subst w
        obtain ⟨tail, additional, he, hs, inventory⟩ := inputs_sound ran
        simp only [List.reverse_nil, List.nil_append, Nat.zero_add] at he hs
        subst rows count
        exact ⟨tx, coins, tail, ⟨selected, by simpa using allowed, atCoins, by simpa using original⟩,
          rfl, inventory⟩

theorem produce_complete {scope job} (source : InputSource scope job) : ∃ w, produce scope job = .ok w := by
  obtain ⟨tx, coins, site, wire, valid⟩ := source
  have aligned : ValidInputs tx job.previousOutputs 0 (ScriptExecution.spends tx job.txIndex) coins := by
    simpa only [site.previous] using valid
  obtain ⟨rows, count, ran⟩ := inputs_complete wire aligned [] 0
  exact ⟨⟨⟨job, ScriptExecution.version tx, tx.branch, rows⟩, count⟩, by
    simp [produce, site.selected, site.admitted, site.coinsAt, ran,
      show ¬ job ≠ originalJob scope job.txIndex coins from not_not_intro site.original,
      bind, Except.bind, pure, Except.pure]⟩

theorem Source.receipt_job (source : Source scope job w) : w.receipt.job = job := by
  obtain ⟨_, _, _, _, eq, _⟩ := source
  simp [eq]

theorem Source.receipt_shape (source : Source scope job w) :
    successfulReceiptFor scope.prepared job w.receipt = true := by
  obtain ⟨_, _, _, site, eq, _⟩ := source
  simp [successfulReceiptFor, Witness.receipt, eq, site.kind, noModernTrees, emptyReceiptData]

theorem Inputs.replay (source : Inputs tx job i wires coins rows additional) :
    ScriptExecution.replayInputs tx job i wires coins rows = .ok () := by
  induction source with
  | nil => rfl
  | next trace _ ih =>
    have ran := (VM.replay_iff _ _ _).mpr trace.run
    simp [ScriptExecution.replayInputs, ran, ih]

theorem Inputs.messages (source : Inputs tx job i wires coins rows additional) :
    ScriptExecution.messages blake (rows.map (ScriptExecution.workFor tx job)) = .ok () := by
  induction source with
  | nil => rfl
  | next trace _ ih =>
    simp [ScriptExecution.messages, ScriptExecution.workFor, trace.messages, ih,
      bind, Except.bind, Except.mapError]

theorem Inputs.truthful (source : Inputs tx job i wires coins rows additional)
    (member : row ∈ rows) :
    (∀ e ∈ row.events, VM.Meaning primitives e) ∧ (∀ e ∈ row.signing, VM.Meaning primitives e) := by
  induction source with
  | nil => simp at member
  | next trace _ ih =>
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨trace.eventsTruth, trace.signingTruth⟩
    · exact ih rest

theorem Source.inspect (source : Source scope job w) :
    ∃ tx, ScriptExecution.inspect scope.commitments.projection scope.prepared w.receipt =
      .ok (w.execution.inputs.map (ScriptExecution.workFor tx job)) ∧
      ScriptExecution.messages blake (w.execution.inputs.map (ScriptExecution.workFor tx job)) = .ok () := by
  obtain ⟨tx, coins, rows, site, eq, inventory⟩ := source
  refine ⟨tx, ?_, ?_⟩
  · have replay := inventory.replay
    simp [ScriptExecution.inspect, eq, site.selected, site.admitted, site.previous, replay]
  · simpa only [eq] using inventory.messages

theorem Source.check (source : Source scope job w) :
    ScriptExecution.check blake scope.commitments.projection scope.prepared [w.receipt] = .ok () := by
  obtain ⟨tx, inspected, checked⟩ := source.inspect
  simp [ScriptExecution.check, ScriptExecution.collect, inspected, checked, bind, Except.bind, pure, Except.pure]

theorem Source.truthful (source : Source scope job w) :
    ScriptExecution.Truthful primitives [w.receipt] := by
  obtain ⟨tx, coins, rows, site, eq, inventory⟩ := source
  intro receipt member t trans row found
  simp only [List.mem_singleton] at member
  subst receipt
  simp only [Witness.receipt_execution, Option.some.injEq] at trans
  subst t
  exact inventory.truthful (by simpa only [eq] using found)

private theorem verify_width (run : VM.Runs plan events verdict)
    (member : VM.Event.verify t digest b ∈ events) : digest.size = 32 := by
  induction run with
  | done => simp at member
  | attempt _ ih | hash _ _ ih =>
    exact ih ((List.mem_cons.mp member).resolve_left (by intro eq; cases eq))
  | verify width _ ih =>
    rcases List.mem_cons.mp member with eq | tail
    · cases eq
      exact width
    · exact ih tail

private theorem combined_event {e : VM.Event} (truth : VM.Meaning primitives e)
    (width : ∀ t digest b, e = .verify t digest b → digest.size = 32) :
    ScriptLocal.combined.eventCheck e = true := by
  cases e with
  | attempt => rfl
  | hash site a input output =>
    exact (ScriptHashes.hash_event_meaning_iff ScriptEcdsa.verify site a input output).mp truth
  | verify trial digest result =>
    have proper := width trial digest result rfl
    change result = ScriptEcdsa.verify trial.candidate.key trial.der digest at truth
    change (digest.size == 32 && result == ScriptEcdsa.verify trial.candidate.key trial.der digest) = true
    simp [proper, truth]

private def NotVerify : VM.Event → Prop
  | .verify .. => False
  | _ => True

private theorem signing_hashes {tx previous i events signing}
    (ok : ScriptDigest.check blake tx previous i events signing = .ok ()) (mem : e ∈ signing) : NotVerify e := by
  induction events generalizing signing with
  | nil => cases signing <;> simp [ScriptDigest.check] at *
  | cons head tail ih =>
    cases head with
    | attempt | hash => exact ih ok mem
    | verify trial digest result =>
      rw [ScriptDigest.check] at ok
      cases made : ScriptDigest.message blake tx previous i trial with
      | error error => simp [made, bind, Except.bind] at ok
      | ok demand =>
        cases demand with
        | ready d =>
          by_cases same : d.val = digest
          · exact ih (by simpa only [made, bind, Except.bind, ScriptDigest.consume, ite_eq_left same] using ok) mem
          · simp [made, bind, Except.bind, ScriptDigest.consume, same] at ok
        | sha256d raw =>
          cases signing with
          | nil => simp [made, bind, Except.bind, ScriptDigest.consume] at ok
          | cons first later =>
            by_cases shape : first = .hash trial.candidate.site .hash256 raw digest ∧ digest.size = 32
            · rcases List.mem_cons.mp mem with rfl | member
              · rw [shape.1]; trivial
              · exact ih (by simpa only [made, bind, Except.bind, ScriptDigest.consume, ite_eq_left shape] using ok) member
            · simp [made, bind, Except.bind, ScriptDigest.consume, shape] at ok

theorem Inputs.combined (source : Inputs tx job i wires coins rows additional) :
    rows.all (fun r => r.events.all ScriptLocal.combined.eventCheck &&
      r.signing.all ScriptLocal.combined.eventCheck) = true := by
  induction source with
  | nil => rfl
  | next trace _ ih =>
    have evaluated : ∀ e ∈ _, ScriptLocal.combined.eventCheck e = true := fun e present =>
      combined_event (trace.eventsTruth e present) fun _ _ _ eq => verify_width trace.run (eq ▸ present)
    have signed : ∀ e ∈ _, ScriptLocal.combined.eventCheck e = true := fun e present =>
      combined_event (trace.signingTruth e present) fun _ _ _ eq => by
        have noVerification := signing_hashes trace.messages present
        rw [eq] at noVerification
        exact noVerification.elim
    simp [List.all_cons, List.all_eq_true.mpr evaluated, List.all_eq_true.mpr signed, ih]

theorem Source.combined_check (source : Source scope job w) :
    ScriptLocal.combined.check [w.receipt] = true := by
  obtain ⟨_, _, rows, _, eq, inventory⟩ := source
  have check := inventory.combined
  have enabled : ScriptLocal.combined.enabled = true := rfl
  simpa only [ScriptLocal.Profile.check, enabled, Bool.not_true, Bool.false_or, List.all_cons, List.all_nil,
    Bool.and_true, Witness.receipt_execution, eq] using check

/-- Each ordinary readback uses the original occurrence and digest semantics;
coinbase has no spend occurrence. The wire premise is supplied by the
original prepared scope, never by the local receipt. -/
theorem Source.input_source {tx wire} {i : Nat} (source : Source scope job w)
    (choice : ScriptExecution.selected scope.commitments.projection scope.prepared job = some tx)
    (ordinary : 0 < job.txIndex) (original : tx.Wire) (found : tx.supported.inputs[i]? = some wire) :
    ∃ coin events signing, w.execution.inputs[i]? = some ⟨i,events,signing⟩ ∧
      ScriptExecution.InputSource blake primitives tx job.previousOutputs i wire coin events := by
  have eq := source.receipt_job
  obtain ⟨trans, coin, events, signing, h, _, _, _, _, _, row, atInput⟩ :=
    ScriptExecution.input_source source.check source.truthful (List.mem_singleton_self _)
      (by simpa only [eq] using choice) (by simpa only [eq] using ordinary) original found
  have same := Option.some.inj ((Witness.receipt_execution w).symm.trans h)
  subst trans
  exact ⟨coin, events, signing, row, by simpa only [eq] using atInput⟩

theorem Inputs.valid (source : Inputs tx job i wires coins rows additional) (wire : tx.Wire) :
    ValidInputs tx job.previousOutputs i wires coins := by
  induction source with
  | nil => exact .nil
  | next trace _ ih =>
    exact .next ((VM.execute_iff _ _ _ _ _).mp trace.run) trace.eventsTruth
      (fun _ _ _ mem => ScriptDigest.check_sound wire trace.messages trace.signingTruth mem) ih

theorem Source.input (source : Source scope job w)
    (prepared : MixedBlockValidation.PreparedSource sha projectionHash state cursor receivedAt scope) :
    InputSource scope job := by
  obtain ⟨tx, coins, rows, site, _, inventory⟩ := source
  have wire := (site.wire prepared).1
  exact ⟨tx, coins, site, wire, by simpa only [site.previous] using inventory.valid wire⟩

theorem produce_iff {scope : MixedBlockValidation.Prepared} {job}
    (prepared : MixedBlockValidation.PreparedSource sha projectionHash state cursor receivedAt scope) :
    (∃ w, produce scope job = .ok w) ↔ InputSource scope job :=
  ⟨fun ⟨_, ran⟩ => (produce_sound ran).input prepared, produce_complete⟩

theorem Inputs.aligned (source : Inputs tx job i wires coins rows additional) :
    wires.length = coins.length ∧ rows.length = wires.length := by
  induction source <;> simp_all

theorem Inputs.index (source : Inputs tx job i wires coins rows additional) (found : rows[k]? = some row) :
    row.index = i + k := by
  induction source generalizing k with
  | nil => simp at found
  | next _ _ ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst row
      simp
    | succ k =>
      have later := ih (by simpa only [List.getElem?_cons_succ] using found)
      omega

/-- Count and ordering also cover programs that make no primitive calls. -/
theorem Source.input_inventory (source : Source scope job w) :
    w.execution.inputs.length = job.previousOutputs.length ∧
      ∀ (k : Nat) (row : ScriptInput), w.execution.inputs[k]? = some row → row.index = k := by
  obtain ⟨_, coins, rows, site, eq, inventory⟩ := source
  rw [eq, site.previous]
  exact ⟨inventory.aligned.2.trans inventory.aligned.1,
    fun k row atRow => by simpa only [Nat.zero_add] using inventory.index atRow⟩

/-- Connect the exact Script vector to the independent ordinary fold at the
same block ordinal. The retained parent's table and prior same-block outputs
are those of that fold, not separate supplied coins. -/
theorem Source.resolved (source : Source scope job w)
    (prepared : MixedBlockValidation.PreparedSource sha projectionHash state cursor receivedAt scope)
    (fold : SourcePreparedFold state scope.commitments.projection.block scope.prepared)
    (ordinary : 0 < job.txIndex) :
    ∃ transaction before after spent total spentCoinbase,
      scope.commitments.projection.block.transactions[job.txIndex]? = some transaction ∧
      V5SignatureDigest.PreparedContextAt state scope.commitments.projection.block scope.prepared
        job.txIndex transaction before after job.previousOutputs ∧
      SourceResolvedInputs state.profile.consensus (state.height + 1) before.utxos transaction.inputs
        spent job.previousOutputs total spentCoinbase := by
  obtain ⟨tx, coins, _, site, _, _⟩ := source
  obtain ⟨transaction, selected⟩ := prepared.commitments.projection.transaction_at site.occurrence
  obtain ⟨before, after, spent, previous, total, spentCoinbase, context, resolved⟩ :=
    V5SignatureDigest.preparedContextAt_of_fold fold ordinary selected
  have atContext : scope.prepared.scriptContexts[job.txIndex]? = some previous := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, found⟩ := context
    exact found.2
  have same := Option.some.inj (site.coinsAt.symm.trans atContext)
  exact ⟨transaction, before, after, spent, total, spentCoinbase, selected,
    by simpa only [site.previous, same] using context, by simpa only [site.previous, same] using resolved⟩

theorem Inputs.zip_count (source : Inputs tx job i wires coins rows additional) :
    additional = ((wires.zip coins).map fun (wire, coin) =>
      additionalFor (wire.scriptSig.extract tx.bytes) coin.scriptPubKey).sum := by
  induction source with
  | nil => rfl
  | next _ _ ih => simp [ih]

theorem Source.coinbase (source : Source scope job w) (index : job.txIndex = 0) :
    w.execution.inputs = [] ∧ w.receipt.sigops = 0 := by
  obtain ⟨tx, coins, rows, _, eq, inventory⟩ := source
  have empty : rows = [] := by simpa [ScriptExecution.spends, index] using inventory.aligned.2
  exact ⟨by simp [eq, empty], by simpa [ScriptExecution.spends, index] using inventory.zip_count⟩

private theorem ordinary_counts (tx : TxView) (i : Nat) (coins : List Output) (ordinary : i ≠ 0)
    (aligned : tx.supported.inputs.length = coins.length) :
    (Sigops.transaction tx.bytes i tx.supported coins).additional =
      ((tx.supported.inputs.zip coins).map fun (wire, coin) =>
        additionalFor (wire.scriptSig.extract tx.bytes) coin.scriptPubKey).sum := by
  unfold Sigops.TransactionCount.additional Sigops.transaction
  apply congrArg List.sum
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_map, List.getElem?_mapIdx, ite_eq_right ordinary, List.getElem?_toArray]
  cases atWire : tx.supported.inputs[k]? with
  | none =>
    cases zipped : (tx.supported.inputs.zip coins)[k]? with
    | none => rfl
    | some pair =>
      have atInput := (List.getElem?_zip_eq_some.mp zipped).1
      rw [atWire] at atInput
      contradiction
  | some wire =>
    have present : k < coins.length := by
      rw [← aligned]
      exact (List.getElem?_eq_some_iff.mp atWire).1
    have coin := List.getElem?_eq_getElem present
    have both : (tx.supported.inputs.zip coins)[k]? = some (wire, coins[k]) :=
      List.getElem?_zip_eq_some.mpr ⟨atWire, coin⟩
    rw [coin, both]
    rfl

private theorem coinbase_counts (tx : TxView) (coins : List Output) :
    (Sigops.transaction tx.bytes 0 tx.supported coins).additional = 0 := by
  unfold Sigops.TransactionCount.additional Sigops.transaction
  have zero : ((tx.supported.inputs.mapIdx fun _ wire =>
    (⟨wire.scriptSig, Zcash.Pools.Transparent.Script.count .legacy (wire.scriptSig.extract tx.bytes), none⟩ :
      Sigops.InputCount)).map Sigops.InputCount.additional) = List.replicate tx.supported.inputs.length 0 := by
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_map, List.getElem?_mapIdx]
    cases atWire : tx.supported.inputs[k]? with
    | none =>
      have absent := List.getElem?_eq_none_iff.mp atWire
      exact (List.getElem?_eq_none_iff.mpr (by simpa using absent)).symm
    | some wire =>
      have present := (List.getElem?_eq_some_iff.mp atWire).1
      rw [List.getElem?_eq_getElem (by simpa using present)]
      simp [Sigops.InputCount.additional]
  simp [zero]

/-- Equality with the independent original-field sigop plan for this
transaction. In particular legacy ScriptSig/ScriptPubKey counts are not added
again when combining this receipt with the header receipt. -/
theorem Source.sigops_transaction (source : Source scope job w) :
    ∃ tx coins, Site scope job tx coins ∧
      w.receipt.sigops = (Sigops.transaction tx.bytes job.txIndex tx.supported coins).additional := by
  obtain ⟨tx, coins, rows, site, _, inventory⟩ := source
  refine ⟨tx, coins, site, ?_⟩
  rw [Witness.receipt_sigops, inventory.zip_count]
  by_cases coinbase : job.txIndex = 0
  · simp [ScriptExecution.spends, coinbase, coinbase_counts]
  · have aligned := inventory.aligned.1
    simp only [ScriptExecution.spends, ite_eq_right coinbase] at aligned ⊢
    exact (ordinary_counts tx job.txIndex coins coinbase aligned).symm

theorem Source.sigops_plan (source : Source scope job w)
    (prepared : MixedBlockValidation.PreparedSource sha projectionHash state cursor receivedAt scope)
    (built : Sigops.fromOriginal scope.commitments.projection scope.prepared = some plan) :
    ∃ row, plan.transactions[job.txIndex]? = some row ∧ row.index = job.txIndex ∧
      row.previous = job.previousOutputs ∧ w.receipt.sigops = row.additional := by
  obtain ⟨tx, coins, site, exactCount⟩ := source.sigops_transaction
  have location : (scope.commitments.projection.view.transactions.zip
      scope.prepared.scriptContexts)[job.txIndex]? = some (tx.supported, coins) :=
    List.getElem?_zip_eq_some.mpr ⟨site.occurrence, site.coinsAt⟩
  have bytes := (site.wire prepared).2
  unfold Sigops.fromOriginal Sigops.build at built
  split at built <;> try contradiction
  dsimp only at built
  split at built <;> try contradiction
  cases built
  refine ⟨Sigops.transaction scope.commitments.projection.view.cursor.bytes job.txIndex tx.supported coins,
    ?_, rfl, site.previous.symm, ?_⟩
  · simp only [List.getElem?_mapIdx, location, Option.map_some]
  · simpa only [bytes] using exactCount

open Zcash.Primitives.Blake2b256.Batch (Request Reply Truthful)

private theorem messageM_eq
    (exchange : List Request → List Reply) (truth : ∀ req, Truthful blake req (exchange req))
    (job txIndex : Nat) (tx : TxView) (previous : List Output) (i ordinal : Nat) (trial : VM.Trial) :
    ScriptDigest.messageM (m := Id) exchange job txIndex tx previous i ordinal trial =
      ScriptDigest.message blake tx previous i trial := by
  cases built : ScriptDigest.plan tx previous i trial with
  | error e => simp [ScriptDigest.messageM, ScriptDigest.message, built, bind, Except.bind] <;> rfl
  | ok plan =>
    cases plan with
    | sprout bytes => simp [ScriptDigest.messageM, ScriptDigest.message, built, bind, Except.bind, pure, Except.pure]
    | modern node =>
      rw [ScriptDigest.messageM_modern_complete blake exchange truth _ _ _ _ _ _ _ built]
      simp [ScriptDigest.message, built, bind, Except.bind, pure, Except.pure]
    | zip view ctx =>
      have staged := Zcash.Transaction.SignatureDigest.ScriptZip.digestM_eq blake exchange truth
        job txIndex (ScriptDigest.signingRequest i ordinal) view ctx
      cases digested : Zcash.Transaction.SignatureDigest.ScriptZip.digest blake view ctx <;>
        simp [ScriptDigest.messageM, staged, ScriptDigest.message, built, digested, bind, Except.bind,
          pure, Except.pure, Except.map, Except.mapError]

private theorem checkFromM_eq
    (exchange : List Request → List Reply) (truth : ∀ req, Truthful blake req (exchange req))
    (job txIndex : Nat) (tx : TxView) (previous : List Output) (i : Nat) (events : List VM.Event) :
    ∀ ordinal signing, ScriptDigest.checkFromM (m := Id) exchange job txIndex tx previous i ordinal events signing =
      ScriptDigest.check blake tx previous i events signing := by
  induction events with
  | nil => intro ordinal signing; cases signing <;> rfl
  | cons event rest ih =>
    intro ordinal signing
    cases event with
    | attempt | hash => exact ih _ _
    | verify trial digest result =>
      have staged := messageM_eq exchange truth job txIndex tx previous i ordinal trial
      cases computed : ScriptDigest.message blake tx previous i trial with
      | error => simp [ScriptDigest.checkFromM, ScriptDigest.check, staged, computed, bind, Except.bind] <;> rfl
      | ok d =>
        cases consumed : ScriptDigest.consume trial digest signing d <;>
          simp [ScriptDigest.checkFromM, ScriptDigest.check, staged, computed, consumed, ih, bind, Except.bind] <;> rfl

theorem messagesM_eq
    (exchange : List Request → List Reply) (truth : ∀ req, Truthful blake req (exchange req))
    (job : Nat) (work : List ScriptExecution.Work) :
    ScriptExecution.messagesM (m := Id) exchange job work = ScriptExecution.messages blake work := by
  induction work with
  | nil => rfl
  | cons w rest ih =>
    have staged := checkFromM_eq exchange truth job w.job.txIndex w.tx w.job.previousOutputs w.input
      w.events 0 w.signing
    cases checked : ScriptDigest.check blake w.tx w.job.previousOutputs w.input w.events w.signing <;>
      simp [ScriptExecution.messagesM, ScriptExecution.messages, ScriptDigest.checkM, staged, checked,
        ih, bind, Except.bind, Except.mapError] <;> rfl

/-- A newly computed truthful exchange at signing coordinates is sufficient
for the staged consumer. No replay of a native Script signing capture is
required for these rows. -/
theorem Source.checkM (source : Source scope job w)
    (exchange : List Request → List Reply) (truth : ∀ req, Truthful blake req (exchange req))
    (generation : Nat) :
    ScriptExecution.checkM (m := Id) exchange generation scope.commitments.projection scope.prepared
      [w.receipt] = .ok () := by
  obtain ⟨tx, inspected, checked⟩ := source.inspect
  simp [ScriptExecution.checkM, ScriptExecution.collect, inspected, messagesM_eq exchange truth,
    checked, bind, Except.bind, pure, Except.pure]

private theorem inputs_script_error {tx job i wires coins es ss txIndex cause row}
    (ran : inputs tx job i wires coins es ss = .error (.script txIndex cause row)) :
    ∃ k wire coin, wires[k]? = some wire ∧ coins[k]? = some coin ∧ row.index = i + k ∧
      txIndex = job.txIndex ∧
      Trace tx job.previousOutputs row.index (ScriptExecution.program tx row.index wire coin)
        row.events row.signing (.error cause) ∧
      ∃ earlierRows count, Inputs tx job i (wires.take k) (coins.take k) earlierRows count := by
  induction wires generalizing i coins es ss with
  | nil => cases coins <;> simp [inputs] at ran
  | cons wire wires ih =>
    cases coins with
    | nil => simp [inputs] at ran
    | cons coin coins =>
      simp only [inputs] at ran
      cases driven : drive tx job.previousOutputs i
          (VM.execute (ScriptExecution.context tx i wire) (wire.scriptSig.extract tx.bytes) coin.scriptPubKey) [] [] with
      | error e => simp [driven] at ran
      | ok x =>
        obtain ⟨events, signing, verdict⟩ := x
        obtain ⟨tail, hashes, he, hs, trace⟩ := drive_sound driven
        simp only [List.reverse_nil, List.nil_append] at he hs
        subst events signing
        cases verdict with
        | error c =>
          simp only [driven, Except.error.injEq, Error.script.injEq] at ran
          obtain ⟨rfl, rfl, rfl⟩ := ran
          exact ⟨0, wire, coin, rfl, rfl, by simp, rfl, trace, [], 0, .nil⟩
        | ok u =>
          cases u
          simp only [driven] at ran
          obtain ⟨k, w, c, atWire, atCoin, index, same, rejected, rows, count, earlier⟩ := ih ran
          exact ⟨k + 1, w, c, atWire, atCoin, by omega, same, rejected, _, _, .next trace earlier⟩

/-- A semantic rejection is the first failing original input, not a local
signing/planning error. The input's negative trials are preserved. -/
theorem produce_script_error {scope job txIndex cause row}
    (prepared : MixedBlockValidation.PreparedSource sha projectionHash state cursor receivedAt scope)
    (ran : produce scope job = .error (.script txIndex cause row)) :
    ∃ tx coins wire coin, Site scope job tx coins ∧ txIndex = job.txIndex ∧
      ScriptExecution.FailedInputSource blake primitives tx job.previousOutputs row.index wire coin row.events cause ∧
      ∃ earlierRows count, Inputs tx job 0 ((ScriptExecution.spends tx job.txIndex).take row.index)
        (coins.take row.index) earlierRows count := by
  unfold produce at ran
  cases selected : ScriptExecution.selected scope.commitments.projection scope.prepared job with
  | none => simp [selected] at ran
  | some tx =>
    by_cases allowed : ScriptExecution.admitted scope.prepared tx = true
    · cases atCoins : scope.prepared.scriptContexts[job.txIndex]? with
      | none => simp [selected, allowed, atCoins] at ran
      | some coins =>
        by_cases original : job = originalJob scope job.txIndex coins
        · cases ready : inputs tx job 0 (ScriptExecution.spends tx job.txIndex) coins [] 0 with
          | ok pair =>
            simp [selected, allowed, atCoins, not_not_intro original, ready, bind, Except.bind,
              pure, Except.pure] at ran
          | error e =>
            have exactError : e = .script txIndex cause row := by
              simpa [selected, allowed, atCoins, not_not_intro original, ready, bind, Except.bind] using ran
            subst e
            have site : Site scope job tx coins := ⟨selected, allowed, atCoins, original⟩
            obtain ⟨k, wire, coin, atWire, atCoin, index, same, trace, earlierRows, count, before⟩ :=
              inputs_script_error ready
            simp only [Nat.zero_add] at index
            subst k
            have selectedInput : tx.supported.inputs[row.index]? = some wire := by
              by_cases zero : job.txIndex = 0
              · simp [ScriptExecution.spends, zero] at atWire
              · simpa [ScriptExecution.spends, zero] using atWire
            exact ⟨tx, coins, wire, coin, site, same,
              ⟨selectedInput, by simpa only [site.previous] using atCoin, trace.evaluation, trace.eventsTruth,
                fun _ _ _ mem => ScriptDigest.check_sound (site.wire prepared).1 trace.messages trace.signingTruth mem⟩,
              earlierRows, count, before⟩
        · simp [selected, allowed, atCoins, original] at ran
    · cases denied : ScriptExecution.admitted scope.prepared tx with
      | false => simp [selected, denied] at ran
      | true => exact (allowed denied).elim

end Zcash.Validation.Historical.LocalScript
