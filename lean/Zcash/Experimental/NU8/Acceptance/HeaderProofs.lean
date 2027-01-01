module

public import Zcash.Experimental.NU8.Acceptance.Header
public import Zcash.Validation.Historical.AdmissionProofs
public import Zcash.Header.CompactProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Header
open Zcash.Validation.Historical
open Zcash.Validation.Historical.BlockProjection
open Zcash.Header.Compact

private theorem require_success' {ε : Type} (condition : Bool) (reason : ε) :
    require condition reason = .ok () ↔ condition = true := by
  cases condition <;> simp [require]

private theorem require_bind_success' {ε α : Type} (condition : Bool) (reason : ε)
    (next : Except ε α) (result : α) :
    (require condition reason >>= fun _ => next) = .ok result ↔ condition = true ∧ next = .ok result := by
  cases condition <;> simp [require, bind, Except.bind]

private theorem permanent_context (state : Zcash.Validation.Historical.State)
    (block : Zcash.Primitives.Historical.Block)
    (now : Nat) :
    headerChecks state block now = .ok () ↔
      headerChecks state block block.time = .ok () ∧
        SourceLocalFuture block.time now state.profile.consensus.exceptions.localFutureSeconds := by
  simp only [headerChecks, require_bind_success', require_success', SourceLocalFuture]
  simp [Nat.le_add_right, and_assoc, and_left_comm, and_comm]

theorem checkM_id (exchange : Request → Id Reply) (q : Scope) (block : Block.Result) :
    checkM exchange q block = check q block (exchange (request q block)) := by
  cases h : prepare q block <;> simp [check, checkM, h]

theorem check_sound (equihash : Request → Prop) (q : Scope) (block : Block.Result)
    (reply : Reply) (record : HeaderRecord)
    (faithful : ∀ owner, reply = .result owner true → equihash owner)
    (accepted : check q block reply = .ok record) :
    Source equihash q block record := by
  by_cases params : (q.before.profile.consensus.pow.equihashN = 48 ∧
      q.before.profile.consensus.pow.equihashK = 5 ∧ block.view.header.solution.length = 36) ∨
      (q.before.profile.consensus.pow.equihashN = 200 ∧
      q.before.profile.consensus.pow.equihashK = 9 ∧ block.view.header.solution.length = 1344)
  · simp only [check, checkM, prepare, params, not_true_eq_false, ↓reduceIte, bind, pure] at accepted
    cases ctx : headerChecks q.before.asState (projected block) (projected block).time with
    | error e =>
      cases e with
      | rejected stage cause => cases cause <;> simp [ctx] at accepted
      | localFuture | unsupported => simp [ctx] at accepted
    | ok valid =>
      cases valid
      simp only [ctx] at accepted
      cases targetEq : decodeCompact block.view.header.nBits.toNat with
      | none => simp [targetEq] at accepted
      | some target =>
        simp only [targetEq] at accepted
        by_cases limits : target > q.before.profile.consensus.pow.powLimit ∨ block.headerId.value > target
        · simp [limits] at accepted
        · simp only [limits, ↓reduceIte] at accepted
          cases workEq : Zcash.Header.Compact.workFor block.view.header.nBits.toNat with
          | none => simp [workEq] at accepted
          | some work =>
            by_cases eligible : Eligible q block
            · simp only [workEq, show (projected block).time ≤ q.receivedAt +
                q.before.profile.consensus.exceptions.localFutureSeconds from eligible,
                ↓reduceIte, complete] at accepted
              cases reply with
              | unavailable reason | operational reason => simp at accepted
              | result owner valid =>
                by_cases ownerEq : owner = request q block
                · subst owner
                  cases valid with
                  | false => simp at accepted
                  | true =>
                    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.true_eq_false,
                      Except.ok.injEq] at accepted
                    subst record
                    have context := (permanent_context _ _ _).mpr ⟨ctx, eligible⟩
                    refine ⟨headerChecks_success_source _ _ _ context, params, ?_, ?_, rfl, rfl, rfl, ?_⟩
                    · exact ⟨target, targetEq, Nat.le_of_not_gt (fun h => limits (Or.inl h)),
                        Nat.le_of_not_gt (fun h => limits (Or.inr h))⟩
                    · exact faithful _ rfl
                    · exact (Zcash.Header.Compact.workFor_eq_some_iff _ _).mp workEq
                · simp [ownerEq] at accepted
            · have notLocal : ¬ ((projected block).time ≤ q.receivedAt +
                  q.before.profile.consensus.exceptions.localFutureSeconds) := eligible
              simp [workEq, notLocal] at accepted
  · simp only [check, checkM, prepare, params, not_false_eq_true, ↓reduceIte, bind, pure] at accepted
    split at accepted
    · contradiction
    · rename_i h
      split at h <;> contradiction

/-- The caller must bring the original-block framing and digest certificate
from block preparation; neither a supplied result nor an Equihash receipt
authenticates its own source. -/
theorem check_sound_bound (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (equihash : Request → Prop)
    (q : Scope) (block : Block.Result) (reply : Reply) (record : HeaderRecord)
    (original : Block.Commitments sha blake q.input.cursor block)
    (faithful : ∀ owner, reply = .result owner true → equihash owner)
    (accepted : check q block reply = .ok record) :
    Block.Commitments sha blake q.input.cursor block ∧ Source equihash q block record :=
  ⟨original, check_sound equihash q block reply record faithful accepted⟩

/-- The existing success-oriented source entails the independently stated
permanent conditions and the separate local-time eligibility condition. -/
theorem Source.admissible (equihash : Request → Prop) (q : Scope) (block : Block.Result)
    (record : HeaderRecord) (source : Source equihash q block record) :
    Admissible equihash q block record ∧ Eligible q block := by
  rcases source with ⟨⟨parent, version, median, medianSource, window, mtp, localTime,
      ⟨canonicalTarget, canonicalDecoded, encoded⟩, difficulty⟩,
    params, ⟨target, decoded, limit, pow⟩, valid, hashEq, timeEq, bitsEq, work⟩
  change decodeCompact block.view.header.nBits.toNat = some canonicalTarget at canonicalDecoded
  change encodeCompact canonicalTarget = some block.view.header.nBits.toNat at encoded
  have same : canonicalTarget = target := by
    rw [decoded] at canonicalDecoded
    exact (Option.some.inj canonicalDecoded).symm
  subst canonicalTarget
  refine ⟨?_, localTime⟩
  exact ⟨parent, version, ⟨median, medianSource, window.1, window.2, mtp⟩, params,
    ⟨target, (decodeCompact_eq_some_iff _ _).mp decoded, encoded, limit, pow⟩,
    difficulty, valid, hashEq, timeEq, bitsEq, work⟩

theorem Eligible.mono (q : Scope) (block : Block.Result) (later : Nat)
    (eligible : Eligible q block) (order : q.receivedAt ≤ later) :
    Eligible { q with receivedAt := later } block :=
  localFuture_mono _ _ _ _ eligible order

/-- Constructive progress for a qualified header and a truthful associated reply. -/
theorem check_progress (q : Scope) (block : Block.Result) (target work : Nat)
    (params : (q.before.profile.consensus.pow.equihashN = 48 ∧
      q.before.profile.consensus.pow.equihashK = 5 ∧ block.view.header.solution.length = 36) ∨
      (q.before.profile.consensus.pow.equihashN = 200 ∧
      q.before.profile.consensus.pow.equihashK = 9 ∧ block.view.header.solution.length = 1344))
    (context : headerChecks q.before.asState (projected block) q.receivedAt = .ok ())
    (decoded : decodeCompact block.view.header.nBits.toNat = some target)
    (limit : target ≤ q.before.profile.consensus.pow.powLimit)
    (pow : block.headerId.value ≤ target)
    (workEq : Zcash.Header.Compact.workFor block.view.header.nBits.toNat = some work) :
    check q block (.result (request q block) true) =
      .ok ⟨block.headerId, block.view.header.time.toNat, block.view.header.nBits.toNat, work⟩ := by
  obtain ⟨permanent, eligible⟩ := (permanent_context _ _ _).mp context
  change (projected block).time ≤ q.receivedAt + q.before.profile.consensus.exceptions.localFutureSeconds at eligible
  simp [check, checkM, prepare, complete, params, permanent, decoded, Nat.not_lt_of_ge limit,
    Nat.not_lt_of_ge pow, workEq, eligible, bind, pure]

/-- A deferred preparation can only originate at the historical local-clock
guard, not from an arbitrary contextual or primitive failure. -/
theorem prepare_deferred_only_local (q : Scope) (block : Block.Result)
    (deferred : prepare q block = .error .timeDeferred) :
    headerChecks q.before.asState (projected block) q.receivedAt = .error .localFuture := by
  have permanent : headerChecks q.before.asState (projected block)
      (projected block).time = .ok () := by
    simp only [prepare] at deferred
    repeat' split at deferred <;> simp_all
  have early : ¬ Eligible q block := by
    intro eligible
    have localOk : (projected block).time ≤ q.receivedAt +
        q.before.profile.consensus.exceptions.localFutureSeconds := eligible
    simp only [prepare, permanent] at deferred
    cases decoded : decodeCompact block.view.header.nBits.toNat with
    | none =>
      simp [decoded] at deferred
      split at deferred <;> try simp_all
      all_goals split at deferred <;> simp_all
    | some target =>
      cases worked : Zcash.Header.Compact.workFor block.view.header.nBits.toNat with
      | none =>
        simp [decoded, worked] at deferred
        split at deferred <;> try simp_all
        all_goals split at deferred <;> simp_all
      | some work =>
        simp [decoded, worked, localOk] at deferred
        split at deferred <;> try simp_all
        all_goals split at deferred <;> simp_all
  have source := headerChecks_success_source _ _ _ permanent
  rcases source with ⟨parent, version, median, medianSource, window, mtp, _⟩
  have medianEq := Zcash.Header.Historical.sourceMedian_unique medianSource
    (Zcash.Header.Historical.medianTimePast_source _)
  subst median
  exact (headerChecks_localFuture_iff _ _ _ parent version window mtp).mpr early

/-- Deferral certifies all cheap permanent checks, but not Equihash or any
transaction-level check. Historical checking at the candidate time makes its
local-clock guard trivially true without changing historical branch order. -/
theorem prepare_deferred_cheap (q : Scope) (block : Block.Result)
    (deferred : prepare q block = .error .timeDeferred) :
    ((q.before.profile.consensus.pow.equihashN = 48 ∧
      q.before.profile.consensus.pow.equihashK = 5 ∧ block.view.header.solution.length = 36) ∨
     (q.before.profile.consensus.pow.equihashN = 200 ∧
      q.before.profile.consensus.pow.equihashK = 9 ∧ block.view.header.solution.length = 1344)) ∧
    headerChecks q.before.asState (projected block) (projected block).time = .ok () ∧
    (∃ target work, decodeCompact block.view.header.nBits.toNat = some target ∧
      target ≤ q.before.profile.consensus.pow.powLimit ∧ block.headerId.value ≤ target ∧
      Zcash.Header.Compact.workFor block.view.header.nBits.toNat = some work) ∧
    ¬ Eligible q block := by
  by_cases params : (q.before.profile.consensus.pow.equihashN = 48 ∧
      q.before.profile.consensus.pow.equihashK = 5 ∧ block.view.header.solution.length = 36) ∨
      (q.before.profile.consensus.pow.equihashN = 200 ∧
      q.before.profile.consensus.pow.equihashK = 9 ∧ block.view.header.solution.length = 1344)
  · simp only [prepare, params, not_true_eq_false, ↓reduceIte] at deferred
    cases ctx : headerChecks q.before.asState (projected block) (projected block).time with
    | error e =>
      cases e with
      | rejected stage cause => cases cause <;> simp [ctx] at deferred
      | localFuture | unsupported => simp [ctx] at deferred
    | ok valid =>
      cases valid
      cases decoded : decodeCompact block.view.header.nBits.toNat with
      | none => simp [ctx, decoded] at deferred
      | some target =>
        by_cases limits : target > q.before.profile.consensus.pow.powLimit ∨ block.headerId.value > target
        · simp [ctx, decoded, limits] at deferred
        · cases worked : Zcash.Header.Compact.workFor block.view.header.nBits.toNat with
          | none => simp [ctx, decoded, limits, worked] at deferred
          | some work =>
            have early : ¬ Eligible q block := by
              intro eligible
              have localOk : (projected block).time ≤ q.receivedAt +
                  q.before.profile.consensus.exceptions.localFutureSeconds := eligible
              simp [ctx, decoded, limits, worked, localOk] at deferred
            exact ⟨params, rfl, ⟨target, work, rfl, Nat.le_of_not_gt (fun h => limits (Or.inl h)),
              Nat.le_of_not_gt (fun h => limits (Or.inr h)), rfl⟩, early⟩
  · simp only [prepare, params, not_false_eq_true, ↓reduceIte] at deferred
    split at deferred <;> simp_all

/-- Every cheap preparation failure returns before the Equihash exchange. -/
theorem checkM_prepare_error [Monad m] (q : Scope) (block : Block.Result)
    (exchange : Request → m Reply) (reason : Failure)
    (failed : prepare q block = .error reason) :
    checkM exchange q block = pure (.error reason) := by
  simp [checkM, failed]

/-- No Equihash dispatch occurs for any deferred preparation, independent of
the primitive interpretation or whether the candidate is otherwise valid. -/
theorem checkM_deferred_no_dispatch [Monad m] (q : Scope) (block : Block.Result)
    (exchange : Request → m Reply) (deferred : prepare q block = .error .timeDeferred) :
    checkM exchange q block = pure (.error .timeDeferred) := by
  simp [checkM, deferred]

/-- A bad median-time or representability window remains a permanent refusal,
even when the local clock is too early. -/
theorem invalid_time_rejected (q : Scope) (block : Block.Result) (reply : Reply)
    (params : (q.before.profile.consensus.pow.equihashN = 48 ∧
      q.before.profile.consensus.pow.equihashK = 5 ∧ block.view.header.solution.length = 36) ∨
      (q.before.profile.consensus.pow.equihashN = 200 ∧
      q.before.profile.consensus.pow.equihashK = 9 ∧ block.view.header.solution.length = 1344))
    (parent : (projected block).parentHash = q.before.asState.tip)
    (version : 4 ≤ (projected block).version)
    (invalid : ¬ ((projected block).time < 2 ^ 32 ∧
      Zcash.Header.Historical.medianTimePast q.before.asState.headers < (projected block).time)) :
    check q block reply = .error (.rejected (.header (.context (.rejected .prepare .headerTime)))) := by
  have invalid' : ¬ ((projected block).time < 4294967296 ∧
      Zcash.Header.Historical.medianTimePast q.before.asState.headers < (projected block).time) := invalid
  simp [check, checkM, prepare, params, headerChecks, require, bind, pure, Except.bind,
    parent, version, invalid']

/-- A locally premature otherwise-admissible header is refused before the
Equihash reply is inspected, rather than marked permanently invalid. -/
theorem Admissible.deferred (equihash : Request → Prop) (q : Scope) (block : Block.Result)
    (record : HeaderRecord) (admissible : Admissible equihash q block record)
    (early : ¬ Eligible q block) (reply : Reply) :
    check q block reply = .error .timeDeferred := by
  open Zcash.Header.Historical in
  rcases admissible with ⟨parent, version, ⟨median, medianSource, window, medianLt, mtp⟩,
    params, ⟨target, targetSource, encoded, limit, pow⟩, difficulty, _, _, _, bitsEq, workSource⟩
  have medianEq : median = medianTimePast q.before.asState.headers :=
    sourceMedian_unique medianSource (medianTimePast_source _)
  subst median
  have decoded := (decodeCompact_eq_some_iff _ _).mpr targetSource
  have canonical : canonicalBits (projected block).nBits = true := by
    apply (canonicalBits_eq_true_iff _).mpr
    exact ⟨target, targetSource, encoded⟩
  have expected : expectedBitsAt q.before.asState.profile.consensus q.before.asState.height
      q.before.asState.headers (projected block).time = some (projected block).nBits :=
    expectedBitsAt_complete _ _ _ _ difficulty
  have ctx : headerChecks q.before.asState (projected block) (projected block).time = .ok () := by
    cases first : q.before.asState.profile.consensus.exceptions.mtpFutureFirstHeight <;>
      simp_all [headerChecks, require, bind, Except.bind]
  have workEq : Zcash.Header.Compact.workFor block.view.header.nBits.toNat = some record.work := by
    apply (workFor_eq_some_iff _ _).mpr
    simpa [bitsEq] using workSource
  have notLocal : ¬ ((projected block).time ≤ q.receivedAt +
      q.before.profile.consensus.exceptions.localFutureSeconds) := early
  simp [check, checkM, prepare, params, ctx, decoded, Nat.not_lt_of_ge limit,
    Nat.not_lt_of_ge pow, workEq, notLocal, pure]

/-- Deferred headers do not invoke the primitive provider. -/
theorem Admissible.checkM_deferred [Monad m] (equihash : Request → Prop)
    (q : Scope) (block : Block.Result) (record : HeaderRecord)
    (admissible : Admissible equihash q block record) (early : ¬ Eligible q block)
    (exchange : Request → m Reply) :
    checkM exchange q block = pure (.error .timeDeferred) := by
  have refused := Admissible.deferred equihash q block record admissible early (.unavailable "")
  change (match prepare q block with
    | .error reason => (Except.error reason : Except Failure HeaderRecord)
    | .ok prepared => complete (request q block) prepared (.unavailable "")) =
      .error .timeDeferred at refused
  cases h : prepare q block with
  | error reason =>
    have reasonEq : reason = .timeDeferred := by simpa [h] using refused
    subst reason
    simp [checkM, h]
  | ok prepared =>
    simp [h, complete] at refused

/-- Source admissibility and local eligibility construct the actual checked record. -/
theorem Admissible.complete (equihash : Request → Prop) (q : Scope) (block : Block.Result)
    (record : HeaderRecord) (admissible : Admissible equihash q block record)
    (eligible : Eligible q block) :
    check q block (.result (request q block) true) = .ok record := by
  open Zcash.Header.Historical in
  rcases admissible with ⟨parent, version, ⟨median, medianSource, window, medianLt, mtp⟩,
    params, ⟨target, targetSource, encoded, limit, pow⟩, difficulty, _, hashEq, timeEq,
    bitsEq, workSource⟩
  have medianEq : median = medianTimePast q.before.asState.headers :=
    sourceMedian_unique medianSource (medianTimePast_source _)
  subst median
  have decoded := (decodeCompact_eq_some_iff _ _).mpr targetSource
  have canonical : canonicalBits (projected block).nBits = true := by
    apply (canonicalBits_eq_true_iff _).mpr
    exact ⟨target, targetSource, encoded⟩
  have expected : expectedBitsAt q.before.asState.profile.consensus q.before.asState.height
      q.before.asState.headers (projected block).time = some (projected block).nBits :=
    expectedBitsAt_complete _ _ _ _ difficulty
  have ctx : headerChecks q.before.asState (projected block) q.receivedAt = .ok () := by
    change SourceLocalFuture (projected block).time q.receivedAt
      q.before.asState.profile.consensus.exceptions.localFutureSeconds at eligible
    cases first : q.before.asState.profile.consensus.exceptions.mtpFutureFirstHeight <;>
      simp_all [headerChecks, require, bind, Except.bind, SourceLocalFuture]
  have workEq : Zcash.Header.Compact.workFor block.view.header.nBits.toNat = some record.work := by
    apply (workFor_eq_some_iff _ _).mpr
    simpa [bitsEq] using workSource
  have progress := check_progress q block target record.work params ctx decoded limit pow workEq
  have recordEq : record = ⟨block.headerId, block.view.header.time.toNat,
      block.view.header.nBits.toNat, record.work⟩ := by
    cases record with
    | mk hash time bits work =>
      cases hashEq
      cases timeEq
      cases bitsEq
      rfl
  rw [← recordEq] at progress
  exact progress

theorem Admissible.deferred_iff (equihash : Request → Prop) (q : Scope)
    (block : Block.Result) (record : HeaderRecord)
    (admissible : Admissible equihash q block record) :
    check q block (.result (request q block) true) = .error .timeDeferred ↔
      ¬ Eligible q block := by
  constructor
  · intro refused eligible
    have accepted := Admissible.complete equihash q block record admissible eligible
    rw [accepted] at refused
    cases refused
  · intro early
    exact Admissible.deferred equihash q block record admissible early _

/-- In the pure model, changing only the check time permits the same header.
The supplied reply is a new ideal response; live generation retirement and
fresh operational request ownership are separate runtime obligations. -/
theorem Admissible.recheck (equihash : Request → Prop) (q : Scope) (block : Block.Result)
    (record : HeaderRecord) (admissible : Admissible equihash q block record)
    (later : Nat) (eligible : Eligible { q with receivedAt := later } block) :
    check { q with receivedAt := later } block
      (.result (request q block) true) = .ok record := by
  apply Admissible.complete equihash
  · simpa [Admissible, request] using admissible
  · exact eligible

theorem work_formula (bits work : Nat) (h : Zcash.Header.Compact.workFor bits = some work) :
    SourceCompactWork bits work :=
  (Zcash.Header.Compact.workFor_eq_some_iff bits work).mp h


end Zcash.Experimental.NU8.Acceptance.Header
