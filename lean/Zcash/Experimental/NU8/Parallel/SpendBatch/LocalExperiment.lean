module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.LocalEquation
public import Zcash.Experimental.NU8.Parallel.SpendBatch.Composition
import Zcash.Encoding.Fields.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

open Zcash.Encoding.Fields (byteAt byteValue byteAt_append_prefix littleEndianValue littleEndianValue_succ)

/-- Read exactly two little-endian `u64`s per slot, low word first. Cache the
    decoded coefficients: screening and the equation reuse each slot. -/
def localDraws (bytes : ByteArray) (n : Nat) (_extent : 16 * n = bytes.size) : Draws coefficientSpace n :=
  let values := Vector.ofFn fun i : Fin n =>
    coefficientOfWords (littleEndianValue bytes (16 * i.val) 8).toUInt64
      (littleEndianValue bytes (16 * i.val + 8) 8).toUInt64
  values.get

theorem localDraws_slot (bytes : ByteArray) (n : Nat) (extent : 16 * n = bytes.size) (i : Fin n) :
    localDraws bytes n extent i =
      coefficientOfWords (littleEndianValue bytes (16 * i.val) 8).toUInt64
        (littleEndianValue bytes (16 * i.val + 8) 8).toUInt64 := by
  change (Vector.ofFn fun j : Fin n =>
    coefficientOfWords (littleEndianValue bytes (16 * j.val) 8).toUInt64
      (littleEndianValue bytes (16 * j.val + 8) 8).toUInt64)[i.val]'i.isLt = _
  rw [Vector.getElem_ofFn]

theorem localDraws_eq_byteDraws (bytes : ByteArray) (n : Nat) (extent : 16 * n = bytes.size) :
    localDraws bytes n extent = byteDrawsEquiv n (fun j => allocationBytes bytes (16 * j.val) 16
      (by have := j.isLt; omega)) := by
  funext i
  exact (localDraws_slot bytes n extent i).trans (allocation_slot_eq_worker_words bytes n extent i).symm

private theorem littleEndian_append_prefix (past fresh : ByteArray) (start width : Nat)
    (within : start + width ≤ past.size) :
    littleEndianValue (past ++ fresh) start width = littleEndianValue past start width := by
  induction width generalizing start with
  | zero => rfl
  | succ width ih =>
    rw [littleEndianValue_succ, littleEndianValue_succ, ih (start + 1) (by omega)]
    unfold byteValue
    rw [byteAt_append_prefix _ _ _ (by omega)]

private theorem littleEndian_append_suffix (past fresh : ByteArray) (start width : Nat)
    (within : start + width ≤ fresh.size) :
    littleEndianValue (past ++ fresh) (past.size + start) width =
      littleEndianValue fresh start width := by
  induction width generalizing start with
  | zero => rfl
  | succ width ih =>
    rw [littleEndianValue_succ, littleEndianValue_succ, Nat.add_assoc, ih (start + 1) (by omega)]
    unfold byteValue byteAt
    have inFresh : start < fresh.size := by omega
    have inAll : past.size + start < (past ++ fresh).size := by
      rw [ByteArray.size_append]
      omega
    rw [getElem?_pos (past ++ fresh) (past.size + start) inAll, getElem?_pos fresh start inFresh,
      ByteArray.getElem_append_right (hle := Nat.le_add_right _ _)]
    simp

/-- Retaining the exact allocation bytes at a completed chunk preserves the
    accepted draw history in order, even after a malformed suffix. -/
theorem localDraws_append (past fresh : ByteArray) (h n : Nat)
    (pastExtent : 16 * h = past.size) (freshExtent : 16 * n = fresh.size)
    (extent : 16 * (h + n) = (past ++ fresh).size) :
    localDraws (past ++ fresh) (h + n) extent =
      Fin.addCases (localDraws past h pastExtent) (localDraws fresh n freshExtent) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.addCases_left, localDraws_slot, localDraws_slot, Fin.val_castAdd]
    have bound := j.isLt
    rw [littleEndian_append_prefix _ _ _ _ (by omega), littleEndian_append_prefix _ _ _ _ (by omega)]
  · rw [Fin.addCases_right, localDraws_slot, localDraws_slot, Fin.val_natAdd]
    have bound := j.isLt
    rw [show 16 * (h + j.val) = past.size + 16 * j.val by omega, Nat.add_assoc,
      littleEndian_append_suffix _ _ _ _ (by omega), littleEndian_append_suffix _ _ _ _ (by omega)]

/-- Zero and repetitions in this allocation, including repetitions of any
    accepted draw in the same group's history, abort without resampling. -/
def screenAllocation (prior : Draws coefficientSpace h) (x : Draws coefficientSpace n) : Bool :=
  decide (∀ j : Fin n, ((x j).val ≠ 0 ∧ ∀ i : Fin h, x j ≠ prior i) ∧
    ∀ k : Fin n, x j = x k → j = k)

theorem screenAllocation_iff {prior : Draws coefficientSpace h} {x : Draws coefficientSpace n} :
    screenAllocation prior x = true ↔ Admitted prior x := by
  simp only [screenAllocation, decide_eq_true_eq, Admitted, Allowed, Function.Injective, forall_and]

/-- Check the history against an independently known slot count. -/
def decodeLocalHistoryFor (bytes : ByteArray) (n : Nat) : Option DrawHistory :=
  if extent : 16 * n = bytes.size then
    let values := localDraws bytes n extent
    if pass : screenAllocation DrawHistory.empty.values values = true then
      some ⟨n, values, ⟨fun i => (screenAllocation_iff.mp pass).1 i |>.1,
        (screenAllocation_iff.mp pass).2⟩⟩
    else none
  else none

/-- Recover exactly the accepted-history slots supplied by the dispatcher.
    No history from another group is implied by passing these byte checks. -/
def decodeLocalHistory (bytes : ByteArray) : Option DrawHistory :=
  decodeLocalHistoryFor bytes (bytes.size / 16)

theorem decodeLocalHistory_eq_some (bytes : ByteArray) (prior : DrawHistory)
    (extent : 16 * prior.size = bytes.size) (encoded : localDraws bytes prior.size extent = prior.values) :
    decodeLocalHistory bytes = some prior := by
  have n : bytes.size / 16 = prior.size := by omega
  have screened : screenAllocation DrawHistory.empty.values prior.values = true :=
    screenAllocation_iff.mpr ⟨fun i => ⟨prior.admissible.1 i, fun j => j.elim0⟩, prior.admissible.2⟩
  unfold decodeLocalHistory
  rw [n]
  simp only [decodeLocalHistoryFor, dite_eq_left extent, encoded, dite_eq_left screened]

/-- The core does not ask for draws or treat an operational abort as an
    invalid signature. The supplied count is the encoding-valid prefix. -/
def evaluateLocalCore (xs : List Member) (n : Nat) (prior : DrawHistory)
    (x : Draws coefficientSpace n) (op : Operations) : SamplerReply :=
  match op.provider with
  | .unavailable => ⟨.error .unavailable, none⟩
  | .transport => ⟨.error .transport, none⟩
  | .available | .fillFailure =>
    if op.provider = .fillFailure ∧ n ≠ 0 then ⟨.error .fillFailure, some 0⟩
    else if !screenAllocation prior.values x then ⟨.error .drawCheck, some (16 * n)⟩
    else match op.consumption with
      | .exact =>
        let verdict := if full : n = xs.length then
          localEquation xs (fun j => x (Fin.cast full.symm j)) else false
        ⟨.ok verdict, some (16 * n)⟩
      | .underread => ⟨.error .underread, some (16 * n)⟩
      | .overread => ⟨.error .overread, none⟩
      | .wrongCall => ⟨.error .wrongCall, none⟩

def Opportunity.evaluateLocal (s : Opportunity) (x : s.Raw) (op : Operations) : SamplerReply :=
  evaluateLocalCore s.members s.drawCount s.prior x op

theorem Opportunity.evaluateLocal_eq_evaluate (s : Opportunity) (x : s.Raw) (op : Operations) :
    s.evaluateLocal x op = s.evaluate x op := by
  classical
  have screen : screenAllocation s.prior.values x = decide (Admitted s.prior.values x) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, screenAllocation_iff]
  have exactVerdict : (if full : s.drawCount = s.members.length then
      localEquation s.members (fun j => x (Fin.cast full.symm j)) else false) =
        decide (s.idealEquation x) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    by_cases full : s.drawCount = s.members.length <;>
      simp [full, Opportunity.idealEquation, localEquation_iff]
  rcases op with ⟨provider, consumption⟩
  cases provider <;> cases consumption <;>
    by_cases admitted : Admitted s.prior.values x <;>
    simp [Opportunity.evaluateLocal, evaluateLocalCore, Opportunity.evaluate, screen, admitted, exactVerdict]

theorem Opportunity.evaluateLocal_matches (s : Opportunity) (x : s.Raw) (op : Operations) :
    (⟨x, op, s.evaluateLocal x op, s.site⟩ : NativeSample s).Matches :=
  ⟨rfl, s.evaluateLocal_eq_evaluate x op⟩

def Opportunity.rawOfAllocation (s : Opportunity) (bytes : ByteArray)
    (extent : 16 * s.drawCount = bytes.size) : s.Raw := localDraws bytes s.drawCount extent

theorem Opportunity.rawOfAllocation_eq_byteDraws (s : Opportunity) (bytes : ByteArray)
    (extent : 16 * s.drawCount = bytes.size) :
    s.rawOfAllocation bytes extent = byteDrawsEquiv s.drawCount
      (fun j => allocationBytes bytes (16 * j.val) 16 (by have := j.isLt; omega)) :=
  localDraws_eq_byteDraws bytes s.drawCount extent

/-- The byte adapter used by the local worker. A wrong extent is an adapter
    refusal, not a result of the exact-size experiment. -/
def evaluateLocalAllocation (xs : List Member) (prior : DrawHistory) (bytes : ByteArray)
    (op : Operations) : Option SamplerReply :=
  let n := encodingPrefixLength xs
  if extent : 16 * n = bytes.size then
    some (evaluateLocalCore xs n prior (localDraws bytes n extent) op)
  else none

def Opportunity.evaluateLocalBytes (s : Opportunity) (bytes : ByteArray) (op : Operations) :
    Option SamplerReply := evaluateLocalAllocation s.members s.prior bytes op

theorem Opportunity.evaluateLocalBytes_matches (s : Opportunity) (bytes : ByteArray)
    (extent : 16 * s.drawCount = bytes.size) (op : Operations) :
    s.evaluateLocalBytes bytes op = some (s.evaluate (s.rawOfAllocation bytes extent) op) := by
  rw [← s.evaluateLocal_eq_evaluate]
  unfold Opportunity.evaluateLocalBytes evaluateLocalAllocation Opportunity.evaluateLocal
    Opportunity.rawOfAllocation
  change (if h : 16 * s.drawCount = bytes.size then _ else none) = _
  rw [dite_eq_left extent]
  rfl

/-- Recover the same sampler reply from the worker's separated history and
    fresh-byte inputs, for the exact ordered members of the issued site. -/
theorem Opportunity.evaluateLocalWire_matches (s : Opportunity) (history bytes : ByteArray)
    (historyMatch : decodeLocalHistory history = some s.prior)
    (extent : 16 * s.drawCount = bytes.size) (op : Operations) :
    (decodeLocalHistory history >>= fun prior =>
      evaluateLocalAllocation s.members prior bytes op) =
      some (s.evaluate (s.rawOfAllocation bytes extent) op) := by
  rw [historyMatch]
  exact s.evaluateLocalBytes_matches bytes extent op

/-- On a completion of either sign, appending the same bytes gives the history
    for the next chunk. Operational aborts carry no such continuation. -/
theorem Opportunity.appendCompletedLocalHistory (s : Opportunity) (history bytes : ByteArray)
    (historyExtent : 16 * s.prior.size = history.size)
    (historyDraws : localDraws history s.prior.size historyExtent = s.prior.values)
    (extent : 16 * s.drawCount = bytes.size) (op : Operations) {b : Bool}
    (done : (s.evaluateLocal (s.rawOfAllocation bytes extent) op).verdict = .ok b) :
    ∃ admit : Admitted s.prior.values (s.rawOfAllocation bytes extent),
      decodeLocalHistory (history ++ bytes) =
        some (s.prior.append (s.rawOfAllocation bytes extent) admit) := by
  rw [s.evaluateLocal_eq_evaluate] at done
  refine ⟨(s.completed done).1, decodeLocalHistory_eq_some _ _
    (by simp only [DrawHistory.append, ByteArray.size_append]; omega) ?_⟩
  simp only [DrawHistory.append]
  refine (localDraws_append history bytes s.prior.size s.drawCount historyExtent extent _).trans ?_
  rw [historyDraws]
  rfl

end Zcash.Experimental.NU8.Parallel.SpendBatch
