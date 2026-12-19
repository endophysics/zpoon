module

public import Zcash.Experimental.NU8.Block.BatchCommon
public import Zcash.Commitments.HistoryAuthorization.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Block.Batch

open Zcash.Primitives

private theorem id_pure (value : α) : (pure value : Id α) = value := rfl
private theorem id_bind (value : α) (next : α → Id β) : value >>= next = next value := rfl
attribute [local simp] id_pure id_bind

theorem shaSingle_success (sha : Sha256.Interpretation) (exchange : List Sha256.Batch.Request → List Sha256.Batch.Reply)
    (truth : ShaSuccess sha exchange) (job : Nat) (stage : Sha256.Batch.Stage) (index : Nat)
    (input : ByteArray) (digest : Sha256.Digest)
    (ok : Sha256.Batch.runSingleDigestM (m := Id) exchange job stage index input = .ok digest) :
    digest = sha input := by
  by_cases bound : input.size ≤ Sha256.Batch.maxInputBytes
  · simp only [Sha256.Batch.runSingleDigestM, bound, dite_true, id_pure, id_bind] at ok
    cases checked : Sha256.Batch.check [Sha256.Batch.planAt job stage index input]
        (exchange [Sha256.Batch.planAt job stage index input]) with
    | error e => simp [checked] at ok
    | ok ds =>
      have correct := truth _ _ checked
      simp only [Sha256.Batch.planAt, Sha256.Batch.request, List.map_cons, List.map_nil] at correct
      rw [checked, correct] at ok
      exact (Except.ok.inj ok).symm
  · simp [Sha256.Batch.runSingleDigestM, bound] at ok

theorem shaDoubleAt_success (sha : Sha256.Interpretation) (exchange : List Sha256.Batch.Request → List Sha256.Batch.Reply)
    (truth : ShaSuccess sha exchange) (job : Nat) (domain : Sha256.Batch.Domain) (index : Nat)
    (input : ByteArray) (digest : Zcash.Types.Hash32)
    (ok : Sha256.Batch.runDoubleAtM (m := Id) exchange job domain index input = .ok digest) :
    digest = (sha (sha input).val).toHash32 := by
  by_cases bound : input.size ≤ Sha256.Batch.maxInputBytes
  · simp only [Sha256.Batch.runDoubleAtM, bound, dite_true, id_pure, id_bind] at ok
    cases first : Sha256.Batch.check [Sha256.Batch.planAt job (.first domain) index input]
        (exchange [Sha256.Batch.planAt job (.first domain) index input]) with
    | error e => simp [first] at ok
    | ok ds =>
      have correct := truth _ _ first
      simp only [Sha256.Batch.planAt, Sha256.Batch.request, List.map_cons, List.map_nil] at correct
      rw [first, correct] at ok
      simp only at ok
      cases second : Sha256.Batch.check [Sha256.Batch.planSecondAt job domain index (sha input)]
          (exchange [Sha256.Batch.planSecondAt job domain index (sha input)]) with
      | error e => simp [second] at ok
      | ok ds =>
        have correct := truth _ _ second
        simp only [Sha256.Batch.planSecondAt, Sha256.Batch.request, List.map_cons, List.map_nil] at correct
        rw [second, correct] at ok
        exact (Except.ok.inj ok).symm
  · simp [Sha256.Batch.runDoubleAtM, bound] at ok

theorem history_success (hash : Blake2b256.Interpretation)
    (exchange : List Blake2b256.Batch.Request → List Blake2b256.Batch.Reply)
    (truth : BlakeSuccess hash exchange) (job : Nat) (parent authorization result : Zcash.Types.Hash32)
    (ok : Zcash.Commitments.HistoryAuthorization.combineM (m := Id) exchange job parent authorization = .ok result) :
    result = Zcash.Commitments.HistoryAuthorization.combine hash parent authorization := by
  let requests := [Zcash.Commitments.HistoryAuthorization.request job parent authorization]
  cases checked : Blake2b256.Batch.check requests (exchange requests) with
  | error e =>
    change (match Blake2b256.Batch.check requests (exchange requests) with
      | .error e => Except.error e
      | .ok [digest] => .ok (Zcash.Commitments.AuthorizationMerkle.digestHash digest)
      | .ok _ => .error .wrongCardinality) = .ok result at ok
    rw [checked] at ok
    cases ok
  | ok ds =>
    have correct := truth _ _ checked
    simp only [requests, Zcash.Commitments.HistoryAuthorization.request, Blake2b256.Batch.request,
      List.map_cons, List.map_nil] at correct
    change (match Blake2b256.Batch.check requests (exchange requests) with
      | .error e => Except.error e
      | .ok [digest] => .ok (Zcash.Commitments.AuthorizationMerkle.digestHash digest)
      | .ok _ => .error .wrongCardinality) = .ok result at ok
    rw [checked, correct] at ok
    simpa [Zcash.Commitments.HistoryAuthorization.combine] using ok.symm

end Zcash.Experimental.NU8.Block.Batch
