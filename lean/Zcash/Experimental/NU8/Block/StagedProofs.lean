module

public import Zcash.Experimental.NU8.Block.ProjectionProofs
public import Zcash.Experimental.NU8.Block.Staged
public import Zcash.Experimental.NU8.Block.BatchTrees
public import Zcash.Experimental.NU8.Block.BatchPrimitive
import Zcash.Primitives.Blake2b256.Batch.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Block.Staged
open Zcash.Primitives Zcash.Commitments Zcash.Validation.Historical
open Zcash.Transaction Zcash.Transaction.V7.Shielded.Laws

private theorem delivered {h send} (truth : Batch.BlakeSuccess h send) :
    Digest.V7.Staged.TruthfulOnSuccess h (deliver send) := by
  intro requests replies success
  cases checked : Blake2b256.Batch.check requests (send requests) with
  | error e => simp [deliver, checked] at success
  | ok ds =>
    have same : send requests = replies := by simpa [deliver, checked] using success
    subst replies
    exact (Blake2b256.Batch.check_iff ..).mp (checked.trans (congrArg Except.ok (truth _ _ checked)))

private theorem row_success {sha h send exchange job budget pair row}
    (s : Batch.ShaSuccess sha send) (b : Batch.BlakeSuccess h exchange)
    (ok : projectRow send exchange job budget pair = .ok row) :
    row = project sha h job pair := by
  obtain ⟨item,i⟩ := pair
  cases item with
  | old p =>
    cases p with
    | preV5 v dom bound =>
      simp only [projectRow, bind_ok, map_ok, pure_ok] at ok
      obtain ⟨id, done, rfl⟩ := ok
      have eq := Batch.shaDoubleAt_success _ _ s _ _ _ _ _ done
      rw [eq]
      exact congrArg (fun t => (⟨i, (Wire.Tx.old v).source, .old t, AuthorizationMerkle.preV5Leaf⟩ : Row))
        (MixedBlockCommitments.Staged.preV5_fields_staged sha v dom bound)
    | v5 v a =>
      simp only [projectRow, bind_ok, map_ok, pure_ok] at ok
      obtain ⟨id, first, auth, second, rfl⟩ := ok
      rw [Batch.staged_success _ _ b _ _ _ _ first, Batch.staged_success _ _ b _ _ _ _ second]
      rfl
    | v6 v a =>
      simp only [projectRow, bind_ok, map_ok, pure_ok] at ok
      obtain ⟨id, first, auth, second, rfl⟩ := ok
      rw [Batch.staged_success _ _ b _ _ _ _ first, Batch.staged_success _ _ b _ _ _ _ second]
      rfl
  | v7 v joined roots =>
    simp only [projectRow, bind_ok, map_ok, pure_ok] at ok
    obtain ⟨result, done, rfl⟩ := ok
    rw [(Digest.V7.runPlan_success_sound _ _ (delivered b) _ _ _ _ done).2]
    rfl

private theorem rows_success {sha h send exchange job budget pairs rows}
    (s : Batch.ShaSuccess sha send) (b : Batch.BlakeSuccess h exchange)
    (ok : List.mapM (projectRow send exchange job budget) pairs = .ok rows) :
    rows = pairs.map (project sha h job) := by
  obtain ⟨len, every⟩ := traversal ok
  apply List.ext_getElem (by simp [len])
  intro i left right
  have atPair : i < pairs.length := by simpa using right
  obtain ⟨r,hit,done⟩ := every i _ (List.getElem?_eq_getElem atPair)
  rw [List.getElem_map, ← row_success s b done]
  exact (List.getElem?_eq_some_iff.mp hit).choose_spec

private theorem build_success {sha h send exchange job budget p r}
    (s : Batch.ShaSuccess sha send) (b : Batch.BlakeSuccess h exchange)
    (ok : build send exchange job budget p = .ok r) : construct sha h job p = .ok r := by
  simp only [build, bind_ok, map_ok, pure_ok] at ok
  obtain ⟨fp, fingerprint, id, header, rows, done, tree, reduced, auth, last, rfl⟩ := ok
  have exactTree := Batch.transaction_success _ _ s _ _ _ _ _ _ reduced
  simp only [Bool.false_or] at exactTree
  have fresh := Batch.authorization_success _ _ b _ _ _ _ last
  have ids := rows_success s b done
  rw [Batch.shaSingle_success _ _ s _ _ _ _ _ fingerprint,
    Batch.shaDoubleAt_success _ _ s _ _ _ _ _ header, exactTree]
  rw [ids] at fresh ⊢
  simp only [construct, bind_ok, map_ok, pure_ok]
  exact ⟨auth, fresh, rfl⟩

/-- The selected job's channels only. Neither availability nor correctness of
rejected batches is assumed, even when a provider fails for other requests. -/
theorem decode_success {sha h send exchange} {q : Input} {r}
    (s : Batch.ShaSuccess sha (shaChannel q.job send))
    (b : Batch.BlakeSuccess h (blakeChannel q.job exchange))
    (ok : decode send exchange q = .ok r) : decodeExact sha h q = .ok r ∧ Source sha h q r := by
  obtain ⟨p, planned, done⟩ := (bind_ok ..).mp ok
  have pureResult : decodeExact sha h q = .ok r :=
    (bind_ok ..).mpr ⟨p, planned, build_success s b done⟩
  exact ⟨pureResult, decode_source pureResult⟩

theorem preflight_failure {q e} (bad : preflight q = .error e) (send exchange) :
    decode send exchange q = .error e := by rw [decode, bad]; rfl

theorem combined_success {h exchange job ctx r d}
    (b : Batch.BlakeSuccess h (blakeChannel job exchange))
    (ok : combined exchange job ctx r = .ok d) :
    d = HistoryAuthorization.combine h ctx.history r.authorizationRoot :=
  Batch.history_success _ _ b _ _ _ _ ((map_ok ..).mp ok)

theorem local_truth (job : Nat) : Batch.BlakeSuccess Blake2b256.Model.hash (blakeChannel job localBlake) := by
  intro requests ds ok
  unfold blakeChannel at ok
  split at ok
  · have eq : localBlake requests = Blake2b256.Batch.ideal Blake2b256.Model.hash requests := by
      simp only [localBlake, Blake2b256.Batch.ideal, Blake2b256.hash_eq_model]
    rw [eq, Blake2b256.Batch.check_ideal] at ok
    exact (Except.ok.inj ok).symm
  · cases requests with
    | nil => exact (Except.ok.inj ok).symm
    | cons a xs => cases (Blake2b256.Batch.check_iff ..).mp ok

theorem local_success {sha send} {q : Input} {r}
    (s : Batch.ShaSuccess sha (shaChannel q.job send)) (ok : localHash send q = .ok r) :
    decodeExact sha Blake2b256.Model.hash q = .ok r ∧ Source sha Blake2b256.Model.hash q r :=
  decode_success s (local_truth q.job) ok

end Zcash.Experimental.NU8.Block.Staged
