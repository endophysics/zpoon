module
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Fold
import all Init.Data.String.Defs
import all Zcash.Transaction.Digest.V5.EffectsExec
import all Zcash.Transaction.Digest.V5.Tree
import all Zcash.Transaction.AuthorizationCommitment.V5.Exec

public import Tests.NU8Witness.Originals
public import Zcash.Primitives.Blake2b256.Proofs

@[expose] public section

namespace Tests.NU8Witness
open Zcash.Primitives Zcash.Transaction Zcash.Commitments
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

private theorem concrete : Blake2b256.Model.hash = Blake2b256.hash :=
  funext fun p => funext fun msg => (Blake2b256.hash_eq_model p msg).symm

private theorem bytes_eq {d e : Blake2b256.Digest} (h : d.val.data.toList = e.val.data.toList) :
    d = e := by
  apply Subtype.ext
  exact ByteArray.ext (Array.toList_inj.mp h)

-- The kernel computes every personalized BLAKE2b call, including the
-- transparent leaves and the separate authorizing-data commitments.
theorem cbId_eq (b : Bool) :
    (Identity.V5.digest Blake2b256.Model.hash (cb b)).raw = coinId b := by
  rw [concrete]
  apply bytes_eq
  cases b <;> decide +kernel

theorem spendId_eq : (Identity.V5.digest Blake2b256.Model.hash spend).raw = spendId := by
  rw [concrete]
  apply bytes_eq
  decide +kernel

theorem cbAuth_eq (b : Bool) :
    (AuthorizationCommitment.V5.digest Blake2b256.Model.hash (cb b)).raw = coinAuth b := by
  rw [concrete]
  apply bytes_eq
  cases b <;> decide +kernel

theorem spendAuth_eq :
    (AuthorizationCommitment.V5.digest Blake2b256.Model.hash spend).raw = spendAuth := by
  rw [concrete]
  apply bytes_eq
  decide +kernel

theorem authPair : AuthorizationMerkle.Parent Blake2b256.Model.hash (coinRow true).authorization
    spendRow.authorization (authRoot true) := by
  unfold AuthorizationMerkle.Parent
  rw [concrete]
  decide +kernel

theorem combine_eq (b : Bool) : HistoryAuthorization.Spec Blake2b256.Model.hash
    (parentCache b).root (authRoot b) (combined b) := by
  unfold HistoryAuthorization.Spec
  rw [concrete]
  cases b <;> decide +kernel

end Tests.NU8Witness
