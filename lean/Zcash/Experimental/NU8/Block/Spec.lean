module

public import Zcash.Experimental.NU8.Block.Types
public import Zcash.Commitments.HistoryAuthorization.Spec
public import Zcash.Validation.Historical.MixedBlockProjectionSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Block

open Zcash.Encoding.Fields (Cursor)
open Zcash.Commitments Zcash.Primitives
open Zcash.Validation.Historical.BlockProjection

/-- The window belongs to the original backing array. Identical byte strings
at distinct offsets have distinct occurrences, even with a constant hash. -/
structure Inventory (c : Cursor) (r : Result) : Prop where
  wire : Wire.ViewWireSpec c r.view { c with position := c.limit }
  count : r.rows.length = r.view.transactions.length
  ordered : ∀ (i : Nat) tx, r.view.transactions[i]? = some tx →
    ∃ row, r.rows[i]? = some row ∧ row.ordinal = i ∧ row.source = tx.source

structure Commitments (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (c : Cursor) (r : Result) : Prop extends Inventory c r where
  fingerprint : r.fingerprint = Zcash.Validation.Historical.MixedBlockProjection.fingerprintValue
    (sha (originalBlockBytes r.view))
  header : Zcash.Transaction.Identity.PreV5.Identity sha (originalHeaderBytes r.view.header) r.headerId
  transactions : TransactionMerkle.TreeSpec sha (r.rows.map Row.txid) r.transactionTree
  authorization : AuthorizationMerkle.TreeSpec hash (r.rows.map Row.authorization) r.authorizationRoot

/-- Agreement uses encoded words, not inferred activation or raw numeric aliases. -/
def matchesEpoch (epoch : Nat) : Wire.Tx → Bool
  | .old (.v5 v) => v.branchId.toNat == epoch
  | .old (.v6 v) => v.branchId.toNat == epoch
  | .old _ => true
  | .v7 v => v.header.branch == epoch

structure HeaderMatch (hash : Blake2b256.Interpretation) (ctx : Context) (r : Result)
    (out : Checked) : Prop where
  mode : ctx.mode = .historyAuthorization
  parent : r.view.header.parentHash.toWireBytes = ctx.cut.parentId
  epoch : ctx.epoch ≠ 0
  branches : ∀ t ∈ r.view.transactions, matchesEpoch ctx.epoch t = true
  merkle : r.view.header.merkleRoot = r.transactionTree.root
  history : HistoryAuthorization.Spec hash ctx.history r.authorizationRoot out.combined
  claimed : r.view.header.commitment = out.combined

end Zcash.Experimental.NU8.Block
