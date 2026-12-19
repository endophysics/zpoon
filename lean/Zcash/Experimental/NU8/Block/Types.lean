module

public import Zcash.Experimental.NU8.Block.WireSpec
public import Zcash.Experimental.NU8.Fees.BatchSpec
public import Zcash.Transaction.Digest.V7.Types
public import Zcash.Transaction.Digest.V7.Plan
public import Zcash.Validation.Historical.V6ComputedProjectionSpec
public import Zcash.Commitments.TransactionMerkle.Spec

@[expose] public section

namespace Zcash.Experimental.NU8.Block

open Zcash.Types (Hash32)
open Zcash.Encoding.Fields (Cursor)
open Zcash.Validation.Historical (Transaction)
open Zcash.Validation.Historical.V6ComputedProjection (hash32)

/-- V7 retains the actual joined bundle owners. No historical DTO stands in for it. -/
inductive Body where
  | old (t : Transaction)
  | v7 (v : Zcash.Transaction.Digest.V7.Joined) (roots : Zcash.Transaction.Digest.V7.Result)

structure Row where
  ordinal : Nat
  source : Cursor
  body : Body
  authorization : Hash32

def Row.txid (row : Row) : Hash32 :=
  match row.body with
  | .old t => t.hash
  | .v7 _ roots => hash32 roots.txid

structure Result where
  view : Wire.View
  fingerprint : Hash32
  headerId : Hash32
  rows : List Row
  transactionTree : Zcash.Commitments.TransactionMerkle.Result
  authorizationRoot : Hash32

inductive Mode where
  | historyAuthorization | other
  deriving DecidableEq

/-- Supplied retained parent and externally selected mode and epoch. This is
not a derivation of the network's activation schedule or history state. -/
structure Context where
  epoch : Nat
  cut : Fees.Cut
  history : Hash32
  mode : Mode

structure Checked where
  combined : Hash32

inductive HeaderError where
  | unsupportedMode | parent | branch | merkle | commitment
  deriving DecidableEq, Repr

end Zcash.Experimental.NU8.Block
