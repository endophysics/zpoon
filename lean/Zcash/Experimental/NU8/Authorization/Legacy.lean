module

public import Zcash.Experimental.NU8.Authorization.LegacySpec
public import Zcash.Experimental.NU8.Coins.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Legacy
open Zcash.Transaction.V7 Zcash.Transaction.Digest.V7 Zcash.Pools.Transparent.Script
open Zcash.Primitives.Blake2b256 Zcash.Network.Historical

/-- The transparent legacy prefix of the complete variant-zero inventory.
The script and sequence are selected by the original input, not by the
presence of a trial. P2SH changes the executed program, never this message. -/
def job (j : Nat) (t : Transparent.Owned) (site : Transparent.Site)
    (coin : LegacySpentCoin) (message : Digest) : Job :=
  { occurrence := j
    context := { inputIndex := site.index, outputCount := t.body.effects.outputs.length
                 lockTime := (t.body.effects.lockTime.getD 0).toNat
                 sequence := site.input.data.sequence.toNat, requireAll := true }
    unlock := site.record.scriptSig.extract site.owner.envelope.cursor.bytes
    lock := coin.output.scriptPubKey
    message := message }

def jobsFor (r : Coins.Resolved) (signed : Option Computed) : List Job :=
  match r.frame.body, signed with
  | .modern v _, some s =>
    match v.transparent with
    | none => []
    | some t =>
      let coins := (Coins.signingCoins r).legacy
      let messages := s.result.signatures
      ((Transparent.sites t .legacy).zip (coins.zip messages)).map fun (site, coin, digest) =>
        job r.frame.request.ordinal t site coin digest
  | _, _ => []

def groups (out : Coins.Proposal) : List (List Job) :=
  (out.rows.zip out.signatures).map fun (r, s) => jobsFor r s

def jobs (out : Coins.Proposal) : List Job := (groups out).flatten

/-- The reusable input to replay is an entire transcript, not a cursor into
partially authorized work. Require the exact retained cut, inventory and
original intervals, even when two executions have identical primitive calls. -/
structure Binding where
  profile : Profile
  cut : Fees.Cut
  balances : List Int
  reserve : Int
  funding : Option (Fees.Cut × Int × List (Nat × Int))
  entries : List (Zcash.Types.OutPoint × Coins.Coin)
  sources : List (Nat × Zcash.Encoding.Fields.Cursor)
  job : Nat
  epoch : Nat
  budget : Nat
  deriving DecidableEq

def binding (p : Profile) (q : Coins.Request) : Binding :=
  let b := q.parent.economics.balances
  let f := match q.funding with
    | .unresolved => none
    | .feesAndFields x => some (x.cut, x.subsidy, x.deposits)
  ⟨p, q.parent.economics.cut, [b.physical.transparent, b.physical.sprout, b.physical.sapling,
    b.physical.orchard, b.physical.ironwood, b.deferred, b.fdldf], q.parent.economics.reserve,
    f, q.parent.entries, q.transactions.map fun x => (x.ordinal, x.source),
    q.parameters.job, q.parameters.epoch, q.parameters.budget⟩

structure Transcript where
  scope : Binding
  records : List Record

end Zcash.Experimental.NU8.Authorization.Legacy
