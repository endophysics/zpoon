module

public import Zcash.Experimental.NU8.Policy.SigopsSpec
public import Zcash.Experimental.NU8.Authorization.PQ.Coverage
public import Zcash.Pools.Transparent.Script.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Policy

open Zcash.Encoding.Fields Zcash.Pools.Transparent.Script
open Zcash.Experimental.NU8.Authorization
open Zcash.Transaction.V7

def legacyCount (x : Tx) : Nat :=
  ((unlocking x).map (count .legacy)).sum +
    (((scripts x).outputs).map (count .legacy)).sum

def staticLegacy (xs : List Tx) : Nat := (xs.map legacyCount).sum

/-- The row's entire coin vector must match the source input vector in order.
This guards the zip used for the P2SH calculation. -/
def rowAgrees (source : Cursor) (i : Nat) (x : Tx) (r : Coins.Resolved) : Bool :=
  let s := scripts x
  let rs := scripts (Tx.ofFrame r.frame)
  let expected := if s.coinbase then [] else s.inputs.map Prod.fst ++ s.pqInputs
  let actual := r.spent.map Coins.Coin.point
  let sources := match x, r.frame.body with
    | .old _, .old _ => true
    | .v7 original, .modern v _ =>
      decide (original.envelope = v.envelope ∧ original.transparent = v.transparent ∧
        v.envelope.cursor = r.frame.request.source) &&
      v.transparent.all (fun t =>
        decide (t.owner.envelope = v.envelope ∧
          t.body.effects.inputs.length = (t.body.auth.map (·.legacy) |>.getD []).length))
    | _, _ => false
  decide (s = rs ∧ r.frame.request.ordinal = i ∧
    r.frame.request.source.bytes = source.bytes ∧ r.frame.request.source.Valid ∧
    source.position ≤ r.frame.request.source.position ∧
    r.frame.request.source.limit ≤ source.limit ∧ actual = expected) && sources &&
  (r.spent.take (if s.coinbase then 0 else s.inputs.length)).all
    (fun c => match c.payload with | .legacy _ => true | .pq _ => false)

def rowsAgree (source : Cursor) (xs : List Tx) (rows : List Coins.Resolved) : Bool :=
  decide (xs.length = rows.length) &&
    ((xs.zip rows).zipIdx).all (fun (pair, i) => rowAgrees source i pair.1 pair.2)

def p2shRow (r : Coins.Resolved) : Nat :=
  let s := scripts (Tx.ofFrame r.frame)
  if s.coinbase then 0 else
    ((s.inputs.zip r.spent).map fun (input, coin) =>
      match coin.payload with
      | .legacy o => ((p2sh input.2 o.scriptPubKey).map Redeem.count).getD 0
      | .pq _ => 0).sum

/-- All intervals are half-open payloads; the CompactSize prefix is not charged. -/
def intervals (source : Cursor) : Nat → List PQ.Record → Bool
  | lo, [] => decide (lo ≤ source.limit)
  | lo, r :: rs =>
    let span := r.input.span
    decide (lo ≤ span.start ∧ span.start ≤ span.stop ∧ span.stop ≤ source.limit ∧
      r.input.script = span.extract source.bytes) && intervals source span.stop rs

inductive ChargeFailure where
  | association | interval | sigops
  deriving DecidableEq, Repr

def ChargeFailure.code : ChargeFailure → String
  | .association => "association"
  | .interval => "interval"
  | .sigops => "sigops"

def charge (source : Cursor) (xs : List Tx) (out : Coins.Proposal)
    (records : List PQ.Record) : Except ChargeFailure Charges := do
  if !rowsAgree source xs out.rows || !PQ.supported out ||
      records.map PQ.Record.input != PQ.jobs out then
    throw .association
  if !source.Valid || !intervals source source.position records then
    throw .interval
  let c : Charges := ⟨staticLegacy xs, (out.rows.map p2shRow).sum,
    (records.map fun r => r.resource.sigops).sum,
    (records.map fun r => r.resource.dynamic).sum,
    (records.map fun r => r.input.span.length).sum⟩
  if c.total ≤ 20000 then return c else throw .sigops

end Zcash.Experimental.NU8.Policy
