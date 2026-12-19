module

public import Zcash.Experimental.NU8.Authorization.Scope
public import Zcash.Transaction.Digest.V7.Context

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.PQ
open Zcash.Transaction.V7 Zcash.Transaction.Digest.V7 Zcash.Primitives.Blake2b256
open Zcash.Encoding.Fields

structure Job where
  occurrence : Nat
  index : Nat
  span : Span
  script : ByteArray
  lockTime : Nat
  sequence : Nat
  coin : Coins.Coin
  message : Digest
  deriving DecidableEq

def Job.commitment (j : Job) : ByteArray :=
  match j.coin.payload with
  | .pq o => o.commitment.toWireBytes
  | .legacy _ => .empty

def job (occurrence : Nat) (t : Transparent.Owned) (site : Transparent.Site)
    (coin : Coins.Coin) (message : Digest) : Job :=
  ⟨occurrence, site.index, site.record.scriptSig,
    site.record.scriptSig.extract site.owner.envelope.cursor.bytes,
    (t.body.effects.lockTime.getD 0).toNat, site.input.data.sequence.toNat, coin, message⟩

/-- The suffix of the one resolved vector begins after the legacy inputs.
Signature inventory likewise begins with legacy sites, before PQ sites. -/
def jobsFor (r : Coins.Resolved) (signed : Option Computed) : List Job :=
  match r.frame.body, signed with
  | .modern v _, some s =>
    match v.transparent with
    | none => []
    | some t =>
      let sites := Transparent.sites t .pq
      let spent := r.spent.drop t.body.effects.inputs.length
      let messages := s.result.signatures.drop (Transparent.sites t .legacy).length
      (sites.zip (spent.zip messages)).map fun (site, coin, digest) =>
        job r.frame.request.ordinal t site coin digest
  | _, _ => []

def groups (out : Coins.Proposal) : List (List Job) :=
  (out.rows.zip out.signatures).map fun (r, s) => jobsFor r s

def jobs (out : Coins.Proposal) : List Job := (groups out).flatten

def offset (out : Coins.Proposal) (j : Nat) := ((groups out).take j).flatten.length

/-- Original PQ output sites, with both local and wire output indices. -/
def outputsFor (r : Coins.Resolved) : List (Nat × Transparent.OutputSite) :=
  match r.frame.body with
  | .old _ => []
  | .modern v _ => match v.transparent with
    | none => []
    | some t => (t.body.effects.pqOutputs.zipIdx.map fun (o, i) =>
        (r.frame.request.ordinal, ⟨t.owner, i, t.body.effects.outputs.length + i, .pq o⟩))

def outputs (out : Coins.Proposal) : List (Nat × Transparent.OutputSite) :=
  (out.rows.map outputsFor).flatten

def supportedCoin (site : Transparent.Site) (coin : Coins.Coin) : Bool :=
  decide (coin.point = site.input.data.previousOutput) &&
  match coin.payload with
  | .legacy _ => false
  | .pq o => o.format == 0 && o.scheme == 1

/-- Capability checks are source-local, and are not a substitute for the
activation, registry, resolution, and economics checks in Authorization.submit.
Cardinality checks prevent zip from accepting a partial source projection. -/
def supportedRow (r : Coins.Resolved) (signed : Option Computed) : Bool :=
  match r.frame.body, signed with
  | .old _, none => true
  | .modern v _, some s => match v.transparent with
    | none => r.spent.isEmpty
    | some t =>
      let check := Transparent.localChecks t
      let sites := Transparent.sites t .pq
      let coins := r.spent.drop t.body.effects.inputs.length
      check.pqCreation && check.pqNonNull && check.coinbaseInputs && check.pqVariants &&
      decide (sites.length = t.body.effects.pqInputs.length) &&
      decide (r.spent.length = t.body.effects.inputs.length + sites.length) &&
      decide (s.result.signatures.length ≥ (Transparent.sites t .legacy).length + sites.length) &&
      sites.all (fun site => decide (site.record.info.length = 1 ∧ site.record.scriptSig.length ≤ 174080)) &&
      (sites.zip coins).all (fun (site, coin) => supportedCoin site coin)
  | _, _ => false

def supported (out : Coins.Proposal) : Bool :=
  decide (out.rows.length = out.signatures.length) &&
    (out.rows.zip out.signatures).all (fun (r, s) => supportedRow r s)

end Zcash.Experimental.NU8.Authorization.PQ
