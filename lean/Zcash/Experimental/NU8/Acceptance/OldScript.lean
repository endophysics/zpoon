module

public import Zcash.Experimental.NU8.Policy.Exec
public import Zcash.Validation.Historical.ScriptExecutionProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.OldScript

open Zcash.Experimental.NU8
open Zcash.Validation.Historical
open Zcash.Primitives.Historical
open Zcash.Pools.Transparent.Script
open Zcash.Transaction.Transparent.Wire (InputView)
open ActionAuthorization (TxView)

/-- A job retains the decoded original transaction and the complete ordered
previous-output vector, including outputs created earlier in this block. -/
structure Job where
  occurrence : Nat
  tx : TxView
  previous : List Output
  input : Nat
  wire : InputView
  coin : Output
  original : tx.Wire

structure Record where
  occurrence : Nat
  input : Nat
  events : List VM.Event

structure Transcript where
  scope : Authorization.Legacy.Binding
  records : List Record

inductive Error where
  | frame (occurrence : Nat)
  | branch (occurrence : Nat)
  | coins (occurrence : Nat)
  | association
  | replay (cause : VM.Mismatch)
  | signing (cause : ScriptDigest.Error)
  | script (occurrence input : Nat) (cause : VM.Failure)
  deriving Repr, DecidableEq

structure Decoded where
  tx : TxView
  coinbase : Bool
  original : tx.Wire

theorem v5Wire {c v} (h : Zcash.Transaction.V5.decodeExact c = .ok v) :
    (TxView.v5 v).Wire := by
  have wire := (Zcash.Transaction.V5.decodeExact_view_iff c v).mp h
  simpa [TxView.Wire, wire.cursor_eq, wire.next_eq] using wire

theorem v6Wire {c v} (h : Zcash.Transaction.V6.decodeExact c = .ok v) :
    (TxView.v6 v).Wire := by
  have wire := (Zcash.Transaction.V6.decodeExact_view_iff c v).mp h
  simpa [TxView.Wire, wire.cursor_eq, wire.next_eq] using wire

/-- Re-read the same source retained by the resolved frame; dispatch is on the
frame, not on caller-provided version or a parallel transaction inventory. -/
def decode (r : Coins.Resolved) : Except Error (Option Decoded) :=
  match r.frame.body with
  | .modern .. => .ok none
  | .old (.v5 _) =>
    match h : Zcash.Transaction.V5.decodeExact r.frame.request.source with
    | .error _ => .error (.frame r.frame.request.ordinal)
    | .ok v => .ok (some ⟨.v5 v, (Fees.LegacyBody.v5 (V5Projection.fields v)).coinbase, v5Wire h⟩)
  | .old (.v6 _) =>
    match h : Zcash.Transaction.V6.decodeExact r.frame.request.source with
    | .error _ => .error (.frame r.frame.request.ordinal)
    | .ok v => .ok (some ⟨.v6 v, (Fees.LegacyBody.v6 (V6Projection.fields v)).coinbase, v6Wire h⟩)

def outputs (occurrence : Nat) : List Coins.Coin → Except Error (List Output)
  | [] => .ok []
  | c :: cs => do
    let o ← match c.payload with
      | .legacy o => pure (⟨o.value, o.scriptPubKey⟩ : Output)
      | .pq _ => throw (.coins occurrence)
    return o :: (← outputs occurrence cs)

/-- This recursive pairing rejects any truncation or wrong outpoint. -/
def pair (occurrence : Nat) (tx : TxView) (original : tx.Wire) (previous : List Output) :
    Nat → List InputView → List Coins.Coin → List Output → Except Error (List Job)
  | _, [], [], [] => .ok []
  | i, w :: ws, c :: cs, o :: os => do
    if w.previousOutput ≠ c.point then throw (.coins occurrence)
    let tail ← pair occurrence tx original previous (i + 1) ws cs os
    return ⟨occurrence, tx, previous, i, w, o, original⟩ :: tail
  | _, _, _, _ => .error (.coins occurrence)

def jobsFor (epoch : Nat) (r : Coins.Resolved) : Except Error (List Job) := do
  let some d ← decode r | return []
  if d.tx.branch ≠ epoch then throw (.branch r.frame.request.ordinal)
  if d.coinbase then
    if !r.spent.isEmpty then throw (.coins r.frame.request.ordinal)
    return []
  let previous ← outputs r.frame.request.ordinal r.spent
  pair r.frame.request.ordinal d.tx d.original previous 0 d.tx.supported.inputs r.spent previous

def planRows (epoch : Nat) : List Coins.Resolved → Except Error (List Job)
  | [] => .ok []
  | r :: rs => do
    let first ← jobsFor epoch r
    let rest ← planRows epoch rs
    return first ++ rest

def plan (p : Policy.Prepared) : Except Error (List Job) :=
  planRows p.request.parameters.epoch p.proposal.rows

def program (j : Job) : VM.Plan Unit :=
  ScriptExecution.program j.tx j.input j.wire j.coin

/-- Each record is consumed exactly once, including scripts with no primitive
calls. A failed script is reported only after its reached messages are checked. -/
def scan (hash : Zcash.Primitives.Blake2b256.Interpretation) :
    List Job → List Record → Except Error Unit
  | [], [] => .ok ()
  | j :: js, r :: rs => do
    if r.occurrence ≠ j.occurrence ∨ r.input ≠ j.input then throw .association
    let verdict ← (VM.replay (program j) r.events).mapError Error.replay
    let _ ← (ScriptDigest.check hash j.tx j.previous j.input r.events).mapError Error.signing
    match verdict with
    | .error e => if rs.isEmpty then throw (.script j.occurrence j.input e) else throw .association
    | .ok () => scan hash js rs
  | _, _ => .error .association

def finish (hash : Zcash.Primitives.Blake2b256.Interpretation) (p : Policy.Prepared)
    (t : Transcript) : Except Error Unit := do
  if t.scope ≠ Authorization.Legacy.binding p.flight.context.profile p.request then throw .association
  let jobs ← plan p
  scan hash jobs t.records

/-- Independent execution and message relations for each planned input. -/
def InputSource (hash : Zcash.Primitives.Blake2b256.Interpretation) (prim : VM.Primitives)
    (j : Job) (r : Record) : Prop :=
  r.occurrence = j.occurrence ∧ r.input = j.input ∧
  VM.Evaluation (ScriptExecution.context j.tx j.input j.wire)
    (j.wire.scriptSig.extract j.tx.bytes) j.coin.scriptPubKey r.events (.ok ()) ∧
  (∀ e ∈ r.events, VM.Meaning prim e) ∧
  (∀ trial digest result, VM.Event.verify trial digest result ∈ r.events →
    ScriptDigest.DigestSpec hash j.tx j.previous j.input trial digest)

/-- Exact, non-truncating alignment of original inputs with resolved coins. -/
inductive Paired (occurrence : Nat) (tx : TxView) (previous : List Output) :
    Nat → List InputView → List Coins.Coin → List Output → List Job → Prop where
  | nil : Paired occurrence tx previous i [] [] [] []
  | cons {i : Nat} {wire : InputView} {coin : Coins.Coin} {output : Output}
      {wires : List InputView} {coins : List Coins.Coin} {outs : List Output}
      {jobs : List Job} {original : tx.Wire} (point : wire.previousOutput = coin.point)
      (rest : Paired occurrence tx previous (i + 1) wires coins outs jobs) :
      Paired occurrence tx previous i (wire :: wires) (coin :: coins) (output :: outs)
        (⟨occurrence, tx, previous, i, wire, output, original⟩ :: jobs)

/-- Format dispatch and all inputs for one source-bound resolved row. -/
inductive RowCoverage (epoch : Nat) (r : Coins.Resolved) : List Job → Prop where
  | modern (decoded : decode r = .ok none) : RowCoverage epoch r []
  | coinbase (d : Decoded) (decoded : decode r = .ok (some d))
      (branch : d.tx.branch = epoch) (cb : d.coinbase = true) (empty : r.spent.isEmpty = true) :
      RowCoverage epoch r []
  | spends (d : Decoded) (previous : List Output) (jobs : List Job)
      (decoded : decode r = .ok (some d))
      (branch : d.tx.branch = epoch) (cb : d.coinbase = false)
      (projected : outputs r.frame.request.ordinal r.spent = .ok previous)
      (paired : Paired r.frame.request.ordinal d.tx previous 0 d.tx.supported.inputs r.spent previous jobs) :
      RowCoverage epoch r jobs

inductive RowsCoverage (epoch : Nat) : List Coins.Resolved → List Job → Prop where
  | nil : RowsCoverage epoch [] []
  | cons (first : RowCoverage epoch row front) (tail : RowsCoverage epoch rows back) :
      RowsCoverage epoch (row :: rows) (front ++ back)

inductive Covered (hash : Zcash.Primitives.Blake2b256.Interpretation) (prim : VM.Primitives) :
    List Job → List Record → Prop where
  | nil : Covered hash prim [] []
  | cons : InputSource hash prim j r → Covered hash prim js rs →
      Covered hash prim (j :: js) (r :: rs)

def Source (hash : Zcash.Primitives.Blake2b256.Interpretation) (prim : VM.Primitives)
    (p : Policy.Prepared) (t : Transcript) : Prop :=
  t.scope = Authorization.Legacy.binding p.flight.context.profile p.request ∧
  ∃ jobs, RowsCoverage p.request.parameters.epoch p.proposal.rows jobs ∧
    Covered hash prim jobs t.records

def Truthful (prim : VM.Primitives) (t : Transcript) : Prop :=
  ∀ r ∈ t.records, ∀ e ∈ r.events, VM.Meaning prim e

end Zcash.Experimental.NU8.Acceptance.OldScript
