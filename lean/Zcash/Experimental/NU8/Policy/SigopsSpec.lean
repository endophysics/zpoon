module

public import Zcash.Experimental.NU8.Policy.Types
public import Zcash.Pools.Transparent.Script.Spec

@[expose] public section

namespace Zcash.Experimental.NU8.Policy

open Zcash.Encoding.Fields Zcash.Pools.Transparent.Script Zcash.Types

/-- The scripts and outpoints in one original occurrence, in wire order.
PQ output commitments are deliberately absent from the locking scripts. -/
structure ScriptInventory where
  coinbase : Bool
  inputs : List (OutPoint × ByteArray)
  outputs : List ByteArray
  pqInputs : List OutPoint
  deriving DecidableEq

def scripts : Tx → ScriptInventory
  | .old b => ⟨b.coinbase, b.inputs.map (fun i => (i.point, i.scriptSig)),
      b.outputs.map (·.scriptPubKey), []⟩
  | .v7 v => match v.transparent with
    | none => ⟨Fees.isCB7 v.envelope, [], [], []⟩
    | some t =>
      let raw := t.owner.envelope.cursor.bytes
      let auth := t.body.auth.map (·.legacy) |>.getD []
      ⟨Fees.isCB7 v.envelope,
        (t.body.effects.inputs.zip auth).map (fun (i, a) =>
          (i.data.previousOutput, a.scriptSig.extract raw)),
        t.body.effects.outputs.map (fun o => o.scriptPubKey.extract raw),
        t.body.effects.pqInputs.map (·.data.previousOutput)⟩

/-- Count every original legacy authorization script, even before admission has
established the required effect/authorization cardinality. -/
def unlocking : Tx → List ByteArray
  | .old b => b.inputs.map (·.scriptSig)
  | .v7 v => match v.transparent with
    | none => []
    | some t =>
      let raw := t.owner.envelope.cursor.bytes
      (t.body.auth.map (·.legacy) |>.getD []).map (fun a => a.scriptSig.extract raw)

structure Charges where
  legacy : Nat
  p2sh : Nat
  pq : Nat
  dynamic : Nat
  covered : Nat
  deriving DecidableEq, Repr

def Charges.total (c : Charges) : Nat := c.legacy + c.p2sh + c.pq

inductive LegacyCounts : List ByteArray → List Nat → Prop where
  | nil : LegacyCounts [] []
  | cons {s ss n ns} : CountSpec .legacy s n → LegacyCounts ss ns →
      LegacyCounts (s :: ss) (n :: ns)

inductive RedeemCounts : List (ByteArray × ByteArray) → List (Option Redeem) → Prop where
  | nil : RedeemCounts [] []
  | cons {s ss n ns} : P2SHSpec s.1 s.2 n → RedeemCounts ss ns →
      RedeemCounts (s :: ss) (n :: ns)

/-- P2SH counts follow the ordered legacy spends. Alignment and coin kind
are separate conditions, checked before this relation is used by charge. -/
inductive SpendRedeems : List (OutPoint × ByteArray) → List Coins.Coin → Nat → Prop where
  | noInputs (coins) : SpendRedeems [] coins 0
  | noCoins (input inputs) : SpendRedeems (input :: inputs) [] 0
  | legacy {input inputs coin coins output redeem rest} :
      coin.payload = .legacy output → P2SHSpec input.2 output.scriptPubKey redeem →
      SpendRedeems inputs coins rest →
      SpendRedeems (input :: inputs) (coin :: coins) ((redeem.map Redeem.count).getD 0 + rest)
  | pq {input inputs coin coins output rest} :
      coin.payload = .pq output → SpendRedeems inputs coins rest →
      SpendRedeems (input :: inputs) (coin :: coins) rest

def P2SHRow (s : ScriptInventory) (coins : List Coins.Coin) (n : Nat) : Prop :=
  if s.coinbase then n = 0 else SpendRedeems s.inputs coins n

def StaticRow (x : Tx) (n : Nat) : Prop :=
  ∃ ins outs, LegacyCounts (unlocking x) ins ∧
    LegacyCounts (scripts x).outputs outs ∧ n = ins.sum + outs.sum

inductive StaticRows : List Tx → Nat → Prop where
  | nil : StaticRows [] 0
  | cons {x xs n rest} : StaticRow x n → StaticRows xs rest →
      StaticRows (x :: xs) (n + rest)

end Zcash.Experimental.NU8.Policy
