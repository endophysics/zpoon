module

public import Zcash.Experimental.NU8.Coins.Types
public import Std.Data.TreeSet
public import Zcash.Validation.Historical.StateInvariantSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Coins
open Zcash.Types Zcash.Encoding.Fields Zcash.Network.Historical
open Zcash.Validation.Historical (SourceSpendable SourceMoney)

def Eligible : Payload → Prop
  | .legacy o => SourceSpendable ⟨o.value, o.scriptPubKey⟩
  | .pq _ => True

def ValidPayload (co : Consensus) (o : Payload) : Prop :=
  SourceMoney co o.value ∧ I64InRange o.value ∧ match o with
    | .legacy x => x.scriptPubKey.size ≤ maxCompactSize64
    | .pq x => x.format = 0 ∧ x.scheme = 1

instance (o : Payload) : Decidable (Eligible o) := by
  cases o <;> simp only [Eligible, SourceSpendable] <;> infer_instance
instance (co o) : Decidable (ValidPayload co o) := by
  cases o <;> simp only [ValidPayload, SourceMoney, I64InRange] <;> infer_instance

/-- An eligible source occurrence has an exact physical ordinal even when
an earlier output is absent from the spendable index. -/
def Created (height : Nat) (f : Frame) (c : Coin) : Prop :=
  c.point.hash = f.txid ∧ f.outputs[c.point.index.toNat]? = some c.payload ∧
  Eligible c.payload ∧ c.created = height ∧ c.coinbase = f.coinbase ∧
  c.version = Int.ofNat f.version ∧ c.creator = some f.request.ordinal

def Matched (i : Input) (c : Coin) : Prop :=
  c.point = i.point ∧ c.payload.kind = i.kind ∧ I64InRange c.payload.value ∧
    match c.payload with
    | .legacy o => o.scriptPubKey.size ≤ maxCompactSize64
    | .pq _ => True

/-- Each lookup is against the remaining table, including across kind boundaries. -/
inductive Consumption (co : Consensus) (height : Nat) :
    Table → List Input → Table → List Coin → Prop where
  | nil (t) : Consumption co height t [] t []
  | cons {t i is c after cs} : t[i.point]? = some c → i.point.isNull = false → Matched i c →
      (c.coinbase = false ∨ c.created + co.subsidy.coinbaseMaturity ≤ height) →
      Consumption co height (t.erase i.point) is after cs →
      Consumption co height t (i :: is) after (c :: cs)

inductive Aligned : List Input → List Coin → Prop where
  | nil : Aligned [] []
  | cons {i c is cs} : Matched i c → Aligned is cs → Aligned (i :: is) (c :: cs)

/-- Resolving every slot gives a pointwise condition in the same order. -/
theorem Consumption.matched {co h t is u cs} (r : Consumption co h t is u cs) :
    Aligned is cs := by
  induction r with
  | nil => exact .nil
  | cons _ _ m _ _ ih => exact .cons m ih

/-- Creator identifiers are an auxiliary no-overwrite index, never a second coin table. -/
abbrev Ids := Std.TreeSet Hash32

def retainedIds (p : Parent) : Ids := .ofList (p.entries.map (·.1.hash))

/-- Before Overwinter a legacy output can carry an unflagged raw version 7
with the effective V2 layout. PQ outputs have no such historical origin. -/
def LocalEntry (co : Consensus) (cut : Fees.Cut) (k : OutPoint) (c : Coin) : Prop :=
  k = c.point ∧ k.isNull = false ∧ 0 < c.version ∧ c.version < 2^31 ∧
  c.created < cut.height ∧ c.creator = none ∧ Eligible c.payload ∧ ValidPayload co c.payload ∧
  (c.payload.kind = .pq → c.version = 7) ∧
  (c.version = 7 → cut.activation.any (· ≤ c.created) = true ∨
    (c.payload.kind = .legacy ∧ activeAt co.activations.overwinter c.created = false))

instance (co cut k c) : Decidable (LocalEntry co cut k c) := by
  unfold LocalEntry; infer_instance

/-- Distinct entry keys and their exact retained values. Nothing here says
that a parent was reached by replaying the chain. -/
inductive Imported (co : Consensus) (cut : Fees.Cut) : List (OutPoint × Coin) → Table → Prop where
  | nil : Imported co cut [] ∅
  | cons {k c entries t} : LocalEntry co cut k c → Imported co cut entries t →
      t[k]? = none → Imported co cut ((k,c) :: entries) (t.insert k c)

def Shape (i : Nat) (f : Frame) : Prop :=
  f.coinbase = decide (i = 0) ∧ (f.coinbase = true → f.inputs = [])

def OutputDomain (co : Consensus) (f : Frame) : Prop :=
  f.outputs.length ≤ UInt32.size ∧ ∀ o ∈ f.outputs, ValidPayload co o

/-- The selected ZIP applies unconditionally to V7; for earlier versions
the historical profile decides whether the shielding restriction applies. -/
def SpendPolicy (co : Consensus) (r : Resolved) : Prop :=
  (r.frame.version = 7 ∨ co.subsidy.coinbaseMustBeShielded = true) →
    r.spent.any Coin.coinbase = true → r.frame.outputs = []

instance (i f) : Decidable (Shape i f) := by unfold Shape; infer_instance
instance (co f) : Decidable (OutputDomain co f) := by unfold OutputDomain; infer_instance
instance (co r) : Decidable (SpendPolicy co r) := by unfold SpendPolicy; infer_instance

/-- Source slots advance independently of eligibility. -/
inductive Installation (h : Nat) (f : Frame) :
    Nat → List Payload → Table → Table → Prop where
  | nil {i t} : Installation h f i [] t t
  | skip {i o os t u} : ¬ Eligible o → Installation h f (i+1) os t u →
      Installation h f i (o :: os) t u
  | put {i o os} {t u : Table} (fits : i < UInt32.size) : Eligible o →
      Installation h f (i+1) os
        (t.insert ⟨f.txid, UInt32.ofNatLT i fits⟩
          ⟨⟨f.txid, UInt32.ofNatLT i fits⟩,o,h,f.coinbase,f.version,some f.request.ordinal⟩) u →
      Installation h f i (o :: os) t u

/-- An ordered history, indexed by the exact source predicate instantiated
with version-specific computed identities at the public endpoint. -/
inductive Walk (co : Consensus) (h : Nat) (original : Occurrence → Frame → Prop)
    (parent : Ids) : Nat → Ids → Table → List Occurrence → List Resolved → Table → Prop where
  | nil {i seen t} : Walk co h original parent i seen t [] [] t
  | cons {i} {seen : Ids} {t} {x : Occurrence} {xs} {r : Resolved} {rs mid next u} :
      x.ordinal = i → original x r.frame →
      r.frame.request = x → r.frame.txid ∉ seen → r.frame.txid ∉ parent →
      Shape i r.frame → OutputDomain co r.frame →
      Consumption co h t r.frame.inputs mid r.spent → SpendPolicy co r →
      Installation h r.frame 0 r.frame.outputs mid next →
      Walk co h original parent (i+1) (seen.insert r.frame.txid) next xs rs u →
      Walk co h original parent i seen t (x :: xs) (r :: rs) u

def consumed (rs : List Resolved) := rs.flatMap fun r => r.spent.map Coin.point

def Born (h : Nat) (rs : List Resolved) (k : OutPoint) (c : Coin) :=
  ∃ r ∈ rs, Created h r.frame c ∧ c.point = k

/-- Extensional live-origin specification, independent of map update order. -/
def Residual (h : Nat) (t : Table) (rs : List Resolved) (u : Table) :=
  ∀ k c, u[k]? = some c ↔ (t[k]? = some c ∨ Born h rs k c) ∧ k ∉ consumed rs

end Zcash.Experimental.NU8.Coins
