module

public import Zcash.Experimental.NU8.ShieldedState.Types
public import Zcash.Experimental.NU8.Coins.EconomicsSpec

@[expose] public section

namespace Zcash.Experimental.NU8.ShieldedState
open Zcash.Types Zcash.Encoding.Fields Zcash.Transaction.V7
open Zcash.Pools

/-- Read a fixed-width anchor from the original backing buffer. Wire validity is
owned by the original frame relation, not assumed for arbitrary views. -/
def anchorValue (bytes : ByteArray) (s : Span) : Hash32 :=
  BitVec.ofNat 256 (littleEndianValue bytes s.start 32)

def fieldAt (i start offset : Nat) (value : Hash32) : Field :=
  ⟨i, ⟨start + offset, start + offset + 32⟩, value⟩

/-- Indexed source relation: no field can be omitted, duplicated or reordered. -/
def FieldStream {α : Type} (xs : List α) (offset : Nat)
    (start : α → Nat) (value : α → Hash32) (out : List Field) : Prop :=
  out.length = xs.length ∧ ∀ i x, xs[i]? = some x →
    out[i]? = some (fieldAt i (start x) offset (value x))

def SaplingReadback (spends : List Sapling.WireV5.Spend.View)
    (outputs : List Sapling.WireV5.Output.View) (b : Bundle) : Prop :=
  FieldStream spends 32 (·.span.start) (·.nullifier) b.nullifiers ∧
  FieldStream outputs 32 (·.span.start) (·.cmu) b.commitments

def ActionReadback (actions : List Orchard.WireV5.Action.View) (b : Bundle) : Prop :=
  FieldStream actions 32 (·.span.start) (·.nullifier) b.nullifiers ∧
  FieldStream actions 96 (·.span.start) (·.cmx) b.commitments

def OldSaplingReadback (v : Sapling.WireV5.View) (o : Option Bundle) : Prop :=
  match v.balance, o with
  | none, none => True
  | some (balance, _), some b => b.balance = balance ∧ b.anchor = v.anchor ∧
      SaplingReadback v.spends v.outputs b
  | _, _ => False

def OldActionReadback (v : Orchard.WireV5.View) (o : Option Bundle) : Prop :=
  match v.tail, o with
  | none, none => True
  | some t, some b => b.balance = t.balance ∧ b.anchor = some (t.anchor,t.anchorSpan) ∧
      ActionReadback v.actions b
  | _, _ => False

def ModernSaplingReadback (v : Option (Shielded.Owned Shielded.Sapling.View))
    (o : Option Bundle) : Prop :=
  match v, o with
  | none, none => True
  | some s, some b => b.balance = s.owner.balance ∧
      b.anchor = s.body.auth.anchor.map (fun a => (anchorValue s.owner.authCursor.bytes a,a)) ∧
      SaplingReadback s.body.effects.spends s.body.effects.outputs b
  | _, _ => False

def ModernActionReadback (v : Option (Shielded.Owned Shielded.Protocol.View))
    (o : Option Bundle) : Prop :=
  match v, o with
  | none, none => True
  | some s, some b => b.balance = s.owner.balance ∧
      b.anchor = some (anchorValue s.owner.authCursor.bytes s.body.auth.anchor,s.body.auth.anchor) ∧
      ActionReadback s.body.effects.actions b
  | _, _ => False

/-- Independent field equations over the exact resolved frame, without relying
on the executable projector or any supplied event inventory. -/
def EventReadback (r : Coins.Resolved) (e : Events) : Prop :=
  e.ordinal = r.frame.request.ordinal ∧ e.source = r.frame.request.source ∧
  e.version = r.frame.version ∧ e.coinbase = r.frame.coinbase ∧
  match r.frame.body with
  | .old (.v5 b) => OldSaplingReadback b.sapling e.sapling ∧
      OldActionReadback b.orchard e.orchard ∧ e.ironwood = none
  | .old (.v6 b) => OldSaplingReadback b.sapling e.sapling ∧
      OldActionReadback b.orchard e.orchard ∧ OldActionReadback b.ironwood e.ironwood
  | .modern v _ => ModernSaplingReadback v.shielded.sapling e.sapling ∧
      ModernActionReadback v.shielded.orchard e.orchard ∧
      ModernActionReadback v.shielded.ironwood e.ironwood

end Zcash.Experimental.NU8.ShieldedState
