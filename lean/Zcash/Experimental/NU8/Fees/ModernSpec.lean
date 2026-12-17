module

public import Zcash.Transaction.V7.Shielded.ProjectionSpec
public import Zcash.Experimental.NU8.Zip219.RuleSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Fees
open Zcash.Encoding.Fields Zcash.Transaction.V7 Zcash.Accounting.PoolEffects

def delta (v : Envelope.View) (t : Nat) : Int := (v.join t).deltaValue

def isCB7 (v : Envelope.View) : Bool := v.effects.any (fun e => e.item.key.typeId == 1)

def Registry7 (v : Envelope.View) : Prop :=
  (∀ x ∈ v.deltas, x.item.key.typeId ≤ 6 ∧ x.item.key.variant = 0) ∧
  (∀ x ∈ v.effects, x.item.key.typeId ≤ 4 ∧ x.item.key.variant = 0) ∧
  (∀ x ∈ v.auths, x.item.key.typeId ≤ 4 ∧ x.item.key.typeId ≠ 1 ∧ x.item.key.variant = 0) ∧
  (∀ x ∈ v.deltas, x.item.key.typeId ≤ 4 → (v.join x.item.key.typeId).effect ≠ none) ∧
  (isCB7 v = false → delta v 1 = 0)

instance (v : Envelope.View) : Decidable (Registry7 v) := by unfold Registry7; infer_instance

def Fee7 (m : Int) (v : Envelope.View) : Prop :=
  if isCB7 v then 0 ≤ delta v 5 ∧ delta v 5 ≤ m
  else 0 ≤ -delta v 5 ∧ -delta v 5 ≤ m
instance (m v) : Decidable (Fee7 m v) := by unfold Fee7; infer_instance

def Removal7 (m : Int) (v : Envelope.View) : Prop := 0 ≤ -delta v 6 ∧ -delta v 6 ≤ m
instance (m v) : Decidable (Removal7 m v) := by unfold Removal7; infer_instance

def Balance7 (v : Envelope.View) : Prop :=
  (v.deltas.map (fun x => x.item.body)).sum = 0
instance (v) : Decidable (Balance7 v) := by unfold Balance7; infer_instance

structure Declared7 (m : Int) (c : Cursor) (v : Envelope.View) : Prop where
  wire : ∃ n, Envelope.ViewWireSpec c v n ∧ n.position = c.limit
  registry : Registry7 v
  fee : Fee7 m v
  removalRules : Removal7 m v
  balance : Balance7 v

def Transparent7 (v : Envelope.View) : Prop :=
  (v.join 0).effect = none ∧ (v.join 0).auth = none ∧ delta v 0 = 0
instance (v) : Decidable (Transparent7 v) := by unfold Transparent7; infer_instance

def ownedBalance {α} (x : Option (Shielded.Owned α)) : Int :=
  x.elim 0 (fun x => x.owner.balance)

def saplingFacts (p : Shielded.Projection) : Zip219.Facts :=
  match p.sapling with
  | none => ⟨7,p.envelope.header.branch,false,none,0,0,isCB7 p.envelope,none⟩
  | some s => ⟨7,p.envelope.header.branch,true,s.owner.physical,
      s.body.effects.spends.length,s.body.effects.outputs.length,isCB7 p.envelope,none⟩

def BundleRange7 (m : Int) (p : Shielded.Projection) : Prop :=
  -m ≤ ownedBalance p.sapling ∧ ownedBalance p.sapling ≤ m ∧
  0 ≤ ownedBalance p.orchard ∧ ownedBalance p.orchard ≤ m ∧
  -m ≤ ownedBalance p.ironwood ∧ ownedBalance p.ironwood ≤ m
instance (m p) : Decidable (BundleRange7 m p) := by unfold BundleRange7; infer_instance

def noSpends (x : Option (Shielded.Owned Shielded.Protocol.View)) : Prop :=
  match x with
  | none => True
  | some a => a.body.effects.flags.all (fun f => !Shielded.Protocol.enableSpends f) = true
instance (x) : Decidable (noSpends x) := by unfold noSpends; cases x <;> infer_instance

def enabled (flag : UInt8 → Bool) (x : Option (Shielded.Owned Shielded.Protocol.View)) : Bool :=
  x.any (fun a => a.body.effects.flags.any flag)

/-- Presence is determined by the paired effects, not by a nonzero delta.
Ironwood cross-address permission is not a monetary direction. -/
def BundleDirection7 (x : Option (Shielded.Owned Shielded.Protocol.View)) : Prop :=
  x.isNone = true ∨ enabled Shielded.Protocol.enableSpends x = true ∨
    enabled Shielded.Protocol.enableOutputs x = true

def Direction7 (p : Shielded.Projection) : Prop :=
  (isCB7 p.envelope = true ∨
    0 < p.sapling.elim 0 (fun s => s.body.effects.spends.length) ∨
    enabled Shielded.Protocol.enableSpends p.orchard = true ∨
    enabled Shielded.Protocol.enableSpends p.ironwood = true) ∧
  (0 < p.sapling.elim 0 (fun s => s.body.effects.outputs.length) ∨
    enabled Shielded.Protocol.enableOutputs p.orchard = true ∨
    enabled Shielded.Protocol.enableOutputs p.ironwood = true ∨ delta p.envelope 6 < 0) ∧
  (0 < ownedBalance p.sapling → 0 < p.sapling.elim 0 (fun s => s.body.effects.spends.length)) ∧
  (ownedBalance p.sapling < 0 → 0 < p.sapling.elim 0 (fun s => s.body.effects.outputs.length)) ∧
  (0 < ownedBalance p.orchard → enabled Shielded.Protocol.enableSpends p.orchard = true) ∧
  (ownedBalance p.orchard < 0 → enabled Shielded.Protocol.enableOutputs p.orchard = true) ∧
  (0 < ownedBalance p.ironwood → enabled Shielded.Protocol.enableSpends p.ironwood = true) ∧
  (ownedBalance p.ironwood < 0 → enabled Shielded.Protocol.enableOutputs p.ironwood = true) ∧
  (isCB7 p.envelope = true →
    p.sapling.elim 0 (fun s => s.body.effects.spends.length) = 0 ∧
      noSpends p.orchard ∧ noSpends p.ironwood)
instance (p) : Decidable (Direction7 p) := by unfold Direction7; infer_instance

def Linked7 (v : Envelope.View) (p : Shielded.Projection) : Prop :=
  p.envelope = v ∧ ownedBalance p.sapling = delta v 2 ∧
  ownedBalance p.orchard = delta v 3 ∧ ownedBalance p.ironwood = delta v 4
instance (v p) : Decidable (Linked7 v p) := by unfold Linked7; infer_instance

structure Bound7 (m : Int) (c : Cursor) (v : Envelope.View) (p : Shielded.Projection) : Prop where
  transparent : Transparent7 v
  source : Shielded.Source c p
  budget : (Shielded.Budget.mk (Envelope.Budget.forCursor c) c.remaining).Allows p
  linked : Linked7 v p
  policy : Zip219.Permitted true (saplingFacts p)
  range : BundleRange7 m p
  direction : Direction7 p
  bundles : BundleDirection7 p.orchard ∧ BundleDirection7 p.ironwood

def flows7 (p : Shielded.Projection) : Contributions :=
  ⟨Flow.ofBalance 0, Flow.ofBalance 0, Flow.ofBalance (ownedBalance p.sapling),
    Flow.ofBalance (ownedBalance p.orchard), Flow.ofBalance (ownedBalance p.ironwood)⟩

end Zcash.Experimental.NU8.Fees
