module

public import Zcash.Transaction.V7.Shielded.Spec
public import Zcash.Transaction.V7.Envelope.Payload

@[expose] public section

namespace Zcash.Transaction.V7.Shielded
open Zcash.Encoding.Fields

abbrev Occurrence (α : Type) := Nat × Envelope.Located α

/-- The immutable envelope is shared, not copied. Ordinals are map-local. -/
structure Owner where
  envelope : Envelope.View
  effect : Occurrence Span
  auth : Occurrence Span
  delta : Option (Occurrence Int)
  deriving DecidableEq

def Owner.key (o : Owner) := o.effect.2.item.key
def Owner.effectCursor (o : Owner) := Envelope.payloadCursor o.envelope o.effect.2
def Owner.authCursor (o : Owner) := Envelope.payloadCursor o.envelope o.auth.2
def Owner.physical (o : Owner) := o.delta.map (·.2.item.body)
def Owner.balance (o : Owner) := o.physical.getD 0

structure Owned (α : Type) where
  owner : Owner
  body : α
  deriving DecidableEq

/-- Original role-specific lookups. The envelope's strict ordering and variant
agreement turn these into indexed, unique source witnesses. -/
def Owner.Original (v : Envelope.View) (t : Nat) (o : Owner) :=
  (v.join t).variant = some 0 ∧ o.envelope = v ∧
  (v.join t).effect = some o.effect ∧ (v.join t).auth = some o.auth ∧ (v.join t).delta = o.delta

def SelectionSpec {α : Type} (v : Envelope.View) (t : Nat) (R : Cursor → Cursor → α → Prop) :
    Option (Owned α) → Prop
  | none => (v.join t).variant ≠ some 0
  | some x => x.owner.Original v t ∧ R x.owner.effectCursor x.owner.authCursor x.body

structure Projection where
  envelope : Envelope.View
  sapling : Option (Owned Sapling.View)
  orchard : Option (Owned Protocol.View)
  ironwood : Option (Owned Protocol.View)
  deriving DecidableEq

def Projection.protocol (p : Projection) : Pool → Option (Owned Protocol.View)
  | .orchard => p.orchard
  | .ironwood => p.ironwood

def Understood (k : Envelope.Key) :=
  k.variant = 0 ∧ (k.typeId = 2 ∨ k.typeId = 3 ∨ k.typeId = 4)
instance (k) : Decidable (Understood k) := by unfold Understood; infer_instance

def opaqueEntries {α} (xs : List (Envelope.Located α)) : List (Occurrence α) :=
  xs.zipIdx.filterMap fun (x,i) => if Understood x.item.key then none else some (i,x)

structure Remainder where
  deltas : List (Occurrence Int)
  effects : List (Occurrence Span)
  auths : List (Occurrence Span)

def Projection.remainder (p : Projection) : Remainder :=
  ⟨opaqueEntries p.envelope.deltas, opaqueEntries p.envelope.effects, opaqueEntries p.envelope.auths⟩

structure Source (c : Cursor) (p : Projection) : Prop where
  envelope : ∃ n, Envelope.ViewWireSpec c p.envelope n ∧ n.position = c.limit
  sapling : SelectionSpec p.envelope 2 Sapling.BodySpec p.sapling
  orchard : SelectionSpec p.envelope 3 (Protocol.BodySpec .orchard) p.orchard
  ironwood : SelectionSpec p.envelope 4 (Protocol.BodySpec .ironwood) p.ironwood

/-- Charge one item per effect. Its authorization lists have no independently
chosen lengths: at most two list entries per charged item plus one binding per pair. -/
structure Budget where
  outer : Envelope.Budget
  items : Nat
  deriving DecidableEq

def saplingCost (v : Sapling.View) := v.effects.cost
def protocolCost (v : Protocol.View) := v.effects.actions.length

def cost {α} (f : α → Nat) (x : Option (Owned α)) : Nat := x.elim 0 (fun y => f y.body)

def Projection.items (p : Projection) :=
  cost saplingCost p.sapling + cost protocolCost p.orchard + cost protocolCost p.ironwood

def Budget.Allows (b : Budget) (p : Projection) := b.outer.Allows p.envelope ∧ p.items ≤ b.items

def Budget.Extends (large small : Budget) := large.outer.Extends small.outer ∧ small.items ≤ large.items

end Zcash.Transaction.V7.Shielded
