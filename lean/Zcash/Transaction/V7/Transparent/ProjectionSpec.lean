module

public import Zcash.Transaction.V7.Transparent.Spec
public import Zcash.Transaction.V7.Envelope.Payload

@[expose] public section

namespace Zcash.Transaction.V7.Transparent
open Zcash.Encoding.Fields

abbrev Occurrence (α : Type) := Nat × Envelope.Located α

structure Owner where
  envelope : Envelope.View
  effect : Occurrence Span
  auth : Option (Occurrence Span)
  delta : Option (Occurrence Int)
  deriving DecidableEq

def Owner.key (o : Owner) := o.effect.2.item.key
def Owner.effectCursor (o : Owner) := Envelope.payloadCursor o.envelope o.effect.2
def Owner.authCursor (o : Owner) := o.auth.map (fun x => Envelope.payloadCursor o.envelope x.2)
def Owner.physical (o : Owner) := o.delta.map (·.2.item.body)
def Owner.balance (o : Owner) := o.physical.getD 0
def Owner.coinbase (o : Owner) := (o.envelope.join 1).effect.isSome

def Owner.Original (v : Envelope.View) (o : Owner) :=
  (v.join 0).variant = some 0 ∧ o.envelope = v ∧ (v.join 0).effect = some o.effect ∧
  (v.join 0).auth = o.auth ∧ (v.join 0).delta = o.delta

structure Owned where
  owner : Owner
  body : View
  deriving DecidableEq

inductive Selection where
  | absent
  | opaque (variant : Nat)
  | projected (bundle : Owned)
  deriving DecidableEq

def SelectionSpec (v : Envelope.View) : Selection → Prop
  | .absent => (v.join 0).variant = none
  | .opaque k => (v.join 0).variant = some k ∧ k ≠ 0
  | .projected x => x.owner.Original v ∧ BodySpec x.owner.effectCursor x.owner.authCursor x.body

structure Projection where
  envelope : Envelope.View
  selection : Selection
  deriving DecidableEq

structure Source (c : Cursor) (p : Projection) : Prop where
  envelope : ∃ n, Envelope.ViewWireSpec c p.envelope n ∧ n.position = c.limit
  selection : SelectionSpec p.envelope p.selection

structure Budget where
  outer : Envelope.Budget
  items : Nat
  deriving DecidableEq

def Selection.cost : Selection → Nat
  | .projected x => x.body.effects.cost
  | _ => 0

def Budget.Allows (b : Budget) (p : Projection) := b.outer.Allows p.envelope ∧ p.selection.cost ≤ b.items
def Budget.Extends (large small : Budget) := large.outer.Extends small.outer ∧ small.items ≤ large.items

end Zcash.Transaction.V7.Transparent
