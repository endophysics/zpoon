module

public import Zcash.Experimental.NU8.Zip219.Facts
public import Zcash.Transaction.V7.Shielded.ProjectionSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Zip219
open Zcash.Encoding.Fields Zcash.Transaction.V7

abbrev SaplingEntry := Shielded.Owned Shielded.Sapling.View

def supportedSapling (v : Envelope.View) : Prop :=
  (v.join 2).variant = none ∨ (v.join 2).variant = some 0

/-- Interpret the selected Sapling effect and authorization data on this exact
envelope, without constraining the bodies of bundles unrelated to ZIP 219. -/
def ModernFields (v : Envelope.View) (s : Option SaplingEntry) (f : Facts) : Prop :=
  f.version = 7 ∧ f.branch = v.header.branch ∧ f.legacyInputs = none ∧
  (f.coinbase = true ↔ ∃ e ∈ v.effects, e.item.key.typeId = 1) ∧
  match s with
  | none => f.present = false ∧ f.physical = none ∧ f.spends = 0 ∧ f.outputs = 0
  | some x => f.present = true ∧ f.physical = x.owner.physical ∧
      f.spends = x.body.effects.spends.length ∧ f.outputs = x.body.effects.outputs.length

def Source7 (c : Cursor) (f : Facts) : Prop :=
  ∃ v n s, Envelope.ViewWireSpec c v n ∧ n.position = c.limit ∧ supportedSapling v ∧
    Shielded.SelectionSpec v 2 Shielded.Sapling.BodySpec s ∧
    Shielded.cost Shielded.saplingCost s ≤ c.remaining ∧ ModernFields v s f

end Zcash.Experimental.NU8.Zip219
