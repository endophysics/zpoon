module

public import Zcash.Pools.Orchard.WireV5.Spec
public import Zcash.Transaction.V5.Spec

@[expose] public section

namespace Zcash.Transaction.V6

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools

/-- The ZIP 229 transaction version-group discriminator. -/
def nu6GroupId : UInt32 := 0xd884b698

/-- Exact representation selection, independent of branch/context admission. -/
def SelectsV6 (version : VersionWord.Word) (groupId : UInt32) : Prop :=
  version.overwintered = true ∧ version.raw = 6 ∧ groupId = nu6GroupId

instance (version : VersionWord.Word) (groupId : UInt32) : Decidable (SelectsV6 version groupId) := by
  unfold SelectsV6
  infer_instance

/-- The physical V5 front plus the independently serialized Ironwood component. -/
structure Value where
  common : V5.Value
  ironwood : Orchard.WireV5.Value
  deriving DecidableEq

/-- One original source interval.  `common` ends after Orchard; `stop` includes
its following Ironwood component. -/
structure View where
  common : V5.View
  ironwood : Orchard.WireV5.View
  stop : Nat
  deriving DecidableEq

namespace View

def cursor (view : View) : Cursor := view.common.cursor

def span (view : View) : Span := ⟨view.common.span.start, view.stop⟩

def bytes (view : View) : ByteArray := view.cursor.bytes

def version (view : View) : VersionWord.Word := view.common.version

def groupId (view : View) : UInt32 := view.common.groupId

def branchId (view : View) : UInt32 := view.common.branchId

def lockTime (view : View) : UInt32 := view.common.lockTime

def expiryHeight (view : View) : UInt32 := view.common.expiryHeight

def inputs (view : View) : List Transparent.Wire.InputView := view.common.inputs

def outputs (view : View) : List Transparent.Wire.OutputView := view.common.outputs

def sapling (view : View) : Sapling.WireV5.View := view.common.sapling

def orchard (view : View) : Orchard.WireV5.View := view.common.orchard

def versionSpan (view : View) : Span := view.common.versionSpan

def groupSpan (view : View) : Span := view.common.groupSpan

def branchSpan (view : View) : Span := view.common.branchSpan

def lockSpan (view : View) : Span := view.common.lockSpan

def expirySpan (view : View) : Span := view.common.expirySpan

def next (view : View) : Cursor := { view.cursor with position := view.stop }

def replaceSource (view : View) (replacement : Cursor) : View :=
  { view with common := view.common.replaceSource replacement }

def materialize (view : View) : Value :=
  { common := view.common.materialize
    ironwood := view.ironwood.materialize view.bytes }

end View

/-- Operational limits for each independently counted physical component. -/
structure Budget where
  inputs : Nat
  outputs : Nat
  spends : Nat
  saplingOutputs : Nat
  actions : Nat
  orchardProofBytes : Nat
  ironwoodActions : Nat
  ironwoodProofBytes : Nat
  deriving DecidableEq

namespace Budget

def forCursor (cursor : Cursor) : Budget where
  inputs := cursor.remaining / 41
  outputs := cursor.remaining / 9
  spends := cursor.remaining / 96
  saplingOutputs := cursor.remaining / 756
  actions := cursor.remaining / 820
  orchardProofBytes := cursor.remaining
  ironwoodActions := cursor.remaining / 820
  ironwoodProofBytes := cursor.remaining

def common (budget : Budget) : V5.Budget :=
  ⟨budget.inputs, budget.outputs, budget.spends, budget.saplingOutputs,
    budget.actions, budget.orchardProofBytes⟩

def Allows (budget : Budget) (view : View) : Prop :=
  budget.common.Allows view.common ∧
    view.ironwood.actions.length ≤ budget.ironwoodActions ∧
      view.ironwood.proofLength ≤ budget.ironwoodProofBytes

/-- Componentwise larger operational caps preserve an already admitted view. -/
theorem Allows.mono {small large : Budget} {view : View} (allowed : small.Allows view)
    (inputs : small.inputs ≤ large.inputs) (outputs : small.outputs ≤ large.outputs)
    (spends : small.spends ≤ large.spends) (saplingOutputs : small.saplingOutputs ≤ large.saplingOutputs)
    (actions : small.actions ≤ large.actions)
    (orchardProofBytes : small.orchardProofBytes ≤ large.orchardProofBytes)
    (ironwoodActions : small.ironwoodActions ≤ large.ironwoodActions)
    (ironwoodProofBytes : small.ironwoodProofBytes ≤ large.ironwoodProofBytes) :
    large.Allows view := by
  obtain ⟨common, ironwoodActions', ironwoodProofBytes'⟩ := allowed
  obtain ⟨i, o, s, so, a, p⟩ := common
  exact ⟨⟨Nat.le_trans i inputs, Nat.le_trans o outputs, Nat.le_trans s spends,
    Nat.le_trans so saplingOutputs, Nat.le_trans a actions, Nat.le_trans p orchardProofBytes⟩,
    Nat.le_trans ironwoodActions' ironwoodActions,
    Nat.le_trans ironwoodProofBytes' ironwoodProofBytes⟩

end Budget

inductive Error where
  | envelope (error : Envelope.Error)
  | unsupported (envelope : Envelope.Value)
  | malformed (error : DecodeError)
  | resourceRefused
  deriving Repr, DecidableEq

/-- The V5 physical front is followed by a distinct, independently counted
Orchard-protocol component for Ironwood. -/
def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.cursor = cursor ∧ view.span.start = cursor.position ∧
  ∃ middle, V5.FrontWireSpec cursor view.common middle ∧
    SelectsV6 view.version view.groupId ∧
      Orchard.WireV5.ViewWireSpec middle view.ironwood next ∧ view.stop = next.position

def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ view.materialize = value

/-- Checked writer condition.  The V5-shaped common bytes are intentionally
physical only: their V5 selector is not used for V6. -/
def Value.WellFormed (value : Value) : Prop :=
  SelectsV6 value.common.version value.common.groupId ∧
    value.common.FrontWellFormed ∧ value.ironwood.WellFormed

instance (value : Value) : Decidable value.WellFormed := by
  unfold Value.WellFormed
  infer_instance

end Zcash.Transaction.V6
