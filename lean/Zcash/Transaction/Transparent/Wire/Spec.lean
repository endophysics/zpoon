module

public import Zcash.Encoding.Fields.CompositionSpec
public import Zcash.Encoding.Words.Spec

@[expose] public section

namespace Zcash.Transaction.Transparent.Wire

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

/-- A transparent input after opaque script materialization. -/
structure Input where
  previousOutput : OutPoint
  scriptSig : ByteArray
  sequence : UInt32
deriving DecidableEq

/-- A transparent output after opaque script materialization. -/
structure Output where
  value : Int
  scriptPubKey : ByteArray
deriving DecidableEq

/-- An input whose script remains an exact range of the source bytes. -/
structure InputView where
  previousOutput : OutPoint
  scriptSig : Span
  sequence : UInt32
deriving DecidableEq

/-- An output whose script remains an exact range of the source bytes. -/
structure OutputView where
  value : Int
  scriptPubKey : Span
deriving DecidableEq

def InputView.wireLength (input : InputView) : Nat :=
  40 + compactSizeWidth input.scriptSig.length + input.scriptSig.length

def OutputView.wireLength (output : OutputView) : Nat :=
  8 + compactSizeWidth output.scriptPubKey.length + output.scriptPubKey.length


def InputView.materialize (bytes : ByteArray) (input : InputView) : Input :=
  { previousOutput := input.previousOutput
    scriptSig := input.scriptSig.extract bytes
    sequence := input.sequence }

def OutputView.materialize (bytes : ByteArray) (output : OutputView) : Output :=
  { value := output.value
    scriptPubKey := output.scriptPubKey.extract bytes }

/-- Independent ordered grammar for one transparent input. -/
def InputWireSpec (cursor : Cursor) (input : InputView) (next : Cursor) : Prop :=
  ∃ afterHash afterIndex afterScript,
    Hash32WireSpec cursor input.previousOutput.hash afterHash ∧
    UInt32WireSpec afterHash input.previousOutput.index afterIndex ∧
    VarBytesSpec afterIndex input.scriptSig afterScript ∧
    UInt32WireSpec afterScript input.sequence next

/-- Independent ordered grammar for one transparent output. This reuses the
raw framing relation, so negative signed-i64 values remain representable at
this layer. -/
def OutputWireSpec (cursor : Cursor) (output : OutputView) (next : Cursor) : Prop :=
  RawOutputSpec cursor
    { value := output.value, script := output.scriptPubKey, next }

/-- The encoder domain of a transparent input concerns only its script length. -/
def Input.WellFormed (input : Input) : Prop := input.scriptSig.size ≤ maxCompactSize64

instance (input : Input) : Decidable input.WellFormed :=
  inferInstanceAs (Decidable (input.scriptSig.size ≤ maxCompactSize64))

/-- The raw signed amount and script length must both fit their representations. -/
def Output.WellFormed (output : Output) : Prop :=
  I64InRange output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64

instance (output : Output) : Decidable output.WellFormed :=
  inferInstanceAs (Decidable (I64InRange output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64))

end Zcash.Transaction.Transparent.Wire
