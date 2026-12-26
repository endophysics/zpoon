module

public import Zcash.Header.Wire.Exec
public import Zcash.Primitives.Equihash.Exec

@[expose] public section

namespace Zcash.Header.Equihash

open Zcash.Encoding.Fields

abbrev Profile := Zcash.Primitives.Equihash.Profile

/-- The original header interval through the nonce, not a reconstruction from DTO fields. -/
def fixedSpan (view : Wire.View) : Span :=
  ⟨view.span.start, view.span.start + Wire.fixedPrefixLength⟩

def fixedBytes (view : Wire.View) : ByteArray := (fixedSpan view).extract view.bytes

def solutionBytes (view : Wire.View) : ByteArray := view.solution.extract view.bytes

inductive Refusal where
  | verifier (cause : Zcash.Primitives.Equihash.Refusal)
  | framing (cause : DecodeError)
  deriving Repr

/-- Use a view retained from an exact block or header parse. Parameter selection takes place
    before slicing the backing buffer. The view's source provenance is carried by `Source`. -/
def verifyView (p : Profile) (budget : Nat) (view : Wire.View) : Except Refusal Bool :=
  if budget < p.count then .error (.verifier .budget)
  else if view.solution.length ≠ p.solutionBytes then .ok false
  else (Zcash.Primitives.Equihash.verifyProfile p budget (fixedBytes view) (solutionBytes view)).mapError .verifier

/-- Prefix reader for a block/header cursor. It preserves nonzero positions and the backing
    array and never includes the CompactSize field in the PoW input. -/
def verifyPrefix (n k budget : Nat) (cursor : Cursor) : Except Refusal Bool := do
  let some p := Zcash.Primitives.Equihash.Profile.select n k | throw (.verifier .unsupportedProfile)
  if budget < p.count then throw (.verifier .budget)
  let (view, _) ← (Wire.decodePrefix cursor).mapError .framing
  verifyView p budget view

/-- On the original bounded header view, the `equihashgen` input and solution fields obey
    the independent wire and solution relations, separate from target/difficulty. -/
def Source (p : Profile) (cursor : Cursor) (view : Wire.View) (next : Cursor) : Prop :=
  Wire.RawHeaderWireSpec cursor view next ∧
    Zcash.Primitives.Equihash.Valid p (fixedBytes view) (solutionBytes view)

end Zcash.Header.Equihash
