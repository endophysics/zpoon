module

public import Zcash.Pools.Transparent.Types

@[expose] public section

namespace Zcash.Primitives.Transparent

open Zcash.Types Zcash.Pools.Transparent

/-- An interpreted SHA-256 operation over the exact committed preimage. -/
abbrev StateRootPrimitive := ByteArray → Hash32 → Prop

/-- Exact inputs to the seeded NU5 script operation. The ordered previous
outputs are transaction-wide: a v5 signature can depend on all of them. -/
structure ScriptRequest where
  binding : Binding
  rawTransaction : ByteArray
  txIndex : UInt32
  inputIndex : UInt32
  previousOutputs : List Output

/-- Fixed P2SH and CHECKLOCKTIMEVERIFY interpretation at the native boundary.
A provider premise is not implied by the mere presence of a success byte. -/
abbrev ScriptPrimitive := ScriptRequest → Prop

end Zcash.Primitives.Transparent
