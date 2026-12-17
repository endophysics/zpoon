module

public import Zcash.Validation.Historical.ActionAuthorizationSpec

@[expose] public section

namespace Zcash.Validation.Historical.SaplingAuthorization

open Zcash.Encoding.Fields Zcash.Primitives.Historical Zcash.Pools.Sapling

/-- The selected original transaction owns a single backing buffer. The job
binds its index, the parent and the complete ordered spent-output vector. -/
structure Occurrence where
  job : Job
  transaction : ActionAuthorization.TxView
  balance : Int
  balanceSpan : Span
  bindingSig : Span

def componentOf : ActionAuthorization.TxView → WireV5.View
  | .v5 view => view.sapling
  | .v6 view => view.sapling

def Occurrence.component (source : Occurrence) : WireV5.View := componentOf source.transaction

def Occurrence.bindingSignature (source : Occurrence) : ByteArray :=
  source.bindingSig.extract source.transaction.bytes

end Zcash.Validation.Historical.SaplingAuthorization
