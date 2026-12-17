module

public import Zcash.Validation.Offline.Spec
public import Zcash.Pools.Offline.Exec

@[expose] public section

namespace Zcash.Validation.Offline

open Zcash.Primitives.Offline

inductive HeaderPreconditionError where
  | shape
  | parentMismatch
  | missingContext
  | arithmetic
  | work
  | pow
  deriving DecidableEq, BEq

inductive Error where
  | unsupported
  | invalidContext
  | historySeedMetadata
  | blockShape
  | amountRange
  | header (error : HeaderPreconditionError)
  | snapshot (error : Zcash.Pools.Transparent.Offline.Error)
  | state (error : Zcash.Pools.Offline.Error)
  deriving DecidableEq, BEq

/-- Build the explicit candidate footprint from a complete trusted seed. The
original snapshot is never modified, even when a later operation rejects. -/
def initialState (input : Input) (rows : Zcash.Pools.Transparent.UtxoTable) : Zcash.Pools.Offline.FoldState := {
  utxo := { rows := footprint rows input.transactions, spent := ∅, journalRev := [] }
  indices := input.indices
  sums := Zcash.Pools.Offline.zeroPools
  fees := 0
  contextsRev := []
}

/-- State-only preparation runs before the explicit native dispatch gate. -/
def prepareCore (input : Input) : Except Error Prepared := do
  if ¬ Supported input then .error .unsupported
  if ¬ SeedCoherent input then .error .invalidContext
  if ¬ BlockShape input then .error .blockShape
  let rows ← (Zcash.Pools.Transparent.Offline.loadRows input.parent.height.toNat ∅ input.snapshotRows).mapError Error.snapshot
  let _ ← (Zcash.Pools.Offline.addNullifiers ∅ (input.transactions.map (fun tx => tx.core.id))).mapError Error.state
  match input.transactions with
  | [] => .error .blockShape
  | coinbase :: ordinary =>
      let first ← (Zcash.Pools.Offline.prepareCoinbase (height input) (UInt32.ofNat input.header.time)
        (initialState input rows) coinbase).mapError Error.state
      let finalState ← (Zcash.Pools.Offline.prepareOrdinaryTransactions (height input) (UInt32.ofNat input.header.time)
        (outputOwners input) 1 first.state ordinary).mapError Error.state
      let pools := Zcash.Pools.Offline.childPools (height input).toNat input.pools finalState.sums finalState.fees
      if ¬ Zcash.Pools.Offline.ValidPools pools then .error .amountRange
      if ¬ Zcash.Accounting.ValidAmount true (pools.nsm - input.pools.nsm) then .error .amountRange
      pure {
        finalState
        coinbaseTransparent := first.transparentTotal
        coinbaseValue := first.outputValue
        childPools := pools
      }

/-- Establish all pure header/work and history metadata prerequisites before a
native primitive can be called. Opaque history-cache structure remains a
separate native adapter obligation. -/
def checkNativeDispatch (input : Input) (prepared : Prepared) : Except Error Unit := do
  if ¬ Zcash.Header.Offline.HeaderShape input.header then .error (.header .shape)
  if input.header.previousHash ≠ digestBytes input.parent.id then .error (.header .parentMismatch)
  let context ← match headerContext input prepared with
    | none => .error (.header .missingContext)
    | some context => pure context
  if ¬ Zcash.Header.Offline.ParentContextComplete input.header context then .error (.header .missingContext)
  if ¬ HeaderArithmetic input context then .error (.header .arithmetic)
  match Zcash.Header.Offline.targetWork input.header.bits with
  | none => .error (.header .work)
  | some _ =>
      if ¬ PowBound input then .error (.header .pow)
      if input.history.cache.isEmpty then .error .historySeedMetadata
      if input.history.size = 0 then .error .historySeedMetadata
      if input.history.height ≠ input.parent.height then .error .historySeedMetadata
      pure ()

/-- Native work is requested only after the retained state transition and its
independent pure dispatch prerequisites have both succeeded. -/
def prepare (input : Input) : Except Error Prepared := do
  let prepared ← prepareCore input
  let _ ← checkNativeDispatch input prepared
  pure prepared

/- A prepared certificate is not host-constructed: it retains the exact successful
preparation evaluation for this input and plan. Semantic consequences belong to Proofs. -/
structure PreparedCertificate (input : Input) where
  plan : Prepared
  prepared : prepare input = .ok plan

def prepareCertified (input : Input) : Except Error (PreparedCertificate input) :=
  match execution : prepare input with
  | .error error => .error error
  | .ok plan => .ok ⟨plan, execution⟩

end Zcash.Validation.Offline
