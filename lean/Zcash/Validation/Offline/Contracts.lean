module

public import Zcash.Primitives.Offline.Contracts

@[expose] public section

namespace Zcash.Validation.Offline

open Zcash.Primitives.Offline
open Zcash.Types (Hash32)

/-- Aggregate receipt state is a validation-level relation over independently
specified primitive outputs. No default hash or frontier stands in for missing work. -/
structure Summary where
  headerHash : Option Hash32
  equihash : Bool
  merkleRoot : Option Hash32
  sigops : Nat
  sapling : Option NoteReceipt
  orchard : Option NoteReceipt
  ironwood : Option NoteReceipt
  history : Option HistoryReceipt
  authData : Option Hash32
  commitment : Option Hash32

def emptySummary : Summary := ⟨none, false, none, 0, none, none, none, none, none, none⟩

def recordReceipt (before : Summary) (output : PrimitiveOutput) : Summary :=
  match output with
  | .headerHash hash => { before with headerHash := some hash }
  | .equihash _ => { before with equihash := true }
  | .transactionMerkleRoot root => { before with merkleRoot := some root }
  | .transparent legacy p2sh => { before with sigops := before.sigops + legacy + p2sh }
  | .note .sapling note => { before with sapling := some note }
  | .note .orchard note => { before with orchard := some note }
  | .note .ironwood note => { before with ironwood := some note }
  | .history history => { before with history := some history }
  | .authData root => { before with authData := some root }
  | .blockCommitment root => { before with commitment := some root }
  | _ => before

/-- All jobs and results occur exactly once in their bound, canonical order. -/
inductive ReceiptsCover (input : Input) : Summary → List Job → List Receipt → Summary → Prop where
  | nil (summary : Summary) : ReceiptsCover input summary [] [] summary
  | cons {before after : Summary} {job : Job} {jobs : List Job} {receipt : Receipt} {receipts : List Receipt} :
      ReceiptFor (primitiveContext input) job receipt →
        ReceiptsCover input (recordReceipt before receipt.output) jobs receipts after →
          ReceiptsCover input before (job :: jobs) (receipt :: receipts) after

/-- Correctness of the actual foreign provider, scoped to its successful calls;
it does not assert that arbitrary forged, well-shaped receipts are true. -/
def ForeignContracts (input : Input) (provider : Job → Option PrimitiveOutput)
    (meaning : Input → Job → PrimitiveOutput → Prop) : Prop :=
  ∀ job output, provider job = some output → meaning input job output

/-- The effectful driver must retain original-input/provider provenance. -/
def ReceiptsFrom (provider : Job → Option PrimitiveOutput) (receipts : List Receipt) : Prop :=
  ∀ receipt ∈ receipts, provider receipt.job = some receipt.output

end Zcash.Validation.Offline
