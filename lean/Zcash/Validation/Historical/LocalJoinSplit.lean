module

public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Validation.Historical.JoinSplitPlan.LocalAuthorization
public import Zcash.Validation.Historical.JoinSplitPlan.Ed25519

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open JoinSplitPlan (LocalSignatureMode Ed25519Adapter)
open Zcash.Primitives.Historical (Job Receipt)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Pools.Sapling.NoteTree (Pedersen)
open Zcash.Primitives.Blake2b256.Batch (Reply Request)
open Zcash.Commitments.History (HashCall)

/-- The selected actor uses this gate before passing the exact vector on to
Script enrichment and the maintained mixed finisher. Only the signature rows
are replaced; no proof, tree, or recovery meaning is supplied here. -/
def localSignatureReceipts (mode : LocalSignatureMode) (scope : Prepared) (supplied : List Receipt)
    (jobs : List Job := scope.prepared.jobs) : Except Error (List Receipt) :=
  (JoinSplitPlan.normalizeSignatures Ed25519Adapter.verify mode scope.prepared
    scope.commitments.projection supplied jobs).mapError .joinSplitInputs

/-- The selected pure route runs the same operation before ordinary
completion. Existing callers of `finish` keep the old native behavior. -/
@[no_expose]
def finishLocalSignatures (mode : LocalSignatureMode) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (sinsemilla : Sinsemilla) (pedersen : Pedersen) (scope : Prepared) (supplied : List Receipt)
    (sprout : Option (SproutReady scope) := none) : Except Error Accepted := do
  let receipts ← localSignatureReceipts mode scope supplied
  match sprout with
  | none => finish blake sinsemilla pedersen scope receipts
  | some ready => finishSprout blake sinsemilla pedersen scope ready receipts

@[no_expose]
def finishLocalSignaturesM [Monad m] (mode : LocalSignatureMode)
    (exchange : List Request → m (List Reply))
    (history : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (note : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (sapling : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : Prepared) (supplied : List Receipt)
    (sprout : Option (SproutReady scope) := none) : m (Except Error Accepted) :=
  match localSignatureReceipts mode scope supplied with
  | .error e => pure (.error e)
  | .ok receipts => match sprout with
    | none => finishM exchange history note sapling job noteJob scope receipts
    | some ready => finishSproutM exchange history note sapling job noteJob scope ready receipts

end Zcash.Validation.Historical.MixedBlockValidation
