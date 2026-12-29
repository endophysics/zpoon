module

public import Zcash.Primitives.Groth16.Verifier.Exec
public import Zcash.Validation.Historical.SaplingGroth16.Comparison

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Pools.Sapling (SaplingCircuitKind)
open Zcash.Primitives Zcash.Primitives.Historical
open SaplingAuthorization (Occurrence)
open Zcash.Commitments.History (HashCall)
open Blake2b256.Batch (Reply Request)

/-- Both keys are tied to the immutable bytes selected for their role.
The Spend and Output IC vectors are not interchangeable. -/
structure Keys where
  spend : Groth16.SelectedKey .spend
  output : Groth16.SelectedKey .output

def Keys.get (keys : Keys) : (kind : SaplingCircuitKind) → Groth16.SelectedKey kind
  | .spend => keys.spend
  | .output => keys.output

abbrev Keys.Computed (keys : Keys) : ProofValidity :=
  fun kind inputs proof => Groth16.checkSaplingProof (keys.get kind) inputs proof = .ok ()

@[no_expose]
def Keys.verify (keys : Keys) : Verify keys.Computed Groth16.CheckError :=
  fun kind inputs proof =>
    match h : Groth16.checkSaplingProof (keys.get kind) inputs proof with
    | .error e => .error e
    | .ok () => .ok ⟨h⟩

abbrev Computed (keys : Keys) (source : Occurrence) := Inventory keys.Computed source
abbrev Error := ComparisonError Groth16.CheckError

/-- The standalone, receipt-independent local mode. No caller-supplied
public scalars, native Group coordinates or signature message are consumed. -/
@[no_expose]
def checkOriginal (keys : Keys) (source : Occurrence) :
    Except (InventoryError Groth16.CheckError) (Computed keys source) :=
  checkInventory keys.verify source

/-- The adopted local + comparison gate uses the existing native combined
batch receipt as an additional publication policy, not a proof of any
individual local result. A negative on either side cannot be rescued. -/
@[no_expose]
def check (keys : Keys) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) :
    Except Error (List (Sigma (Computed keys))) :=
  compareChecked keys.verify scope receipts

@[no_expose]
def finish (keys : Keys) (hash : Blake2b256.Interpretation) (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) (scope : MixedBlockValidation.Prepared)
    (receipts : List Receipt) (sprout : Option (MixedBlockValidation.SproutReady scope) := none) :
    Except Error MixedBlockValidation.Accepted := do
  let _ ← check keys scope receipts
  (MixedBlockValidation.finish hash sinsemilla pedersen scope receipts sprout).mapError .validation

/-- Both finishers use the same local gate before entering ordinary checked
completion, including its Script, V4, recovery, tree and history checks. -/
@[no_expose]
def finishM [Monad m] (keys : Keys) (exchange : List Request → m (List Reply))
    (history : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (notes : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (sapling : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt)
    (sprout : Option (MixedBlockValidation.SproutReady scope) := none) :
    m (Except Error MixedBlockValidation.Accepted) := do
  match check keys scope receipts with
  | .error e => pure (.error e)
  | .ok _ => return (← MixedBlockValidation.finishM exchange history notes sapling job noteJob scope receipts sprout)
      |>.mapError .validation

end Zcash.Validation.Historical.SaplingGroth16
