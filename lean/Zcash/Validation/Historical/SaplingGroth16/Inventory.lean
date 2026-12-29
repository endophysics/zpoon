module

public import Zcash.Pools.Sapling.CircuitInputs
public import Zcash.Validation.Historical.RedJubjub.Route

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Encoding.Fields (Span)
open Zcash.Pools.Sapling (SaplingCircuitKind)
open SaplingAuthorization (Occurrence Rows)

abbrev ProofValidity := (kind : SaplingCircuitKind) → kind.Inputs → ByteArray → Prop

abbrev Verify (valid : ProofValidity) (ε : Type) :=
  (kind : SaplingCircuitKind) → (inputs : kind.Inputs) → (proof : ByteArray) →
    Except ε (PLift (valid kind inputs proof))

inductive InventoryError (ε : Type) where
  | signature (error : RedJubjub.Error)
  | shape (kind : SaplingCircuitKind) (ordinal : Nat)
  | proof (kind : SaplingCircuitKind) (ordinal : Nat) (error : ε)

/-- The order and multiplicity of the proof spans are identical to the
original wire inventory, including distinct spans with equal contents. -/
abbrev ProofRows (valid : ProofValidity) (raw : ByteArray) (kind : SaplingCircuitKind)
    (inputs : List kind.Inputs) (proofs : List Span) : Prop :=
  Rows (fun i span => valid kind i (span.extract raw)) inputs proofs

@[no_expose]
def checkRows {valid : ProofValidity} {ε : Type} (verify : Verify valid ε)
    (raw : ByteArray) (kind : SaplingCircuitKind) (ordinal : Nat) :
    (inputs : List kind.Inputs) → (spans : List Span) →
    Except (InventoryError ε) (PLift (ProofRows valid raw kind inputs spans))
  | [], [] => .ok ⟨.nil⟩
  | i :: inputs, p :: spans => do
    let head ← (verify kind i (p.extract raw)).mapError (.proof kind ordinal)
    let tail ← checkRows verify raw kind (ordinal + 1) inputs spans
    return ⟨.cons head.down tail.down⟩
  | _, _ => .error (.shape kind ordinal)

structure Inventory (valid : ProofValidity) (source : Occurrence) where
  signatures : RedJubjub.Checked source
  spends : ProofRows valid source.transaction.bytes .spend signatures.plan.spends source.component.spendProofs
  outputs : ProofRows valid source.transaction.bytes .output signatures.plan.outputs source.component.outputProofs

/-- This computation has no native receipt, proof verdict, key or input hints.
Both family inventories and the binding signature are checked even at zero
balance; an output-only bundle has an empty Spend inventory, not an empty check. -/
@[no_expose]
def checkInventory {valid : ProofValidity} {ε : Type} (verify : Verify valid ε)
    (source : Occurrence) : Except (InventoryError ε) (Inventory valid source) := do
  let signatures ← (RedJubjub.checkOriginal source).mapError .signature
  let spends ← checkRows verify source.transaction.bytes .spend 0 signatures.plan.spends source.component.spendProofs
  let outputs ← checkRows verify source.transaction.bytes .output 0 signatures.plan.outputs source.component.outputProofs
  return ⟨signatures, spends.down, outputs.down⟩

end Zcash.Validation.Historical.SaplingGroth16
