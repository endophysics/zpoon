module

public import Zcash.Validation.Historical.NativeSpec
public import Zcash.Validation.Historical.Integration

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Primitives.Historical

/-- Premise supplied at the external boundary, explicitly scoped to the actual
block/parent/profile and to successful receipts for requested jobs. Checks of
job order, exact coverage, binding and field shapes are Lean's responsibility. -/
def HistoricalProviderContract (primitives : HistoricalPrimitives) (raw : ByteArray)
    (before : State) (block : Block) (prepared : Prepared) (receipts : List Receipt) : Prop :=
  CryptoProvider (SourceNativeJob primitives (nextNativeContext raw before block prepared.era)) prepared receipts


private theorem exact_shapes_native_meanings (primitives : HistoricalPrimitives) (context : NativeBlockContext)
    (prepared : Prepared) (jobs : List Job) (receipts : List Receipt)
    (shapes : ExactNativeReceiptShapes prepared jobs receipts)
    (meaning : ∀ job receipt, job ∈ jobs → receipt ∈ receipts →
      SuccessfulNativeReceipt job receipt → SourceNativeJob primitives context job receipt) :
    ExactNativeMeanings primitives context prepared jobs receipts := by
  induction jobs generalizing receipts with
  | nil => cases receipts <;> simp_all [ExactNativeReceiptShapes, ExactNativeMeanings]
  | cons job jobs tail =>
      cases receipts with
      | nil => simp [ExactNativeReceiptShapes] at shapes
      | cons receipt receipts =>
          exact ⟨shapes.1, meaning job receipt (by simp) (by simp) shapes.1.1,
            tail receipts shapes.2 (fun job receipt required provided valid =>
              meaning job receipt (List.mem_cons_of_mem _ required) (List.mem_cons_of_mem _ provided) valid)⟩

theorem native_meanings_from_exact_shapes (primitives : HistoricalPrimitives) (raw : ByteArray)
    (before : State) (block : Block) (prepared : Prepared) (receipts : List Receipt)
    (shapes : ExactNativeReceiptShapes prepared prepared.jobs receipts)
    (provider : HistoricalProviderContract primitives raw before block prepared receipts) :
    ExactNativeMeanings primitives (nextNativeContext raw before block prepared.era) prepared prepared.jobs receipts :=
  exact_shapes_native_meanings _ _ prepared prepared.jobs receipts shapes provider

end Zcash.Validation.Historical
