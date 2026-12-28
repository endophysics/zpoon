module

public import Zcash.Validation.Historical.SaplingV4Meaning

public section

open Zcash.Encoding.Fields Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Blake2b256 Zcash.Primitives.Historical
open Zcash.Validation.Historical
open SaplingV4

-- A checked receipt exposes the ZIP 243 message and every original V4 Spend
-- call, with the selected row's own anchor and the original proof/signature
-- slices. These facts do not require extraction or batch soundness.
example (prepared : Prepared) (projection : MixedBlockProjection.Projection)
    (raw : ByteArray) (source : Occurrence) (receipt : Receipt)
    (original : source.Original prepared projection raw)
    (selected : select prepared projection receipt.job = some source)
    (checked : checkOne hash prepared projection receipt = .ok ()) :
    ∃ (plan : SaplingAuthorization.Plan) (observed : SaplingV4Batch),
      receipt.saplingV4Authorization = some observed ∧
      Zcash.Transaction.SignatureDigest.V4.DigestSpec hash source.transaction source.context plan.message ∧
      (∀ (index : Nat) (i : SpendInputs), plan.spends[index]? = some i →
        ∃ row : WireV4.Spend.View, source.transaction.spends[index]? = some row ∧
          decodeBase row.anchor = some i.anchor ∧
          observed.spends[index]? = some (spendCall raw i row)) := by
  obtain ⟨plan, derived, exactReceipt, _⟩ := checkOne_plan original selected checked
  refine ⟨plan, batch plan source, exactReceipt, derived.message, ?_⟩
  intro index i atInput
  obtain ⟨row, atRow, fields, called⟩ := derived.spendAt atInput
  exact ⟨row, atRow, fields.anchor, by simpa only [original.bytes] using called⟩
