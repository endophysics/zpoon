module

public import Zcash.Primitives.Groth16.Verifier
public import Zcash.Validation.Historical.SaplingGroth16.Route
import all Zcash.Validation.Historical.SaplingGroth16.Route
public import Zcash.Validation.Historical.SaplingGroth16.ComparisonProofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful)
open Zcash.Commitments.History (HashCall)
open SaplingAuthorization (Occurrence Rows)

abbrev Keys.Valid (keys : Keys) : ProofValidity :=
  fun kind => Groth16.SaplingProofEquation (keys.get kind)

abbrev Checked (keys : Keys) (source : Occurrence) := Inventory keys.Valid source

private theorem equationsAt {keys : Keys} {raw kind inputs spans}
    (rows : ProofRows keys.Computed raw kind inputs spans) : ProofRows keys.Valid raw kind inputs spans := by
  induction rows with
  | nil => exact .nil
  | cons h _ ih => exact .cons (Groth16.checkSaplingProof_iff.mp h) ih

/-- Refine the locally computed successful rows to independent equations,
with the same plan, bytes, key family and ordered spans. Kept in the proof
leaf so the runtime imports only the executable verifier. -/
@[no_expose]
def Computed.equations {keys : Keys} {source : Occurrence} (checked : Computed keys source) : Checked keys source :=
  ⟨checked.signatures, equationsAt checked.spends, equationsAt checked.outputs⟩

/-- The gate ran on the same prepared scope and receipts eventually
installed by checked completion. This carries no native proof meaning. -/
structure Finished (keys : Keys) (scope : MixedBlockValidation.Prepared) (result : MixedBlockValidation.Accepted) : Prop where
  scope_eq : result.checked.scope = scope
  checked : ∃ checked, check keys scope result.receipts = .ok checked

theorem finish_sound {keys hash sinsemilla pedersen scope receipts result}
    {sprout : Option (MixedBlockValidation.SproutReady scope)}
    (ok : finish keys hash sinsemilla pedersen scope receipts sprout = .ok result) :
    Finished keys scope result ∧ MixedBlockValidation.finish hash sinsemilla pedersen scope receipts sprout = .ok result := by
  cases hc : check keys scope receipts with
  | error e => simp [finish, hc, bind, Except.bind] at ok
  | ok checked =>
    cases hf : MixedBlockValidation.finish hash sinsemilla pedersen scope receipts sprout with
    | error e => simp [finish, hc, hf, bind, Except.bind, Except.mapError] at ok
    | ok accepted =>
      have eq : accepted = result := by simpa [finish, hc, hf, bind, Except.bind, Except.mapError] using ok
      subst accepted
      obtain ⟨_, _, _, _, _, same, returned, _⟩ :=
        MixedBlockValidation.finish_success_selection hash scope receipts result hf
      exact ⟨⟨same, checked, returned.symm ▸ hc⟩, rfl⟩

/-- No truth about exchange results is needed for the local gate or the
scope/receipt association. The ordinary staged source theorem separately
names the hash and tree interpretations. -/
theorem finishM_sound
    (exchange : List Request → List Reply)
    (history : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (notes : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (sapling : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    {keys job noteJob scope receipts result} {sprout : Option (MixedBlockValidation.SproutReady scope)}
    (ok : finishM (m := Id) keys exchange history notes sapling job noteJob scope receipts sprout = .ok result) :
    Finished keys scope result ∧
      MixedBlockValidation.finishM (m := Id) exchange history notes sapling job noteJob scope receipts sprout = .ok result := by
  cases hc : check keys scope receipts with
  | error e => simp [finishM, hc, pure] at ok
  | ok checked =>
    cases hf : MixedBlockValidation.finishM (m := Id) exchange history notes sapling job noteJob scope receipts sprout with
    | error e => simp [finishM, hc, hf, bind, pure, Except.mapError] at ok
    | ok accepted =>
      simp [finishM, hc, hf, bind, pure, Except.mapError] at ok
      have eq : accepted = result := Except.ok.inj ok
      subst accepted
      obtain ⟨same, returned, _⟩ :=
        MixedBlockValidation.finishM_proofInputs exchange history notes sapling job noteJob scope receipts result hf
      exact ⟨⟨same, checked, returned.symm ▸ hc⟩, rfl⟩

/-- From checked completion to the exact original proof inventory, with
no native Groth16 or RedJubjub soundness hypothesis. -/
theorem Finished.useAt {keys scope result raw source receipt}
    (done : Finished keys scope result)
    (original : source.Original result.prepared result.commitments.projection raw)
    (paired : (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts)
    (shape : SourceReceiptShape result.prepared source.job receipt) :
    ∃ checked : Checked keys source, Use result raw source receipt checked := by
  obtain ⟨xs, gate⟩ := done.checked
  obtain ⟨computed, use⟩ := useAt_of_comparison (verify := keys.verify) done.scope_eq gate original paired shape
  exact ⟨Computed.equations computed, ⟨use.signatureUse⟩⟩

/-- If the late local gate refuses, the common publication barrier gives
any continuation the exact parent. A native success cannot change this. -/
theorem refusal_retains_parent {keys hash sinsemilla pedersen scope receipts error}
    {sprout : Option (MixedBlockValidation.SproutReady scope)}
    (refused : check keys scope receipts = .error error) (next : State → α) :
    next (MixedBlockValidation.publishState scope.prepared.before
        (finish keys hash sinsemilla pedersen scope receipts sprout)) = next scope.prepared.before := by
  simp [finish, refused, bind, Except.bind, MixedBlockValidation.publishState]

end Zcash.Validation.Historical.SaplingGroth16
