module

public import Zcash.Chain.Historical.SaplingProvenanceProofs

public section

namespace Downstream.SaplingProvenance

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Sapling.NoteTree (Pedersen)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open UtxoProvenance
open MixedBlockValidation (Accepted)
open SaplingTreeValidation (InitialRootAgreement)
open Zcash.Chain.Historical

/-- Even on the first nonempty block, no frontier or prior leaves are inputs. -/
theorem first {sha hash sinsemilla pedersen profile block receipt initial time result}
    {raw : ByteArray} {receipts : Prepared → List Receipt}
    (genesis : initializeGenesis profile block receipt = .ok initial)
    (agreement : InitialRootAgreement pedersen initial.profile)
    (success : MixedBlockValidation.validateExact sha hash sinsemilla pedersen initial
      ⟨raw, 0, raw.size⟩ time receipts = .ok result) :
    SaplingHistory.Inventory [saplingRecord initial raw result] result.after ∧
      SaplingTreeAt pedersen [saplingRecord initial raw result] result.after := by
  have observed := FixedSaplingStep.exact success
  have full := (FixedSaplingHistory.genesis genesis).step observed
  exact (full.acceptedCut (by rw [observed.frame.1]; exact agreement)).2.2

/-- Extend an actual prefix using the local BLAKE actor's bounded stages. -/
theorem extend {sha : Sha256.Interpretation} {p : Pedersen} {s : Sinsemilla}
    {blocks before} {raw : ByteArray} {time job noteJob : Nat} {result : Accepted}
    {scope : MixedBlockValidation.Prepared} {receipts : List Receipt} {plan : MixedBlockProjection.Plan}
    (history : FixedSaplingHistory sha Blake2b256.Model.hash p blocks before)
    (agreement : InitialRootAgreement p before.profile)
    (se : List Sha256.Batch.Request → List Sha256.Batch.Reply) (st : ∀ req, Sha256.Batch.Truthful sha req (se req))
    (ne : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (nt : NoteTreeStaged.Truthful s ne)
    (pe : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (pt : SaplingTreeStaged.Truthful p pe)
    (planned : MixedBlockProjection.planExact ⟨raw, 0, raw.size⟩ = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan)
    (ready : ConcreteBlake.prepareExactM (m := Id) se job before ⟨raw, 0, raw.size⟩ time = .ok scope)
    (done : ConcreteBlake.finishM (m := Id) ne pe job noteJob scope receipts = .ok result) :
    SaplingHistory.Inventory (blocks ++ [saplingRecord before raw result]) result.after ∧
    SaplingTreeAt p (blocks ++ [saplingRecord before raw result]) result.after := by
  have observed := FixedSaplingStep.concrete se st ne nt pe pt planned count bound ready done
  exact ((history.step observed).acceptedCut (by rw [observed.frame.1]; exact agreement)).2.2

end Downstream.SaplingProvenance
