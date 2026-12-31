module

import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.SaplingAuthorizationProofs
import all Zcash.Validation.Historical.SaplingV4Proofs
public import Zcash.Runtime.NU8HistoricalFinishDigests
public import Zcash.Runtime.NU8HistoricalFinishModel
public import Zcash.Validation.Historical.SaplingAuthorizationProofs
public import Zcash.Validation.Historical.ConcreteBlakeProofs
public import Zcash.Validation.Historical.SaplingV4CheckProofs

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.HistoricalFinish

open Zcash.Validation.Historical Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Validation.Historical.MixedBlockValidation (ReceiptMode)

/-- Source-bound modern Sapling input comparison. For an applicable
occurrence, the provider's recorded batch must agree with the source plan. -/
def ModernRow (scope : MixedBlockValidation.Prepared) (r : Receipt) : Prop :=
  (SaplingAuthorization.select scope.commitments.projection r.job = none ∧ r.saplingAuthorization = none) ∨
    ∃ (raw : ByteArray) (site : SaplingAuthorization.Occurrence), r.job = site.job ∧
      site.Original scope.prepared scope.commitments.projection raw ∧
      SaplingAuthorization.Domain Zcash.Pools.Sapling.Statement.Coordinates.group site ∧
      ∀ p : SaplingAuthorization.Plan,
        SaplingAuthorization.SourcePlan Zcash.Pools.Sapling.Statement.Coordinates.group Blake2b256.Model.hash site p →
        r.saplingAuthorization = some (p.batch site)

/-- Source-bound legacy Sapling input comparison, including the parent-selected
branch, exact V4 observation, proof coordinates, and source signing digest. -/
def LegacyRow (scope : MixedBlockValidation.Prepared) (r : Receipt) : Prop :=
  (SaplingV4.candidate scope.commitments.projection r.job = none ∧ r.saplingV4Authorization = none) ∨
    ∃ (raw : ByteArray) (site : SaplingV4.Occurrence) (plan : SaplingAuthorization.Plan), r.job = site.job ∧
      site.Original scope.prepared scope.commitments.projection raw ∧
      SaplingV4.SourcePlan Zcash.Pools.Sapling.Statement.Coordinates.group Blake2b256.Model.hash site plan ∧
      r.ok = true ∧ r.code = .ok ∧ r.saplingV4Authorization = some (SaplingV4.batch plan site)

/-- Local modes really require absent native attachments, while nonlocal
modes require independent per-occurrence source evidence. -/
structure AuthorizationSource (mode : ReceiptMode) (scope : MixedBlockValidation.Prepared) (rows : List Receipt) : Prop where
  localModern : mode.localSapling = true → ∀ r ∈ rows, r.saplingAuthorization = none
  localLegacy : mode.localSapling = true → ∀ r ∈ rows, r.saplingV4Authorization = none
  nativeModern : mode.localSapling = false → ∀ r ∈ rows, ModernRow scope r
  nativeLegacy : mode.localSapling = false → ∀ r ∈ rows, LegacyRow scope r

private theorem ModernRow.checked {scope r} (source : ModernRow scope r) :
    SaplingAuthorization.checkOne Blake2b256.Model.hash scope.commitments.projection r = .ok () := by
  rcases source with ⟨absent, noBatch⟩ | ⟨raw, site, job, original, domain, matchesPlan⟩
  · simp [SaplingAuthorization.checkOne, absent, noBatch]
  · obtain ⟨p, meanings, made, _⟩ := SaplingAuthorization.checkOneM_constructible Blake2b256.Model.hash
      ConcreteBlake.exchange ConcreteBlake.exchange_truth 0 original domain
    have batch := matchesPlan p meanings
    simp [SaplingAuthorization.checkOne, job, original.selected, batch, made,
      SaplingAuthorization.compareBatch, bind, Except.bind]

private theorem LegacyRow.checked {scope r} (source : LegacyRow scope r) :
    SaplingV4.checkOne Blake2b256.Model.hash scope.prepared scope.commitments.projection r = .ok () := by
  rcases source with ⟨absent, noBatch⟩ | ⟨raw, site, plan, job, original, meanings, ok, code, observed⟩
  · simp [SaplingV4.checkOne, SaplingV4.selectObservation, absent, noBatch, bind, Except.bind, pure, Except.pure]
  · have pick := original.toSelected.selected
    have spend := SaplingAuthorization.zip_hint (SaplingV4.spendCall site.transaction.bytes) SaplingV4SpendCall.inputs
      (fun i => i.instanceValues.map Fin.val) (fun _ _ => rfl) (xs := plan.spends)
      (ys := site.transaction.spends) meanings.spends.lengths.symm
    have outputs := SaplingAuthorization.zip_hint (SaplingV4.outputCall site.transaction.bytes) SaplingOutputCall.inputs
      (fun i => i.instanceValues.map Fin.val) (fun _ _ => rfl) (xs := plan.outputs)
      (ys := site.transaction.saplingOutputs) meanings.outputs.lengths.symm
    have fields := SaplingV4.buildFields_exact meanings.toSourceFields
    have digest := (SaplingV4.message_iff original.wire).mpr meanings.message
    have made : SaplingV4.buildPlan Zcash.Pools.Sapling.Statement.Coordinates.group Blake2b256.Model.hash site
        ((SaplingV4.batch plan site).spends.map (·.inputs)) ((SaplingV4.batch plan site).outputs.map (·.inputs)) = .ok plan := by
      cases plan
      simp_all [SaplingV4.batch, SaplingV4.buildPlan, bind, Except.bind, pure, Except.pure]
    unfold SaplingV4.select at pick
    cases candidate : SaplingV4.candidate scope.commitments.projection site.job with
    | none => simp [candidate, bind, Option.bind] at pick
    | some tx =>
      have preflight : SaplingV4.preflight scope.prepared scope.commitments.projection site.job tx = some site := by
        simpa [candidate, bind, Option.bind] using pick
      have observedAt : SaplingV4.selectObservation scope.prepared scope.commitments.projection r =
          .ok (some (site, SaplingV4.batch plan site)) := by
        simp [SaplingV4.selectObservation, job, candidate, observed, preflight, ok, code, SaplingV4.batch]
      simp [SaplingV4.checkOne, observedAt, made, SaplingV4.compareBatch, bind, Except.bind]

theorem AuthorizationSource.modern {mode scope rows} (source : AuthorizationSource mode scope rows) :
    MixedBlockValidation.checkModernFor mode Blake2b256.Model.hash scope rows = .ok () := by
  cases localMode : mode.localSapling with
  | true =>
    have clear : (rows.all fun r => r.saplingAuthorization.isNone) = true :=
      List.all_eq_true.mpr (fun r mem => by simp [source.localModern localMode r mem])
    simp [MixedBlockValidation.checkModernFor, MixedBlockValidation.checkNoAttachment, localMode, clear]
  | false =>
    simp only [MixedBlockValidation.checkModernFor, localMode, Bool.false_eq_true, ↓reduceIte]
    have checks := source.nativeModern localMode
    clear source
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      simp [SaplingAuthorization.check, (checks r (by simp)).checked,
        ih (fun r mem => checks r (by simp [mem])), bind, Except.bind]

theorem AuthorizationSource.legacy {mode scope rows} (source : AuthorizationSource mode scope rows) :
    MixedBlockValidation.checkV4For mode Blake2b256.Model.hash scope rows = .ok () := by
  cases localMode : mode.localSapling with
  | true =>
    have clear : (rows.all fun r => r.saplingV4Authorization.isNone) = true :=
      List.all_eq_true.mpr (fun r mem => by simp [source.localLegacy localMode r mem])
    simp [MixedBlockValidation.checkV4For, MixedBlockValidation.checkNoAttachment, localMode, clear]
  | false =>
    simp only [MixedBlockValidation.checkV4For, localMode, Bool.false_eq_true, ↓reduceIte]
    have checks := source.nativeLegacy localMode
    clear source
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      simp [SaplingV4.check, (checks r (by simp)).checked, ih (fun r mem => checks r (by simp [mem])), bind, Except.bind]

end Zcash.Runtime.NU8Capacity.HistoricalFinish
