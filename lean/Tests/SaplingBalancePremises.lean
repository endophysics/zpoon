module

import Tests.SaplingBalance
import Zcash.Chain.Historical.SaplingBalanceProofs

namespace Tests.SaplingBalancePremises

open Zcash.Pools.Sapling.Statement Zcash.Validation.Historical Zcash.Primitives.Historical
open SaplingAuthorization UtxoProvenance Tests.SaplingStatement

-- A finite return can satisfy the scoped event despite other mathematical
-- openings of the same point. This model does not realize the curve laws.
private def ws : Witnesses := ⟨[], [outputWitness]⟩
private def oneRun (selected : Transcript) : Extraction :=
  ⟨fun _ => some ws, fun _ => some 0, fun t _ _ => t = selected⟩

example (t : Transcript) : Returned (oneRun t) t ws 0 := ⟨rfl, rfl, rfl⟩

example {t : Transcript} (balance : t.source.balance = 0) :
    NoEquivocation modGroup (oneRun t) t := by
  intro w k returned collision
  have same : ws = w := Option.some.inj returned.proofs
  apply collision.different
  rw [← same, balance]
  decide

example : modGroup.commitInt 11 0 = modGroup.commitInt 0 7 ∧ (11 : Int) % jubjubR ≠ 0 := by decide

example {t foreign : Transcript} {w k} (other : foreign ≠ t) : ¬ Returned (oneRun t) foreign w k :=
  fun pair => other pair.associated

-- Identical amounts cannot repair a foreign proof vector, context, message,
-- signature or generator. The associated return is indexed by the full run.
example {t foreign : Transcript} {w k} (pair : Returned (oneRun t) foreign w k) :
   foreign.batch.spends = t.batch.spends ∧ foreign.batch.outputs = t.batch.outputs ∧
   foreign.source.job = t.source.job ∧ foreign.plan.message = t.plan.message ∧
   foreign.batch.bindingSignature = t.batch.bindingSignature ∧ foreign.generator = t.generator := by
 have same : foreign = t := pair.associated
 subst foreign
 exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Interface model only. Reuse the nonempty domain examples; the toy
-- verifier distinguishes the two proof tokens and the transcript fixes
-- the model generator. This is not a Protocol instance or an accepted job.
private def finiteWitnesses : Witnesses := ⟨[domainSpendWitness], [domainOutputWitness]⟩
private def finitePlan : Plan := ⟨⟨[domainSpendInput], [domainOutputInput], point 0⟩, zeroDigest⟩
private def finiteSpendCall : SaplingSpendCall :=
  ⟨1, 1, 1, ⟨#[11]⟩, zeroSignature, domainSpendInput.instanceValues.map Fin.val⟩
private def finiteOutputCall : SaplingOutputCall :=
  ⟨1, 0, 1, ⟨#[22]⟩, domainOutputInput.instanceValues.map Fin.val⟩
private def finiteBatch : SaplingBatch :=
  ⟨5, 0, none, zeroDigest.val, 0, zeroSignature, [finiteSpendCall], [finiteOutputCall],
    spendKey, outputKey, true, true⟩
private def finiteAlgorithms : Algorithms where
  spendProof := fun key inputs proof =>
    key = spendKey ∧ inputs = domainSpendInput.instanceValues ∧ proof = ⟨#[11]⟩
  outputProof := fun key inputs proof =>
    key = outputKey ∧ inputs = domainOutputInput.instanceValues ∧ proof = ⟨#[22]⟩
  spendAuthorization := fun k m sig => RedJubjub.SpendValid domainGroup toyRed k m sig
  bindingAuthorization := fun k m sig => RedJubjub.BindingValid domainGroup toyRed k m sig
private def finiteTranscript (source : Occurrence) (receipt : Receipt) : Transcript :=
  ⟨source, receipt, finitePlan, finiteBatch, point 0⟩
private def finiteRun (selected : Transcript) : Extraction :=
  ⟨fun _ => some finiteWitnesses, fun _ => some 0,
    fun t w k => t = selected ∧ w = finiteWitnesses ∧ k = 0⟩

private theorem finiteVerified (source : Occurrence) (receipt : Receipt) :
    VerifiedProofs finiteAlgorithms (finiteTranscript source receipt) := by
  constructor
  · intro index i h
    cases index with
    | zero =>
      simp [finiteTranscript, finitePlan] at h
      subst i
      exact ⟨finiteSpendCall, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
    | succ n => simp [finiteTranscript, finitePlan] at h
  · intro index i h
    cases index with
    | zero =>
      simp [finiteTranscript, finitePlan] at h
      subst i
      exact ⟨finiteOutputCall, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
    | succ n => simp [finiteTranscript, finitePlan] at h

private theorem finiteValid (source : Occurrence) (receipt : Receipt) :
    RedJubjub.Valid domainGroup toyRed (finiteTranscript source receipt).generator
      (finiteTranscript source receipt).plan.bindingKey (finiteTranscript source receipt).plan.message
      (finiteTranscript source receipt).batch.bindingSignature := by
  dsimp only [finiteTranscript, finitePlan, finiteBatch]
  refine ⟨by decide, jubjubIdentity, 1, 0, ?_, ?_, ?_, identityCurveAndEncoding, ?_, ?_, ?_⟩ <;> decide

private theorem finiteOrdered :
    Ordered domainGroup domainPrimitives finitePlan finiteWitnesses :=
  ⟨.cons fullSpendMeaning .nil, .cons fullOutputMeaningRawRecipient .nil⟩

private theorem finiteExtraction (source : Occurrence) (receipt : Receipt) :
    FiniteExtraction domainGroup domainPrimitives toyRed finiteAlgorithms (finiteRun (finiteTranscript source receipt))
      (finiteTranscript source receipt) := by
  constructor
  · intro _
    exact ⟨finiteWitnesses, rfl, finiteOrdered⟩
  · intro _
    refine ⟨0, rfl, ?_⟩
    dsimp only [finiteTranscript, finitePlan]
    decide
  · intro w k hw hk
    have hw' : finiteWitnesses = w := Option.some.inj hw
    have hk' : (0 : Fin jubjubR) = k := Option.some.inj hk
    exact ⟨rfl, hw'.symm, hk'.symm⟩

example (source : Occurrence) (receipt : Receipt) :
    VerifiedProofs finiteAlgorithms (finiteTranscript source receipt) ∧
    RedJubjub.Valid domainGroup toyRed (finiteTranscript source receipt).generator
      (finiteTranscript source receipt).plan.bindingKey (finiteTranscript source receipt).plan.message
      (finiteTranscript source receipt).batch.bindingSignature ∧
    FiniteExtraction domainGroup domainPrimitives toyRed finiteAlgorithms (finiteRun (finiteTranscript source receipt))
      (finiteTranscript source receipt) ∧
    Ordered domainGroup domainPrimitives finitePlan finiteWitnesses ∧
    Returned (finiteRun (finiteTranscript source receipt)) (finiteTranscript source receipt) finiteWitnesses 0 :=
  ⟨finiteVerified source receipt, finiteValid source receipt, finiteExtraction source receipt,
    finiteOrdered, rfl, rfl, rfl, rfl, rfl⟩

-- Identical verified premises cannot make an unsuccessful or unassociated
-- extraction satisfy the interface.
example (source : Occurrence) (receipt : Receipt) (e : Extraction)
    (missing : e.proofs (finiteTranscript source receipt) = none) :
    ¬ FiniteExtraction domainGroup domainPrimitives toyRed finiteAlgorithms e
      (finiteTranscript source receipt) := by
  intro extraction
  obtain ⟨w, returned, _⟩ := extraction.proofs (finiteVerified source receipt)
  rw [missing] at returned
  contradiction

example (source : Occurrence) (receipt : Receipt) (e : Extraction)
    (missing : e.binding (finiteTranscript source receipt) = none) :
    ¬ FiniteExtraction domainGroup domainPrimitives toyRed finiteAlgorithms e
      (finiteTranscript source receipt) := by
  intro extraction
  obtain ⟨k, returned, _⟩ := extraction.binding (finiteValid source receipt)
  rw [missing] at returned
  contradiction

example (source : Occurrence) (receipt : Receipt) (e : Extraction)
    (proofs : e.proofs (finiteTranscript source receipt) = some finiteWitnesses)
    (binding : e.binding (finiteTranscript source receipt) = some 0)
    (unassociated : ¬ e.paired (finiteTranscript source receipt) finiteWitnesses 0) :
    ¬ FiniteExtraction domainGroup domainPrimitives toyRed finiteAlgorithms e
      (finiteTranscript source receipt) := by
  intro extraction
  exact unassociated (extraction.associate _ _ proofs binding)

-- A successful batch cannot discharge extraction via an empty return or an
-- unassociated pair. These use the actual accepted consumer, not a toy API.
example {hash result raw source receipt plan} {model : BalanceModel}
    (use : AcceptedUse hash result raw source receipt plan) (protocol : model.Protocol Coordinates.group)
    (events : model.Events Coordinates.group (transcript source receipt plan)) :
    ∃ w k, model.extraction.proofs (transcript source receipt plan) = some w ∧
      model.extraction.binding (transcript source receipt plan) = some k ∧
      model.extraction.paired (transcript source receipt plan) w k ∧
      source.component.spends.length = w.spends.length ∧ source.component.outputs.length = w.outputs.length := by
  obtain ⟨w, hidden⟩ := use.hiddenBalance protocol events
  obtain ⟨k, pair, _⟩ := hidden.extracted
  exact ⟨w, k, pair.proofs, pair.binding, pair.associated,
    use.inputs.spends.lengths.trans hidden.ordered.spends.lengths,
    use.inputs.outputs.lengths.trans hidden.ordered.outputs.lengths⟩

example {model hash result raw} {site : Transaction × Nat} (present : semanticHasSaplingBundle site.1 = true) :
    ¬ SaplingEntry model hash result raw site none := by
  intro dropped
  cases dropped with
  | absent absent _ => simp [present] at absent

example {hash raw receipt plan} {result : MixedBlockValidation.Accepted} {source : Occurrence}
    (foreign : (source.job, receipt) ∉ result.prepared.jobs.zip result.receipts) :
    ¬ AcceptedUse hash result raw source receipt plan := fun use => foreign use.paired

example {model hash result raw site w} (entry : SaplingEntry model hash result raw site (some w)) :
    ∃ (source : Occurrence) (receipt : Receipt) (plan : Plan), source.job.txIndex = site.2 ∧
      AcceptedUse hash result raw source receipt plan ∧
      model.extraction.proofs (transcript source receipt plan) = some w := by
  cases entry with
  | present _ owner use hidden _ =>
    obtain ⟨_, pair, _⟩ := hidden.extracted
    exact ⟨_, _, _, owner, use, pair.proofs⟩

example {g p} {plan : Plan} {w : Witnesses} (missing : w.outputs.length < plan.outputs.length) :
    ¬ Ordered g p plan w := fun rows => Nat.ne_of_lt missing rows.outputs.lengths.symm

end Tests.SaplingBalancePremises
