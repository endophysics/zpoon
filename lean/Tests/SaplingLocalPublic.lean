module

import Zcash.Chain.Historical.SaplingLocalRetained

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Circuit
open Zcash.Pools.Sapling.NoteTree (Node Pedersen)
open Zcash.Validation.Historical Zcash.Validation.Historical.SaplingGroth16
open SaplingCircuit SaplingEquationCircuit UtxoProvenance
open Zcash.Chain.Historical SaplingHistory
open CheckedHistory (AcceptedOccurrence)
open SaplingTreeValidation (InitialRootAgreement TreeRepresents)

namespace Tests.SaplingLocalPublic

-- The receipt supplier provides residual operations only; successful
-- execution transports those exact jobs and local original-byte equations.
theorem exactCompletion {keys sha hash sinsemilla pedersen before raw time receipts}
    {accepted : LocalAccepted keys}
    (done : validateExactLocal keys sha hash sinsemilla pedersen before ⟨raw, 0, raw.size⟩ time receipts = .ok accepted) :
    LocalStep sha hash pedersen before raw time accepted ∧
      accepted.result.receipts.map (·.job) = MixedBlockValidation.residualJobs accepted.result.checked.scope := by
  have step := LocalStep.ofExact done
  exact ⟨step, step.source.toLocalCompletion.receiptJobs⟩

-- A fabricated successful native batch cannot be smuggled into the accepted
-- receipt vector, even if every genuine residual obligation is met.
theorem refuseSurplusSapling {keys hash sinsemilla pedersen scope receipts}
    {fake : Receipt} (surplus : fake ∈ receipts) (kind : fake.job.kind = .sapling) :
    ¬ ∃ accepted, finishLocal keys hash sinsemilla pedersen scope receipts = .ok accepted := by
  rintro ⟨accepted, done⟩
  have observed : fake.job ∈ MixedBlockValidation.residualJobs scope :=
    finishLocal_receiptJobs done ▸ List.mem_map_of_mem surplus
  exact (Zcash.Validation.Historical.Prepared.mem_residualSaplingJobs.mp observed).2 kind

/-- The selected site belongs to the returned authorization inventory. It
proves every original row before any private-assignment assumptions enter. -/
structure OriginalEquations {keys} (accepted : LocalAccepted keys) (raw : ByteArray) (ordinal : Nat)
    (tx : Transaction) (site : LocalSite keys) : Prop where
  recorded : ∃ (slot : Nat), accepted.authorization.sites[slot]? = some site
  owner : site.job.txIndex = ordinal
  original : site.Original accepted.result.checked.scope raw
  spend : ∀ {index spend}, tx.saplingSpends[index]? = some spend →
    ∃ i bytes signature, site.plan.spends[index]? = some i ∧ decodeBase spend.anchor = some i.anchor ∧
      i.nullifier = spend.nullifier ∧ site.proofBytes.spends index = some bytes ∧
      Groth16.SaplingProofEquation (keys.get .spend) i bytes ∧ site.SpendSigned index i signature
  output : ∀ {index cmu}, tx.saplingCommitments[index]? = some cmu →
    ∃ i bytes, site.plan.outputs[index]? = some i ∧ decodeBase cmu = some i.cmu ∧
      site.proofBytes.outputs index = some bytes ∧ Groth16.SaplingProofEquation (keys.get .output) i bytes

/-- After opening, the single transcript-indexed assignment supplies every
Spend and Output and the installed balance. Zero-value Spends still give
nullifier insertion, but do not claim a historical note creator. -/
structure InstalledUse {keys} (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (p : Pedersen) (before : State) (blocks : List AcceptedOccurrence) (accepted : LocalAccepted keys)
    (raw : ByteArray) (ordinal : Nat) (tx : Transaction) (site : LocalSite keys) (a : Assignments)
    {artifact} (c : Correspondence artifact) : Prop where
  balance :
    let txs := accepted.result.commitments.projection.block.transactions
    accepted.result.after.sapling.valueBalance = before.sapling.valueBalance -
      ((txs.take ordinal).map Transaction.saplingBalance).sum - (c.project a).net -
      ((txs.drop (ordinal + 1)).map Transaction.saplingBalance).sum
  spend : ∀ {index spend}, tx.saplingSpends[index]? = some spend →
    ∃ i x, SpendLifecycle before blocks accepted.result raw ordinal index tx site spend c a i x ∧
      (InitialRootAgreement p before.profile →
        ∃ n, (anchorValues before.profile blocks)[n]? = some spend.anchor ∧
          (p = Zcash.Primitives.Pedersen.Protocol.tree → (c.spendWitness x.get).value ≠ 0 →
            SaplingByteOrigin sha hash (blocks.take n) (c.spendWitness x.get).path.position.toNat
              (c.spendWitness x.get).oldCommitment.u ∨ SaplingPathCollision (blocks.take n) (c.spendWitness x.get)))
  output : ∀ {index cmu}, tx.saplingCommitments[index]? = some cmu → InitialRootAgreement p before.profile →
    let next := saplingRecord before raw accepted.result
    let position := saplingPosition blocks next.block ordinal index
    ∃ (i : OutputInputs) (x : R1CS.Assignment) (leaves : List Node),
      site.plan.outputs[index]? = some i ∧ a.outputs[index]? = some x ∧
      (c.project a).outputs[index]? = some (c.outputWitness x.get) ∧
      OutputMeaning Coordinates.group Concrete.primitives i (c.outputWitness x.get) ∧
      TreeRepresents p leaves accepted.result.after.sapling.current ∧ leaves[position]? = some i.cmu ∧
      SaplingOutputAt sha hash (blocks ++ [next]) position i.cmu ⟨blocks.length, next, ordinal, tx, index, cmu⟩

/-- State the caller's three events independently of the library structure.
Adding any further premise to its constructor must break this client. -/
def OpeningEvents {keys artifact} (site : LocalSite keys) (c : Correspondence artifact)
    (r : BalanceReturns LocalTranscript) : Prop :=
  (site.BindingValid → ∃ k, r.binding site.transcript = some k ∧
    Coordinates.group.scale 8 site.plan.bindingKey =
      Coordinates.group.scale 8 (Coordinates.group.scale (Int.ofNat k.val) Coordinates.group.randomnessBase)) ∧
  (∀ a k, r.assignments site.transcript = some a → r.binding site.transcript = some k →
    r.paired site.transcript (c.project a) k) ∧
  (∀ a k, r.assignments site.transcript = some a → r.binding site.transcript = some k →
    r.paired site.transcript (c.project a) k →
    ¬ DistinctValueOpenings Coordinates.group site.plan.bindingKey
      (residual (c.project a).spends (c.project a).outputs site.balance)
      (totalRandomness (c.project a).spends (c.project a).outputs) k)

/-- Security assumptions are for the derived site, not a way to select it.
The local equations require neither extraction nor native Sapling truth. -/
structure ExactUse {keys} (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (p : Pedersen) (before : State) (blocks : List AcceptedOccurrence) (accepted : LocalAccepted keys)
    (raw : ByteArray) (ordinal : Nat) (tx : Transaction) (site : LocalSite keys) : Prop where
  equations : OriginalEquations accepted raw ordinal tx site
  installed : ∀ {artifact} (matrices : checkSystems artifact = true)
    {r : BalanceReturns LocalTranscript} {parameters}, Certificates keys artifact parameters →
    OpeningEvents site (selected matrices) r →
    ProofExtraction (selection keys artifact) r.assignments site.transcript site.plan site.proofBytes →
    ∃ a, r.assignments site.transcript = some a ∧
      InstalledUse sha hash p before blocks accepted raw ordinal tx site a (selected matrices)

private theorem selectedExactUse {keys sha hash p before blocks raw time ordinal tx site}
    {accepted : LocalAccepted keys} (step : LocalStep sha hash p before raw time accepted)
    (history : LocalHistory sha hash p keys blocks before)
    (found : AcceptedSite accepted raw ordinal tx site) :
    ExactUse sha hash p before blocks accepted raw ordinal tx site := by
  refine ⟨⟨found.recorded, found.owner, found.original, ?_, ?_⟩, ?_⟩
  · intro index spend atSpend
    obtain ⟨i, atInput, anchor, nullifier, _⟩ := found.spendAt step atSpend
    obtain ⟨bytes, exactBytes, valid⟩ := site.spendEquation atInput
    obtain ⟨signature, signed⟩ := site.spendSigned atInput
    exact ⟨i, bytes, signature, atInput, anchor, nullifier, exactBytes, valid, signed⟩
  · intro index cmu atOutput
    obtain ⟨i, atInput, decoded, _⟩ := found.outputAt step atOutput
    obtain ⟨bytes, exactBytes, valid⟩ := site.outputEquation atInput
    exact ⟨i, bytes, atInput, decoded, exactBytes, valid⟩
  · intro artifact matrices r parameters certs events extract
    obtain ⟨a, opened⟩ := found.openSelected matrices certs ⟨events.1, events.2.1, events.2.2⟩ extract
    refine ⟨a, opened.returned, opened.installedBalance step history.invariant, ?_, ?_⟩
    · intro index spend atSpend
      obtain ⟨i, x, used⟩ := opened.spend history step atSpend
      refine ⟨i, x, used, ?_⟩
      intro initial
      obtain ⟨n, _, registered, _⟩ := used.someAnchor history initial
      refine ⟨n, registered, ?_⟩
      intro concrete positive
      subst p
      exact used.originOrCollision history initial registered positive
    · intro index cmu atOutput initial next position
      obtain ⟨i, x, leaves, physical, input, assignment, _, witness, meaning, _, _, all, tree, leaf⟩ :=
        opened.output history step initial atOutput
      have atPosition := commitment_at_next (blocks := blocks) (next := next) found.atTx atOutput
      change _[position]? = some cmu at atPosition
      change leaves[position]? = some i.cmu at leaf
      rw [← all, List.getElem?_map, leaf] at atPosition
      refine ⟨i, x, leaves, input, assignment, witness, meaning, tree, leaf, ?_⟩
      refine ⟨?_, found.atTx, atOutput, ?_, (Option.some.inj atPosition).symm, ?_⟩
      · simp
      · simp [position, List.take_append_of_le_length (Nat.le_refl _)]
      · exact ⟨accepted.result.commitments.projection, rfl, step.source.preparation.commitments.projection, physical⟩

variable {keys sha hash sinsemilla pedersen before blocks raw time receipts tx} {ordinal : Nat}
  {accepted : LocalAccepted keys}

/-- Original V4 has its own ZIP-243 digest, policy, and per-Spend anchor.
This consumes the exact finisher's indexed transaction, not a supplied site. -/
theorem exactV4
    (done : validateExactLocal keys sha hash sinsemilla pedersen before ⟨raw, 0, raw.size⟩ time receipts = .ok accepted)
    (history : LocalHistory sha hash pedersen keys blocks before)
    (atTx : accepted.result.commitments.projection.block.transactions[ordinal]? = some tx)
    {view : Zcash.Transaction.V4.View}
    (indexed : accepted.result.commitments.projection.view.transactions[ordinal]? = some (.v4 view))
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (source : SaplingV4.Occurrence) (checked : V4Inventory keys source), source.transaction = view ∧
      source.policy = SaplingV4.signaturePolicyAt accepted.result.prepared ∧
      Zcash.Transaction.SignatureDigest.V4.DigestSpec Blake2b256.hash view source.context checked.plan.message ∧
      SaplingV4.BindingValid (SaplingV4.signaturePolicyAt accepted.result.prepared) Coordinates.group RedJubjub.crypto
        checked.plan.bindingKey checked.plan.message source.bindingSignature ∧
      ExactUse sha hash pedersen before blocks accepted raw ordinal tx (.v4 source checked) := by
  have step := LocalStep.ofExact done
  obtain ⟨source, checked, same, found⟩ := step.v4Site history.invariant atTx indexed present
  have policy := (SaplingV4.Occurrence.Original.toSelected found.original).policy
  have digest := (LocalSite.v4 source checked).originalMessage found.original
  have binding := (LocalSite.v4 source checked).bindingValid
  exact ⟨source, checked, same, policy, same ▸ digest, policy ▸ binding, selectedExactUse step history found⟩

private theorem exactModern
    (done : validateExactLocal keys sha hash sinsemilla pedersen before ⟨raw, 0, raw.size⟩ time receipts = .ok accepted)
    (history : LocalHistory sha hash pedersen keys blocks before)
    (atTx : accepted.result.commitments.projection.block.transactions[ordinal]? = some tx)
    {view : ActionAuthorization.TxView}
    (indexed : accepted.result.commitments.projection.view.transactions[ordinal]? = some view.supported)
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (source : SaplingAuthorization.Occurrence) (checked : Computed keys source), source.transaction = view ∧
      view.CommonMessage Blake2b256.hash source.job.previousOutputs checked.signatures.plan.message ∧
      Statement.RedJubjub.BindingValid Coordinates.group RedJubjub.crypto checked.signatures.plan.bindingKey
        checked.signatures.plan.message source.bindingSignature ∧
      ExactUse sha hash pedersen before blocks accepted raw ordinal tx (.modern source checked) := by
  have step := LocalStep.ofExact done
  obtain ⟨source, checked, same, found⟩ := step.modernSite history.invariant atTx indexed present
  have digest := (LocalSite.modern source checked).originalMessage found.original
  exact ⟨source, checked, same, same ▸ digest, (LocalSite.modern source checked).bindingValid,
    selectedExactUse step history found⟩

/-- V5 uses the original ZIP-244 digest and the selected job's resolved
previous outputs at this ordinal. -/
theorem exactV5
    (done : validateExactLocal keys sha hash sinsemilla pedersen before ⟨raw, 0, raw.size⟩ time receipts = .ok accepted)
    (history : LocalHistory sha hash pedersen keys blocks before)
    (atTx : accepted.result.commitments.projection.block.transactions[ordinal]? = some tx)
    {view : Zcash.Transaction.V5.View}
    (indexed : accepted.result.commitments.projection.view.transactions[ordinal]? = some (.v5 view))
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (source : SaplingAuthorization.Occurrence) (checked : Computed keys source), source.transaction = .v5 view ∧
      Zcash.Transaction.SignatureDigest.V5.DigestSpec Blake2b256.hash view
        (V5SignatureDigest.shieldedContext source.job.previousOutputs) ⟨checked.signatures.plan.message⟩ ∧
      Statement.RedJubjub.BindingValid Coordinates.group RedJubjub.crypto checked.signatures.plan.bindingKey
        checked.signatures.plan.message source.bindingSignature ∧
      ExactUse sha hash pedersen before blocks accepted raw ordinal tx (.modern source checked) :=
  exactModern done history atTx (view := .v5 view) indexed present

/-- V6 uses the original ZIP-229 digest, not a V5 reconstruction. -/
theorem exactV6
    (done : validateExactLocal keys sha hash sinsemilla pedersen before ⟨raw, 0, raw.size⟩ time receipts = .ok accepted)
    (history : LocalHistory sha hash pedersen keys blocks before)
    (atTx : accepted.result.commitments.projection.block.transactions[ordinal]? = some tx)
    {view : Zcash.Transaction.V6.View}
    (indexed : accepted.result.commitments.projection.view.transactions[ordinal]? = some (.v6 view))
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (source : SaplingAuthorization.Occurrence) (checked : Computed keys source), source.transaction = .v6 view ∧
      Zcash.Transaction.SignatureDigest.V6.DigestSpec Blake2b256.hash view
        (V6SignatureDigest.shieldedContext source.job.previousOutputs) ⟨checked.signatures.plan.message⟩ ∧
      Statement.RedJubjub.BindingValid Coordinates.group RedJubjub.crypto checked.signatures.plan.bindingKey
        checked.signatures.plan.message source.bindingSignature ∧
      ExactUse sha hash pedersen before blocks accepted raw ordinal tx (.modern source checked) :=
  exactModern done history atTx (view := .v6 view) indexed present

/-- The selected assignment object supplies both the consumed Spend witness
and the net of the installed edge. This holds for both authorization layouts. -/
theorem consumeOpening {keys sha hash p before raw time blocks ordinal index tx site artifact}
    {accepted : LocalAccepted keys} (step : LocalStep sha hash p before raw time accepted)
    (history : LocalHistory sha hash p keys blocks before)
    (found : AcceptedSite accepted raw ordinal tx site) {spend : Zcash.Pools.Sapling.Spend}
    (atSpend : tx.saplingSpends[index]? = some spend)
    (matrices : checkSystems artifact = true) {parameters}
    (certs : Certificates keys artifact parameters)
    {r : BalanceReturns LocalTranscript}
    (events : OpeningEvents site (selected matrices) r)
    (extract : ProofExtraction (selection keys artifact) r.assignments site.transcript site.plan site.proofBytes) :
    ∃ a i x, r.assignments site.transcript = some a ∧
      SpendLifecycle before blocks accepted.result raw ordinal index tx site spend (selected matrices) a i x ∧
      accepted.result.after.sapling.valueBalance = before.sapling.valueBalance -
        ((accepted.result.commitments.projection.block.transactions.take ordinal).map Transaction.saplingBalance).sum -
        (projectAssignment a).net -
        ((accepted.result.commitments.projection.block.transactions.drop (ordinal + 1)).map Transaction.saplingBalance).sum := by
  obtain ⟨a, returned, installed⟩ := (selectedExactUse step history found).installed matrices certs events extract
  obtain ⟨i, x, witness, _⟩ := installed.spend atSpend
  exact ⟨a, i, x, returned, witness, installed.balance⟩

#print axioms exactCompletion
#print axioms consumeOpening
#print axioms refuseSurplusSapling
#print axioms exactV4
#print axioms exactV5
#print axioms exactV6
#print axioms Zcash.Chain.Historical.Branch.RetainedLocal.creatorAt
#print axioms Zcash.Chain.Historical.Branch.RetainedLocal.healthyAfterFailure

end Tests.SaplingLocalPublic
