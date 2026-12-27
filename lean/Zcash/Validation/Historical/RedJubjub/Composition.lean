module

public import Zcash.Validation.Historical.RedJubjub.Route
import all Zcash.Validation.Historical.RedJubjub.Route
public import Zcash.Chain.Historical.SaplingProvenanceProofs
import all Zcash.Validation.Historical.SaplingConstructionProofs
import all Zcash.Validation.Historical.SaplingAuthorizationProofs

@[expose] public section

namespace Zcash.Validation.Historical.RedJubjub

open Zcash.Types Zcash.Pools.Sapling.Statement Zcash.Primitives Zcash.Primitives.Historical
open SaplingAuthorization Zcash.Chain.Historical.PoolLedger
open Zcash.Encoding.Fields (Span)

/-- The locally checked route has the standard successful finish and its own
independent local verdict for the exact prepared scope and ordered receipts. -/
structure Finished (scope : MixedBlockValidation.Prepared) (result : MixedBlockValidation.Accepted) : Prop where
  scope_eq : result.checked.scope = scope
  checked : ∃ checked, check scope result.receipts = .ok checked

theorem finish_sound {hash sinsemilla pedersen scope receipts result}
    (ok : finish hash sinsemilla pedersen scope receipts = .ok result) :
    Finished scope result ∧ MixedBlockValidation.finish hash sinsemilla pedersen scope receipts = .ok result := by
  cases hc : check scope receipts with
  | error e => simp [finish, hc, bind, Except.bind] at ok
  | ok checked =>
    cases hf : MixedBlockValidation.finish hash sinsemilla pedersen scope receipts with
    | error e => simp [finish, hc, hf, bind, Except.bind, Except.mapError] at ok
    | ok accepted =>
      have eq : accepted = result := by simpa [finish, hc, hf, bind, Except.bind, Except.mapError] using ok
      subst accepted
      obtain ⟨_, _, _, _, same, returned, _⟩ :=
        MixedBlockValidation.finish_success_plans hash scope receipts result hf
      exact ⟨⟨same, checked, returned.symm ▸ hc⟩, rfl⟩

open Blake2b256.Batch (Reply Request Truthful)
open Zcash.Commitments.History (HashCall)

theorem finishM_sound (hash : Blake2b256.Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ reqs, Truthful hash reqs (exchange reqs))
    (history : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call req replies, history call req = .ok replies → Truthful hash [req] replies)
    {sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (notes : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (notesTruth : NoteTreeStaged.Truthful sinsemilla notes)
    (trees : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (treeTruth : SaplingTreeStaged.Truthful pedersen trees)
    {job noteJob scope receipts result}
    (ok : finishM (m := Id) exchange history notes trees job noteJob scope receipts = .ok result) :
    Finished scope result ∧ MixedBlockValidation.finish hash sinsemilla pedersen scope receipts = .ok result ∧
      MixedBlockValidation.finishM (m := Id) exchange history notes trees job noteJob scope receipts = .ok result := by
  cases hc : check scope receipts with
  | error e => simp [finishM, hc, pure] at ok
  | ok checked =>
    cases hf : MixedBlockValidation.finishM (m := Id) exchange history notes trees job noteJob scope receipts with
    | error e => simp [finishM, hc, hf, bind, pure, Except.mapError] at ok
    | ok accepted =>
      simp [finishM, hc, hf, bind, pure, Except.mapError] at ok
      have eq : accepted = result := Except.ok.inj ok
      subst accepted
      have done := MixedBlockValidation.finishM_success_truthful hash exchange truth history historyTruth
        notes notesTruth trees treeTruth job noteJob scope receipts result hf
      have gate := finish_sound (hash := hash) (sinsemilla := sinsemilla) (pedersen := pedersen)
        (scope := scope) (receipts := receipts) (result := result)
        (by simp [finish, hc, done, bind, Except.bind, Except.mapError])
      exact ⟨gate.1, done, rfl⟩

open UtxoProvenance

/-- The selected original block and the same locally checked finish. The
signature digest uses the concrete BLAKE implementation, also fixed here for
the enclosing mixed step. No witness is accepted in lieu of a checked gate. -/
structure Scope (sha : Sha256.Interpretation) (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (before : State) (raw : ByteArray) (receivedAt : Nat) (result : MixedBlockValidation.Accepted) : Prop where
  fixed : FixedSaplingStep sha Blake2b256.hash pedersen before raw receivedAt result
  gate : Finished result.checked.scope result

theorem Scope.pure {sha before raw receivedAt scope receipts result sinsemilla pedersen}
    (prepared : MixedBlockValidation.prepare sha Blake2b256.hash before ⟨raw, 0, raw.size⟩ receivedAt = .ok scope)
    (ok : finish Blake2b256.hash sinsemilla pedersen scope receipts = .ok result) :
    Scope sha pedersen before raw receivedAt result := by
  obtain ⟨gate, done⟩ := finish_sound ok
  exact ⟨.pure prepared done, gate.scope_eq.symm ▸ gate⟩

theorem Scope.staged {sha before raw receivedAt scope receipts result plan sinsemilla pedersen}
    (shaExchange : List Sha256.Batch.Request → List Sha256.Batch.Reply)
    (exchange : List Request → List Reply)
    (shaTruth : ∀ reqs, Sha256.Batch.Truthful sha reqs (shaExchange reqs))
    (truth : ∀ reqs, Truthful Blake2b256.hash reqs (exchange reqs))
    (history : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call req replies, history call req = .ok replies → Truthful Blake2b256.hash [req] replies)
    (notes : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (notesTruth : NoteTreeStaged.Truthful sinsemilla notes)
    (trees : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (treeTruth : SaplingTreeStaged.Truthful pedersen trees)
    (job noteJob : Nat)
    (planned : MixedBlockProjection.planExact ⟨raw, 0, raw.size⟩ = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan)
    (prepared : MixedBlockValidation.prepareExactM (m := Id) shaExchange exchange job before
      ⟨raw, 0, raw.size⟩ receivedAt = .ok scope)
    (ok : finishM (m := Id) exchange history notes trees job noteJob scope receipts = .ok result) :
    Scope sha pedersen before raw receivedAt result := by
  obtain ⟨gate, _, done⟩ := finishM_sound Blake2b256.hash exchange truth history historyTruth
    notes notesTruth trees treeTruth ok
  exact ⟨.staged shaExchange exchange shaTruth truth history historyTruth notes notesTruth trees treeTruth
    job noteJob planned count bound prepared done, gate.scope_eq.symm ▸ gate⟩

private theorem scheduled_at {jobs receipts} {index : Nat} {r : Receipt}
    (ok : scheduled jobs receipts = true) (found : receipts[index]? = some r) :
    jobs[index]? = some r.job := by
  induction receipts generalizing jobs index with
  | nil => simp at found
  | cons head tail ih =>
    cases jobs with
    | nil => simp [scheduled] at ok
    | cons job jobs =>
      simp only [scheduled, Bool.and_eq_true, decide_eq_true_eq] at ok
      cases index with
      | zero =>
        have same : head = r := Option.some.inj found
        subst r
        exact congrArg some ok.1.symm
      | succ i =>
        cases h : head.ok with
        | false =>
          cases tail with
          | nil => simp at found
          | cons => simp [h] at ok
        | true =>
          simp [h] at ok
          exact ih (jobs := jobs) (index := i) ok.2.2 found

/-- Even on a failed or truncated prefix, any foreign row preempts signature
attribution. In particular a different spent-coin vector is not evidence
against a signature on the prepared signing context. -/
theorem check_rejects_foreign {scope : MixedBlockValidation.Prepared} {receipts : List Receipt}
    {index : Nat} {r : Receipt} (found : receipts[index]? = some r)
    (foreign : scope.prepared.jobs[index]? ≠ some r.job) :
    check scope receipts = .error .association := by
  unfold check
  split
  · rename_i ok
    exact (foreign (scheduled_at ok found)).elim
  · rfl

/-- The pure and staged finishers share this refusal with the actor gate.
No exchange truth or native interpretation is needed to classify it. -/
theorem finishers_reject_foreign {m : Type → Type} [Monad m]
    (hash : Blake2b256.Interpretation) (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) (exchange : List Request → m (List Reply))
    (history : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (notes : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (trees : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) {scope : MixedBlockValidation.Prepared} {receipts : List Receipt}
    {index : Nat} {r : Receipt} (found : receipts[index]? = some r)
    (foreign : scope.prepared.jobs[index]? ≠ some r.job) :
    finish hash sinsemilla pedersen scope receipts = .error .association ∧
    finishM exchange history notes trees job noteJob scope receipts = pure (.error .association) := by
  simp [finish, finishM, check_rejects_foreign found foreign, bind, Except.bind]

private theorem checked_member {projection jobs receipts xs job r}
    (h : checkList projection jobs receipts = .ok xs) (paired : (job, r) ∈ jobs.zip receipts) :
    ∃ out, checkOne projection job r = .ok out := by
  induction jobs generalizing receipts xs with
  | nil => simp at paired
  | cons first jobs ih =>
    cases receipts with
    | nil => simp at paired
    | cons head tail =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at paired
      cases e : checkOne projection first head with
      | error err => simp [checkList, e, bind, Except.bind] at h
      | ok v =>
        rcases paired with ⟨rfl, rfl⟩ | mem
        · exact ⟨v, e⟩
        · cases htail : checkList projection jobs tail with
          | error err => simp [checkList, e, htail, bind, Except.bind] at h
          | ok ys => exact ih htail mem

/-- The successful local execution owns the exact receipt and original
source occurrence. All signature conclusions are contained in `checked`;
this type has no native signature or coordinate-correctness premise. -/
structure Use (result : MixedBlockValidation.Accepted) (raw : ByteArray)
    (source : Occurrence) (receipt : Receipt) (checked : Checked source) : Prop where
  original : source.Original result.prepared result.commitments.projection raw
  paired : (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts
  shape : SourceReceiptShape result.prepared source.job receipt
  native : receipt.saplingAuthorization = some (checked.plan.batch source)

theorem Finished.useAt {scope result raw source receipt}
    (done : Finished scope result)
    (sourceAt : source.Original result.prepared result.commitments.projection raw)
    (paired : (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts)
    (shape : SourceReceiptShape result.prepared source.job receipt) :
    ∃ checked, Use result raw source receipt checked := by
  have scheduledPair : (source.job, receipt) ∈ scope.prepared.jobs.zip result.receipts := by
    simpa only [MixedBlockValidation.Accepted.prepared, done.scope_eq] using paired
  obtain ⟨xs, hx⟩ := done.checked
  unfold check at hx
  split at hx
  case isFalse => contradiction
  obtain ⟨out, checked⟩ := checked_member hx scheduledPair
  have sel : select scope.commitments.projection source.job = some source := by
    simpa only [MixedBlockValidation.Accepted.commitments, done.scope_eq] using sourceAt.selected
  cases hb : checkBundle source receipt with
  | error err => simp [checkOne, sel, hb, bind, Except.bind] at checked
  | ok b => exact ⟨b.val, sourceAt, paired, shape, b.property⟩

theorem Use.sourcePlan {result raw source receipt checked} (use : Use result raw source receipt checked) :
    SourcePlan group Blake2b256.hash source checked.plan := by
  obtain ⟨tree, ht, hm⟩ := checked.message
  exact ⟨checked.fields, hm ▸ signingTree_sound use.original.wire ht⟩

theorem Use.spendSignature {result raw source receipt checked} {index : Nat} {inputs : SpendInputs}
    (use : Use result raw source receipt checked) (found : checked.plan.spends[index]? = some inputs) :
    ∃ span : Span, source.component.spendAuthSigs[index]? = some span ∧
      Zcash.Pools.Sapling.Statement.RedJubjub.SpendValid group crypto inputs.rk checked.plan.message (span.extract raw) := by
  obtain ⟨span, hs, signature⟩ := checked.spends.atLeft found
  exact ⟨span, hs, by simpa only [use.original.bytes] using signature⟩

theorem Use.bindingSignature {result raw source receipt checked} (use : Use result raw source receipt checked) :
    Zcash.Pools.Sapling.Statement.RedJubjub.BindingValid group crypto checked.plan.bindingKey
      checked.plan.message (source.bindingSig.extract raw) := by
  simpa only [Binding, Occurrence.bindingSignature, use.original.bytes] using checked.binding

theorem Use.bindingKey {result raw source receipt checked} (_use : Use result raw source receipt checked) :
    checked.plan.bindingKey = group.bindingKey (checked.plan.spends.map (·.cv))
      (checked.plan.outputs.map (·.cv)) source.balance := checked.fields.binding

theorem decoded {raw p} (read : SaplingAuthorization.Represented group raw p) :
    crypto.decodePoint raw = some p ∧ group.nonSmall p = true := by
  refine ⟨?_, read.external⟩
  rw [← show p.representation = raw from read.encoding]
  simpa [crypto, Primitives.RedJubjub.profile, Option.map_map] using
    congrArg (Option.map Subtype.val) (Jubjub.decodeWord_complete ⟨p, read.valid⟩)

/-- Canonical source bytes uniquely determine every admitted coordinate;
substituting any well-formed same-representation hint cannot change it. -/
theorem coordinate_unique {raw p q}
    (localPoint : SaplingAuthorization.Represented group raw p) (candidate : q.WellFormed)
    (same : q.Decodes raw) : p = q :=
  congrArg Subtype.val (Jubjub.unique (p := ⟨p, localPoint.valid⟩) (q := ⟨q, candidate⟩)
    ((show p.representation = raw from localPoint.encoding).trans (Eq.symm same)))

/-- Coverage starts at the *source* index, so a dropped final Spend or
silently truncated signature array cannot satisfy this conclusion. -/
theorem Use.originalSpend {result raw source receipt checked} {index : Nat} {view : Zcash.Pools.Sapling.WireV5.Spend.View}
    (use : Use result raw source receipt checked) (found : source.component.spends[index]? = some view) :
    ∃ (i : SpendInputs) (span : Span), checked.plan.spends[index]? = some i ∧
      source.component.spendAuthSigs[index]? = some span ∧
      crypto.decodePoint view.cv = some i.cv ∧ crypto.decodePoint view.rk = some i.rk ∧
      i.Admitted group ∧
      Primitives.RedJubjub.verify .spendAuth view.rk.toWireBytes checked.plan.message.val
        (span.extract raw) = true := by
  obtain ⟨i, hi, row⟩ := checked.fields.spends.atLeft found
  obtain ⟨span, hs, signed⟩ := use.spendSignature hi
  refine ⟨i, span, hi, hs, (decoded row.cv).1, (decoded row.rk).1, ⟨row.cv.external, row.rk.external⟩, ?_⟩
  apply (Primitives.RedJubjub.verify_iff _ _ _ _).mpr
  refine ⟨⟨i.rk, row.rk.valid⟩, congrArg Hash32.toWireBytes row.rk.encoding, ?_⟩
  exact (Primitives.RedJubjub.verifyPoint_iff _ _ _ _).mp ((Primitives.RedJubjub.tx_iff _ _ _ _).mpr signed)

theorem Use.originalOutput {result raw source receipt checked} {index : Nat} {view : Zcash.Pools.Sapling.WireV5.Output.View}
    (_use : Use result raw source receipt checked) (found : source.component.outputs[index]? = some view) :
    ∃ i : OutputInputs, checked.plan.outputs[index]? = some i ∧
      crypto.decodePoint view.cv = some i.cv ∧ crypto.decodePoint view.ephemeralKey = some i.ephemeralKey ∧
      i.Admitted group := by
  obtain ⟨i, hi, row⟩ := checked.fields.outputs.atLeft found
  exact ⟨i, hi, (decoded row.cv).1, (decoded row.ephemeral).1, row.cv.external, row.ephemeral.external⟩

/-- Replaying the original coordinate-witness checker on the already local
plan is deterministic. This is a consequence of local decoding, not a way
to recover the local plan from foreign coordinates. -/
theorem Use.accepted {result raw source receipt checked} (use : Use result raw source receipt checked) :
    AcceptedUse Blake2b256.hash result raw source receipt checked.plan := by
  refine ⟨use.original, use.paired, use.shape, use.sourcePlan, use.native, ?_⟩
  obtain ⟨proofs, sigs, outputs, _⟩ := Occurrence.inventory use.original
  have spends := zip_hint (spendCall source.transaction.bytes) SaplingSpendCall.inputs
    (fun i => i.instanceValues.map Fin.val) (fun _ _ => rfl) (xs := checked.plan.spends)
    (ys := source.component.spendProofs.zip source.component.spendAuthSigs)
    (by simp [List.length_zip, proofs, sigs, checked.fields.spends.lengths])
  have outs := zip_hint (outputCall source.transaction.bytes) SaplingOutputCall.inputs
    (fun i => i.instanceValues.map Fin.val) (fun _ _ => rfl) (xs := checked.plan.outputs)
    (ys := source.component.outputProofs) (by rw [outputs, checked.fields.outputs.lengths])
  simp only [Plan.batch, spends, outs]
  obtain ⟨tree, ht, hm⟩ := checked.message
  have built := buildPlan_exact (hash := Blake2b256.hash) checked.fields ht
  rw [hm] at built
  exact built

/-- The locally checked plan is exactly the one at the installed accounting
or note-history site, not another valid plan with the same signed balance. -/
theorem Finished.matchUse {scope result raw source receipt plan}
    (done : Finished scope result) (site : AcceptedUse Blake2b256.hash result raw source receipt plan) :
    ∃ checked, Use result raw source receipt checked ∧ checked.plan = plan := by
  obtain ⟨checked, use⟩ := done.useAt site.original site.paired site.shape
  have batch := Option.some.inj (use.native.symm.trans site.observed)
  have built := use.accepted.constructed
  rw [batch] at built
  exact ⟨checked, use, Except.ok.inj (built.symm.trans site.constructed)⟩

/-- Residual pairing outcomes only. The native operation may still be a combined
batch, but neither a native SpendAuth nor a binding truth is requested here. -/
structure ProofBatchSound (native : Native) (alg : Algorithms) (job : Job) (batch : SaplingBatch) : Prop where
  spend : native.queued job batch → native.validated job batch →
    ∀ (index : Nat) (row : SaplingSpendCall) (i : SpendInputs), batch.spends[index]? = some row →
      row.inputs = i.instanceValues.map Fin.val → alg.spendProof batch.spendKeySha256 i.instanceValues row.proof
  output : native.queued job batch → native.validated job batch →
    ∀ (index : Nat) (row : SaplingOutputCall) (i : OutputInputs), batch.outputs[index]? = some row →
      row.inputs = i.instanceValues.map Fin.val → alg.outputProof batch.outputKeySha256 i.instanceValues row.proof

structure ProofMeaning (alg : Algorithms) (p : Primitives) : Prop where
  spend : ∀ (i : SpendInputs) proof, i.Domain → i.Admitted group →
    alg.spendProof spendKey i.instanceValues proof → ∃ w, SpendMeaning group p i w
  output : ∀ (i : OutputInputs) proof, i.Domain → i.Admitted group →
    alg.outputProof outputKey i.instanceValues proof → ∃ w, OutputMeaning group p i w

theorem Use.verifiedProofs {result raw source receipt checked native alg}
    (use : Use result raw source receipt checked) (adapter : AdapterMeaning native receipt)
    (sound : ProofBatchSound native alg source.job (checked.plan.batch source)) :
    VerifiedProofs alg (transcript source receipt checked.plan) := by
  obtain ⟨queued, validated⟩ := adapter _ use.native use.shape.1.2.1
  rw [use.shape.1.1] at queued validated
  constructor
  · intro index i found
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, row, explicit, _⟩ :=
      use.sourcePlan.spendAt use.original found
    exact ⟨_, row, explicit, sound.spend queued validated index _ i row explicit⟩
  · intro index i found
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, row, explicit⟩ := use.sourcePlan.outputAt use.original found
    exact ⟨_, row, explicit, sound.output queued validated index _ i row explicit⟩

theorem Use.statements {result raw source receipt checked native alg p}
    (use : Use result raw source receipt checked) (adapter : AdapterMeaning native receipt)
    (sound : ProofBatchSound native alg source.job (checked.plan.batch source)) (meaning : ProofMeaning alg p) :
    Statements group p crypto raw source checked.plan := by
  obtain ⟨queued, validated⟩ := adapter _ use.native use.shape.1.2.1
  rw [use.shape.1.1] at queued validated
  constructor
  · intro index i found
    obtain ⟨_, proof, signature, _, _, _, _, _, _, _, related, hp, hs, _, _, _, _, _, _, row, explicit, _⟩ :=
      use.sourcePlan.spendAt use.original found
    obtain ⟨span, hspan, signed⟩ := use.spendSignature found
    have eq := Option.some.inj (hspan.symm.trans hs)
    have admitted : i.Admitted group := ⟨related.cv.external, related.rk.external⟩
    exact ⟨proof, signature, hp, hs, admitted,
      meaning.spend i (proof.extract raw) ⟨related.cv.valid, related.rk.valid⟩ admitted
        (sound.spend queued validated index _ i row explicit), eq ▸ signed⟩
  · intro index i found
    obtain ⟨_, proof, _, _, _, _, _, related, hp, _, _, _, _, row, explicit⟩ := use.sourcePlan.outputAt use.original found
    have admitted : i.Admitted group := ⟨related.cv.external, related.ephemeral.external⟩
    exact ⟨proof, hp, admitted, meaning.output i (proof.extract raw)
      ⟨related.cv.valid, related.ephemeral.valid⟩ admitted (sound.output queued validated index _ i row explicit)⟩
  · exact use.bindingSignature

/-- Replacement of unused foreign authorization meanings cannot change this
residual statement. It also cannot change `Use` or any local signature. -/
theorem proofSound_replace (native : Native) (alg : Algorithms) (job : Job) (batch : SaplingBatch)
    (spend : Point → Blake2b256.Digest → ByteArray → Prop) (binding : Point → Blake2b256.Digest → ByteArray → Prop) :
    ProofBatchSound native {alg with spendAuthorization := spend, bindingAuthorization := binding} job batch ↔
    ProofBatchSound native alg job batch :=
  ⟨fun h => ⟨h.spend, h.output⟩, fun h => ⟨h.spend, h.output⟩⟩

end Zcash.Validation.Historical.RedJubjub

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open SaplingAuthorization RedJubjub
open ActionAuthorization (TxView)

/-- Real accepted-use and installed Sapling balance at the original ordinal.
All unrelated source, receipt, note/tree and history checks stay in the shared
observation. This named route adds neither an arbitrary decoder nor native
signature truth to the interpretation. -/
theorem MixedStepObservation.localSapling {sha hash before raw receivedAt result scope} {ordinal : Nat}
    {tx : Transaction} {transaction : TxView}
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (done : Finished scope result) (parent : AcceptedHistory before)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (source : Occurrence) (receipt : Receipt) (checked : Checked source),
      Use result raw source receipt checked ∧ source.transaction = transaction ∧
      source.job.txIndex = ordinal ∧ tx.saplingBalance = source.balance ∧
      SourceMixedPoolComposition sha hash before raw receivedAt result ∧
      SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
      result.after.sapling.valueBalance = before.sapling.valueBalance + result.prepared.saplingDelta := by
  obtain ⟨source, receipt, original, same, index, balance, _, paired, shape⟩ :=
    observed.saplingAuthorizationOwner parent atTx indexed present
  obtain ⟨checked, use⟩ := done.useAt original paired shape
  obtain ⟨composition, ledger⟩ := observed.poolComposition parent
  exact ⟨source, receipt, checked, use, same, index, balance, composition, ledger,
    composition.composition.installed.sapling⟩

end Zcash.Validation.Historical.UtxoProvenance
