module

public import Zcash.Chain.Historical.SproutJoinSplit
public import Zcash.Validation.Historical.LocalJoinSplit
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Validation.Historical.LocalJoinSplit

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Upgrades.Historical (Era)

theorem Ed25519Deployment.adapter_preCanopy {era : Era} (rev : signatureRevision era = .preCanopy) :
    Ed25519Deployment.adapter .legacy era = .sodium1015 ∧
      Ed25519Deployment.adapter .modern era = .sodium1018ZcashPatches := by
  simp [Ed25519Deployment.adapter, rev]

theorem Ed25519Deployment.adapter_canopy {era : Era} (rev : signatureRevision era = .canopy) :
    Ed25519Deployment.adapter .modern era = .zip215 ∧
      Ed25519Deployment.supports .legacy era = false := by
  exact ⟨by simp [Ed25519Deployment.adapter, rev],
    by rw [Ed25519Deployment.supports, rev]; rfl⟩

end Zcash.Validation.Historical.JoinSplitPlan

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sprout.Statement
open JoinSplitPlan (Ed25519Deployment Ed25519Adapter LocalSignatureMode SignatureInput signatureRevision)

/-- The locally checked receipt observations, indexed by this accepted
source and selected authority. The ordinary inventory independently ties
these observations to original transaction spans and their signing digests. -/
def LocalJoinSplitAuthorization (deployment : Ed25519Deployment) (_blake : Blake2b256.Interpretation)
    (accepted : Accepted) : Prop :=
  ∀ r ∈ accepted.receipts, ∀ observation, r.sproutSignature = some observation →
    deployment.supports accepted.prepared.era = true ∧
      (deployment.adapter accepted.prepared.era).Valid Ed25519.concreteSha512
        ⟨signatureRevision accepted.prepared.era, observation.publicKey, observation.signature, observation.sighash⟩

theorem localSignatureReceipts_authorization {mode scope supplied result}
    (localOk : localSignatureReceipts mode scope supplied = .ok result.receipts)
    (scopeEq : result.checked.scope = scope) : LocalJoinSplitAuthorization mode.deployment blake result := by
  have run : JoinSplitPlan.normalizeSignatures Ed25519Adapter.verify mode scope.prepared
      scope.commitments.projection supplied = .ok result.receipts := by
    cases checked : JoinSplitPlan.normalizeSignatures Ed25519Adapter.verify mode scope.prepared
        scope.commitments.projection supplied <;>
      simp_all [localSignatureReceipts, Except.mapError]
  intro receipt member observation observed
  have good := JoinSplitPlan.normalizeSignatures_verified run member observed
  simp only [Accepted.prepared, scopeEq]
  exact ⟨good.1, (Ed25519Adapter.verify_eq_true_iff _ _).mp good.2⟩

theorem CheckedJoinSplit.localAuthorization {deployment blake accepted tx row}
    (checked : CheckedJoinSplit blake accepted tx row)
    (localChecked : LocalJoinSplitAuthorization deployment blake accepted) :
    (deployment.adapter accepted.prepared.era).Valid Ed25519.concreteSha512 tx.authorization.input := by
  obtain ⟨_, ok, selected⟩ := checked.inventory
  obtain ⟨planned, matched⟩ := JoinSplitPlan.check_success ok
  obtain ⟨r, mem, _, _, _, obs, _⟩ := JoinSplitPlan.signature_receipt matched selected
  have verified := (localChecked r mem _ obs).2
  obtain ⟨_, _, _, _, auth, _⟩ := JoinSplitPlan.transaction_source planned selected
  have revision : tx.authorization.input.revision = signatureRevision accepted.prepared.era := by rw [auth]; rfl
  have same : (⟨signatureRevision accepted.prepared.era, tx.authorization.observation.publicKey,
      tx.authorization.observation.signature, tx.authorization.observation.sighash⟩ : SignatureInput) =
        tx.authorization.input := by
    cases inputEq : tx.authorization.input with
    | mk rev key signature message =>
      simp only [inputEq] at revision
      simp [JoinSplitPlan.AuthorizationCall.observation, inputEq, revision]
  rwa [same] at verified

/-- Hidden-note conclusions keep only the actual proof verifier,
proof-specific extraction and circuit correspondence premises. Local
Ed25519 validity is a conclusion, not a meaning supplied by the caller. -/
theorem CheckedJoinSplit.localStatement {sha blake before cursor time accepted tx row native circuit deployment}
    (checked : CheckedJoinSplit blake accepted tx row)
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (invariant : StateInvariant before)
    (localChecked : LocalJoinSplitAuthorization deployment blake accepted)
    (provider : JoinSplitProofProvider native before (cursor.bytes.extract cursor.position cursor.limit) accepted)
    (extract : row.Extracts native circuit) (correct : row.CircuitCorrespondence circuit) :
    (deployment.adapter accepted.prepared.era).Valid Ed25519.concreteSha512 tx.authorization.input ∧
      JoinSplitEffects before accepted row.site ∧
      ∃ assignment w, circuit.Satisfies row.input assignment ∧ circuit.witness assignment = some w ∧
        Holds row.input.inputs w ∧
        w.hiddenDelta = row.site.description.fields.vpubOld - row.site.description.fields.vpubNew ∧
        row.site.leaves = [(w.new 0).commitment, (w.new 1).commitment] :=
  ⟨checked.localAuthorization localChecked,
    checked.proofStatement source invariant (checked.nativeProof source provider) extract correct⟩

theorem finishLocalSignatures_sprout {mode blake sinsemilla pedersen scope supplied ready result}
    (done : finishLocalSignatures mode blake sinsemilla pedersen scope supplied (some ready) = .ok result) :
    ∃ receipts, localSignatureReceipts mode scope supplied = .ok receipts ∧
      finishSprout blake sinsemilla pedersen scope ready receipts = .ok result := by
  cases gate : localSignatureReceipts mode scope supplied with
  | error e => simp [finishLocalSignatures, gate, bind, Except.bind] at done
  | ok receipts => exact ⟨receipts, rfl, by simpa [finishLocalSignatures, gate, bind, Except.bind] using done⟩

theorem finishLocalSignatures_authorization {mode blake sinsemilla pedersen scope supplied result sprout}
    (done : finishLocalSignatures mode blake sinsemilla pedersen scope supplied sprout = .ok result) :
    LocalJoinSplitAuthorization mode.deployment blake result := by
  cases gate : localSignatureReceipts mode scope supplied with
  | error e => simp [finishLocalSignatures, gate, bind, Except.bind] at done
  | ok receipts =>
    cases sprout with
    | none =>
      have finished : finish blake sinsemilla pedersen scope receipts = .ok result := by
        simpa [finishLocalSignatures, gate, bind, Except.bind] using done
      obtain ⟨_, scopeEq, receiptEq, _, _, _⟩ := finish_success_steps blake scope receipts result finished
      exact localSignatureReceipts_authorization (receiptEq.symm ▸ gate) scopeEq
    | some ready =>
      have finished : finishSprout blake sinsemilla pedersen scope ready receipts = .ok result := by
        simpa [finishLocalSignatures, gate, bind, Except.bind] using done
      have installed := finishSprout_installed finished
      exact localSignatureReceipts_authorization (installed.receiptsEq.symm ▸ gate) installed.scopeEq

theorem finishLocalSignaturesM_success_truthful
    {mode blake exchange history note sapling sinsemilla pedersen job noteJob scope supplied result sprout}
    (truth : ∀ req, Blake2b256.Batch.Truthful blake req (exchange req))
    (historyTruth : ∀ call req replies, history call req = .ok replies →
      Blake2b256.Batch.Truthful blake [req] replies)
    (noteTruth : NoteTreeStaged.Truthful sinsemilla note)
    (saplingTruth : SaplingTreeStaged.Truthful pedersen sapling)
    (done : finishLocalSignaturesM (m := Id) mode exchange history note sapling
      job noteJob scope supplied sprout = .ok result) :
    finishLocalSignatures mode blake sinsemilla pedersen scope supplied sprout = .ok result := by
  cases gate : localSignatureReceipts mode scope supplied with
  | error e => simp [finishLocalSignaturesM, gate, pure] at done
  | ok receipts =>
    cases sprout with
    | none =>
      have finished : finishM (m := Id) exchange history note sapling job noteJob scope receipts = .ok result := by
        simpa [finishLocalSignaturesM, gate] using done
      simpa [finishLocalSignatures, gate, bind, Except.bind] using
        finishM_success_truthful blake exchange truth history historyTruth note noteTruth sapling saplingTruth
          job noteJob scope receipts result finished
    | some ready =>
      have finished : finishSproutM (m := Id) exchange history note sapling job noteJob scope ready receipts =
          .ok result := by simpa [finishLocalSignaturesM, gate] using done
      simpa [finishLocalSignatures, gate, bind, Except.bind] using
        finishSproutM_success_truthful blake exchange truth history historyTruth note noteTruth sapling saplingTruth
          finished

/-- Principal installed result: successful selected completion on the exact
preparation establishes the original signature and the conditional statement
of the independently verified JoinSplit proof. No native signature
observation meaning or proof-system soundness is manufactured here. -/
theorem finishLocalSignatures_statement
    {sha blake sinsemilla pedersen before cursor time mode scope supplied ready accepted tx row native circuit}
    (source : PreparedSource sha blake before cursor time scope)
    (preparation : prepareBlock before scope.commitments.projection.block time = .ok scope.prepared)
    (done : finishLocalSignatures mode blake sinsemilla pedersen scope supplied (some ready) = .ok accepted)
    (checked : CheckedJoinSplit blake accepted tx row)
    (invariant : StateInvariant before)
    (provider : JoinSplitProofProvider native before (cursor.bytes.extract cursor.position cursor.limit) accepted)
    (extract : row.Extracts native circuit) (correct : row.CircuitCorrespondence circuit) :
    (mode.deployment.adapter accepted.prepared.era).Valid Ed25519.concreteSha512 tx.authorization.input ∧
      JoinSplitEffects before accepted row.site ∧
      ∃ assignment w, circuit.Satisfies row.input assignment ∧ circuit.witness assignment = some w ∧
        Holds row.input.inputs w ∧
        w.hiddenDelta = row.site.description.fields.vpubOld - row.site.description.fields.vpubNew ∧
        row.site.leaves = [(w.new 0).commitment, (w.new 1).commitment] := by
  obtain ⟨_, _, finished⟩ := finishLocalSignatures_sprout done
  exact checked.localStatement (finishSprout_source source preparation finished) invariant
    (finishLocalSignatures_authorization done) provider extract correct

/-- Look up a specific original description in the accepted block and recover
its transaction authorization, original signed bytes and digest. All are
selected by that occurrence, not by an index supplied by a verifier. -/
theorem finishLocalSignatures_at {sha blake sinsemilla pedersen before cursor time mode scope supplied ready accepted site}
    {i : Nat}
    (source : PreparedSource sha blake before cursor time scope)
    (preparation : prepareBlock before scope.commitments.projection.block time = .ok scope.prepared)
    (done : finishLocalSignatures mode blake sinsemilla pedersen scope supplied (some ready) = .ok accepted)
    (original : (SproutSource.fromOriginal accepted.commitments.projection)[i]? = some site) :
    ∃ (tx : JoinSplitPlan.TransactionCalls) (row : JoinSplitPlan.ProofCall) (view : JoinSplitPlan.TransactionView),
      row.site = site ∧ CheckedJoinSplit blake accepted tx row ∧
      accepted.commitments.projection.view.transactions[site.txIndex]? = some view.supported ∧
      tx.authorization.input.key = tx.authorization.authorization.publicKey.extract cursor.bytes ∧
      tx.authorization.input.signature = tx.authorization.authorization.signature.extract cursor.bytes ∧
      JoinSplitPlan.SigningSource Sha256.hash blake accepted.prepared.era view tx.authorization.input.message ∧
      (mode.deployment.adapter accepted.prepared.era).Valid Ed25519.concreteSha512 tx.authorization.input := by
  obtain ⟨_, _, finished⟩ := finishLocalSignatures_sprout done
  have installed := finishSprout_source source preparation finished
  obtain ⟨tx, row, same, checked⟩ := installed.checkedJoinSplit (List.mem_of_getElem? original)
  obtain ⟨_, compared, selected⟩ := checked.inventory
  obtain ⟨view, index, _, key, sig, message⟩ := JoinSplitPlan.authorization_source
    installed.prepared.commitments.projection (JoinSplitPlan.check_success compared).1 selected
  have indexEq := checked.source.2.2.2.1.symm.trans checked.source.2.2.2.2.2
  rw [← indexEq, same] at index
  exact ⟨tx, row, view, same, checked, index, key, sig, message,
    checked.localAuthorization (finishLocalSignatures_authorization done)⟩

theorem finishLocalSignaturesM_authorization
    {mode blake exchange history note sapling sinsemilla pedersen job noteJob scope supplied result sprout}
    (truth : ∀ req, Blake2b256.Batch.Truthful blake req (exchange req))
    (historyTruth : ∀ call req replies, history call req = .ok replies →
      Blake2b256.Batch.Truthful blake [req] replies)
    (noteTruth : NoteTreeStaged.Truthful sinsemilla note)
    (saplingTruth : SaplingTreeStaged.Truthful pedersen sapling)
    (done : finishLocalSignaturesM (m := Id) mode exchange history note sapling
      job noteJob scope supplied sprout = .ok result) :
    LocalJoinSplitAuthorization mode.deployment blake result :=
  finishLocalSignatures_authorization
    (finishLocalSignaturesM_success_truthful truth historyTruth noteTruth saplingTruth done)

theorem CheckedJoinSplit.localCanopyProtocol {blake accepted tx row}
    (checked : CheckedJoinSplit blake accepted tx row)
    (localChecked : LocalJoinSplitAuthorization .modern blake accepted)
    (revision : signatureRevision accepted.prepared.era = .canopy) :
    Ed25519.Valid Ed25519.concreteSha512 tx.authorization.input := by
  have valid := checked.localAuthorization localChecked
  rw [(JoinSplitPlan.Ed25519Deployment.adapter_canopy revision).1] at valid
  exact valid.2

end Zcash.Validation.Historical.MixedBlockValidation

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Validation.Historical.MixedBlockValidation
open Zcash.Pools.Sprout.Statement
open JoinSplitPlan (LocalSignatureMode)

/-- The selected pure checker carries the same prepared scope and selected
Sprout construction through the concrete signature gate. -/
@[no_expose]
def validateSproutLocalSignatures (p : Interpreters) (mode : LocalSignatureMode)
    (script : ScriptLocal.Profile := {}) : Checker Id := fun c input =>
  (do
    let source := input.source
    let scope ← (MixedBlockValidation.prepare p.sha p.blake c.active.state
      ⟨source.raw, 0, source.raw.size⟩ source.receivedAt).mapError Failure.prepare
    let ready ← (prepareSprout scope).mapError Failure.finish
    let receipts ← (localSignatureReceipts mode scope input.receipts).mapError Failure.finish
    unless script.check receipts do throw scriptAssociation
    let result ← (finishSprout p.blake p.sinsemilla p.pedersen scope ready receipts).mapError Failure.finish
    pure (Checked.mk result none none) : Except Failure (Checked c input))

theorem validateSproutLocalSignatures_success {p script mode c x} {ok : Checked c x}
    (done : validateSproutLocalSignatures p mode script c x = .ok ok) :
    SproutAcceptedSource p.sha p.blake c.active.state ⟨x.source.raw, 0, x.source.raw.size⟩
      x.source.receivedAt ok.result ∧ script.check ok.result.receipts = true ∧
        LocalJoinSplitAuthorization mode.deployment p.blake ok.result := by
  cases prep : MixedBlockValidation.prepare p.sha p.blake c.active.state
      ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt with
  | error e => simp [validateSproutLocalSignatures, prep, bind, Except.bind, Except.mapError] at done
  | ok scope =>
    cases built : prepareSprout scope with
    | error e => simp [validateSproutLocalSignatures, prep, built, bind, Except.bind, Except.mapError] at done
    | ok ready =>
      cases gate : localSignatureReceipts mode scope x.receipts with
      | error e =>
        simp [validateSproutLocalSignatures, prep, built, gate, bind, Except.bind, Except.mapError] at done
      | ok receipts =>
        by_cases scriptOk : script.check receipts = true
        · cases finished : finishSprout p.blake p.sinsemilla p.pedersen scope ready receipts with
          | error e =>
            simp [validateSproutLocalSignatures, prep, built, gate, scriptOk, finished, bind, Except.bind,
              Except.mapError] at done
          | ok value =>
            simp [validateSproutLocalSignatures, prep, built, gate, scriptOk, finished, bind, Except.bind,
              Except.mapError, pure, Except.pure] at done
            cases done
            have installed := finishSprout_installed finished
            exact ⟨finishSprout_source (prepare_success_source _ _ _ _ _ _ prep)
              (prepare_success_preparation _ _ _ _ _ _ prep) finished,
              installed.receiptsEq.symm ▸ scriptOk,
              localSignatureReceipts_authorization (installed.receiptsEq.symm ▸ gate) installed.scopeEq⟩
        · simp [validateSproutLocalSignatures, prep, built, gate, scriptOk, bind, Except.bind, Except.mapError] at done

/-- Certification couples each retained edge with its own local result. Prior
edges carry their previously established checks; a new occurrence never
borrows a result from the detached suffix. Script certification is tracked
independently by the ordinary Sprout history. -/
structure LocalSignatureHistory (p : Interpreters) (script : ScriptLocal.Profile)
    (deployment : JoinSplitPlan.Ed25519Deployment) (path : Path) : Prop where
  sprout : SproutHistory p script path
  checked : ∀ edge ∈ path.records, LocalJoinSplitAuthorization deployment p.blake edge.result

theorem LocalSignatureHistory.ofEmpty {p script deployment path} (history : SproutHistory p script path)
    (empty : path.records = []) : LocalSignatureHistory p script deployment path :=
  ⟨history, by simp [empty]⟩

structure LocalSignatureCheckerRefines (p : Interpreters) (script : ScriptLocal.Profile)
    (deployment : JoinSplitPlan.Ed25519Deployment) (check : Checker Id) : Prop where
  sprout : SproutCheckerRefines p script check
  localSignatures : ∀ c x ok, check c x = .ok ok → LocalJoinSplitAuthorization deployment p.blake ok.result

theorem validateSproutLocalSignatures_refines (p : Interpreters) (mode : LocalSignatureMode)
    (script : ScriptLocal.Profile) :
    LocalSignatureCheckerRefines p script mode.deployment (validateSproutLocalSignatures p mode script) := by
  refine ⟨?_, fun _ _ _ done => (validateSproutLocalSignatures_success done).2.2⟩
  intro c x ok done
  have success := validateSproutLocalSignatures_success done
  exact ⟨success.1, success.2.1⟩

/-- At the staged boundary the authorizer may enrich Script receipts, but the
signature rows used by the finisher must be the rows computed by the same
local gate, not provider verdicts. The only extra premise is this transport
association on the actual candidate and returned receipts. -/
theorem validateSproutM_localSignatureRefines {p script mode} {backend : Backend Id}
    (ordinary : SproutCheckerRefines p script (validateSproutM backend script))
    (gate : ∀ c x ok, validateSproutM backend script c x = .ok ok →
      ∀ scope, prepareM backend c x.source = .ok scope →
        ∃ rows, localSignatureReceipts mode scope x.receipts = .ok rows ∧
          ∀ r ∈ (backend.authorize scope x.receipts : Exchanges Id).receipts,
            r.sproutSignature.isSome = true → r ∈ rows) :
    LocalSignatureCheckerRefines p script mode.deployment (validateSproutM backend script) := by
  refine ⟨ordinary, ?_⟩
  intro c x ok done
  obtain ⟨scope, ready, prepared, _, _, finished⟩ := validateSproutM_steps done
  obtain ⟨rows, checked, bound⟩ := gate c x ok done scope prepared
  let calls : Exchanges Id := backend.authorize scope x.receipts
  have returned : ok.result.checked.scope = scope ∧ ok.result.receipts = calls.receipts := by
    cases guard : checkSproutRefusal scope calls.receipts with
    | error e => simp [finishSproutM, guard, calls, pure] at finished
    | ok u =>
      cases u
      have shared : finishM (m := Id) calls.blake calls.history calls.note calls.sapling backend.job
          calls.noteJob scope calls.receipts (some ready) = .ok ok.result := by
        simpa [finishSproutM, guard, calls] using finished
      obtain ⟨scopeEq, receiptEq, _, _⟩ := finishM_proofInputs _ _ _ _ _ _ _ _ _ shared
      exact ⟨scopeEq, receiptEq⟩
  have computed : JoinSplitPlan.normalizeSignatures JoinSplitPlan.Ed25519Adapter.verify mode scope.prepared
      scope.commitments.projection x.receipts = .ok rows := by
    cases h : JoinSplitPlan.normalizeSignatures JoinSplitPlan.Ed25519Adapter.verify mode scope.prepared
      scope.commitments.projection x.receipts <;> simp_all [localSignatureReceipts, Except.mapError]
  intro receipt member obs echo
  have verified := JoinSplitPlan.normalizeSignatures_verified computed
    (bound receipt (returned.2 ▸ member) (by simp [echo])) echo
  simp only [Accepted.prepared, returned.1]
  exact ⟨verified.1, (JoinSplitPlan.Ed25519Adapter.verify_eq_true_iff _ _).mp verified.2⟩

private theorem suffix_records {base edges tip} (h : Suffix base edges tip) :
    tip.records = edges.reverse ++ base.records := by
  induction h with
  | here => rfl
  | next _ ih => simp [List.reverse_append, ih]

private theorem rebuild_localSignatures {p script deployment check work progress blocks result}
    (sound : LocalSignatureCheckerRefines p script deployment check)
    (before : LocalSignatureHistory p script deployment work.active)
    (done : rebuildM check work progress blocks = .ok result) :
    LocalSignatureHistory p script deployment result.active := by
  induction blocks generalizing work progress with
  | nil => change Except.ok work = _ at done; cases done; exact before
  | cons input rest ih =>
    cases accepted : check work input with
    | error e => simp [rebuildM, accepted, bind, pure] at done
    | ok ok =>
      have success := sound.sprout _ _ _ accepted
      have next : LocalSignatureHistory p script deployment (install ok).active := by
        refine ⟨.step before.sprout success.1 success.2, ?_⟩
        intro edge mem
        rcases List.mem_cons.mp mem with rfl | old
        · exact sound.localSignatures _ _ _ accepted
        · exact before.checked _ old
      exact ih next (by simpa [rebuildM, accepted, bind, pure] using done)

theorem LocalSignatureCheckerRefines.publish {p script deployment check c keys blocks}
    (sound : LocalSignatureCheckerRefines p script deployment check)
    (prior : LocalSignatureHistory p script deployment c.active)
    (done : (switchM check c keys blocks).failure = none) :
    LocalSignatureHistory p script deployment (switchM check c keys blocks).published.active := by
  cases cut : rewind c.generation c.active keys with
  | error e => simp [switchM, Zcash.Chain.Retained.switchM, cut, pure] at done
  | ok base =>
    obtain ⟨history, old, discarded, _⟩ := prior.sprout.rewind cut
    have kept : LocalSignatureHistory p script deployment base := by
      refine ⟨history, fun edge mem => prior.checked edge ?_⟩
      rw [suffix_records discarded]
      exact List.mem_append_right _ mem
    cases built : rebuildM check ⟨base, c.generation⟩ 0 blocks with
    | error e => simp [switchM, Zcash.Chain.Retained.switchM, cut, built, bind, pure,
        settle, Zcash.Chain.Retained.settle] at done
    | ok work =>
      have newly := rebuild_localSignatures sound kept built
      simp only [switchM, Zcash.Chain.Retained.switchM, cut, built, bind, pure,
        settle, Zcash.Chain.Retained.settle]
      split <;> exact newly

theorem switchSproutLocalSignatures_history {p script mode c keys blocks}
    (prior : LocalSignatureHistory p script mode.deployment c.active)
    (done : (switchM (validateSproutLocalSignatures p mode script) c keys blocks).failure = none) :
    LocalSignatureHistory p script mode.deployment
      (switchM (validateSproutLocalSignatures p mode script) c keys blocks).published.active :=
  (validateSproutLocalSignatures_refines p mode script).publish prior done

/-- Read the original JoinSplit at the retained occurrence after a successful
switch. The installed source and local validity are consequences of actual
checking (or the certified common prefix), independent of native signatures. -/
theorem switchSproutLocalSignatures_authorization {p script mode c keys blocks}
    (prior : LocalSignatureHistory p script mode.deployment c.active)
    (done : (switchM (validateSproutLocalSignatures p mode script) c keys blocks).failure = none)
    {edge : Edge}
    (retained : edge ∈ (switchM (validateSproutLocalSignatures p mode script) c keys blocks).published.active.records)
    {site : SproutSource.Occurrence}
    (original : site ∈ SproutSource.fromOriginal edge.result.commitments.projection) :
    ∃ tx row, row.site = site ∧ CheckedJoinSplit p.blake edge.result tx row ∧
      (mode.deployment.adapter edge.result.prepared.era).Valid Ed25519.concreteSha512 tx.authorization.input ∧
      JoinSplitEffects edge.before edge.result site := by
  have installed := switchSproutLocalSignatures_history prior done
  obtain ⟨tx, row, same, checked, effects⟩ := installed.sprout.checkedJoinSplit retained original
  exact ⟨tx, row, same, checked, checked.localAuthorization (installed.checked edge retained), effects⟩

theorem switchSproutLocalSignatures_retains_on_failure {p script mode c keys blocks}
    (prior : LocalSignatureHistory p script mode.deployment c.active)
    (failed : (switchM (validateSproutLocalSignatures p mode script) c keys blocks).failure ≠ none) :
    LocalSignatureHistory p script mode.deployment
      (switchM (validateSproutLocalSignatures p mode script) c keys blocks).published.active := by
  rwa [atomic_failure failed]

end Zcash.Chain.Historical.Branch
