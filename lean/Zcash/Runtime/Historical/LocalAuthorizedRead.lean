import Zcash.Runtime.Historical.LocalSourceRead
import Zcash.Runtime.Historical.WorkerPhgr
import Zcash.Chain.Historical.Ironwood.LocalInstalled
import Zcash.Validation.Historical.SaplingGroth16.LocalProofs
import Zcash.Validation.Historical.SaplingGroth16.Composition
import Zcash.Validation.Historical.JoinSplitPlan.SourceProofs
import Zcash.Chain.Historical.SaplingLocalOccurrence

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Upgrades.Historical
open JoinSplitPlan WorkerAuthorization WorkerReplay

private abbrev Concrete := WorkerLocalExecution.interpretations

/-- The locally owned authorizations on one actual returned edge. The
ordinary finisher supplies original transaction/receipt association and the
shielded inventories; the authorizer supplies proof ownership and the
meaning of each locally produced JoinSplit signature observation. -/
structure AuthorizationObserved (sdk : Ed25519Deployment) (keys : SaplingGroth16.Keys)
    (edge : Edge) : Prop where
  localProofs : LocalProofObserved Concrete Ironwood.LocalDecision.check .fullLocal (some keys) edge
  phgr : PhgrVerified edge.result.checked.scope
  groth16 : Groth16Verified edge.result.checked.scope
  signature : MixedBlockValidation.LocalJoinSplitAuthorization sdk Blake2b256.hash edge.result

set_option maxHeartbeats 3000000 in
theorem authorization_of_checked {sdk providers equihash replay limit controller input}
    {ok : Checked controller input} (selection : StartupSelection sdk providers)
    (ran : Returned (attemptWith providers limit (configured providers equihash replay) controller input) (.ok ok)) :
    AuthorizationObserved sdk selection.saplingKey (recorded ok) := by
  have laws := WorkerLocalExecution.configuredLocalIO
    (WorkerLocalExecution.LocalSelection.ofStartup selection.startup) equihash replay
  have phgr : providers.proofRoute.phgr.mode ≠ .native := by
    rw [selection.proofRoute]
    exact fun h => Groth16Mode.noConfusion h
  have groth : providers.sproutGroth16.mode ≠ .native := by
    change providers.proofRoute.groth16.mode ≠ .native
    rw [selection.proofRoute]
    exact fun h => Groth16Mode.noConfusion h
  have proof := (WorkerLocalExecution.configured_attempt
    (WorkerLocalExecution.LocalSelection.ofStartup selection.startup) selection.startup.sprout ran).1
  rw [selection.sapling] at proof
  let stateLaws : StateIOExchanges Concrete providers (configured providers equihash replay) :=
    ⟨laws.resources, laws.preparation, laws.completion⟩
  have ownPhgr (b : Backend Transport) (issued : Returned (backend providers) b) :
      PhgrProofAuthorizer providers (configured providers equihash replay b) := by
    intro scope rows calls returned
    rw [configuredCall] at returned
    apply worker_phgrAuthorizer phgr issued (equihash && !providers.state.verdicts)
      scope (suppliedRows providers replay rows) calls
    cases h : (equihash && !providers.state.verdicts) <;>
      simpa only [h, Bool.false_eq_true, ↓reduceIte, id_eq] using returned
  have ownGroth (b : Backend Transport) (issued : Returned (backend providers) b) :
      JoinSplitProofAuthorizer providers (configured providers equihash replay b) := by
    intro scope rows calls returned
    rw [configuredCall] at returned
    have plain := selectedState_returned returned
    apply worker_sproutAuthorizer groth issued (equihash && !providers.state.verdicts)
      scope (suppliedRows providers replay rows) calls
    cases h : (equihash && !providers.state.verdicts) <;>
      simpa only [h, Bool.false_eq_true, ↓reduceIte, id_eq] using plain
  have ownSignature (b : Backend Transport) (issued : Returned (backend providers) b) :
      JoinSplitSignatureAuthorizer sdk (configured providers equihash replay b) := by
    intro scope rows calls returned
    rw [configuredCall] at returned
    have plain := selectedState_returned returned
    apply worker_signatureAuthorizer selection.startup.signatures issued (equihash && !providers.state.verdicts)
      scope (suppliedRows providers replay rows) calls
    cases h : (equihash && !providers.state.verdicts) <;>
      simpa only [h, Bool.false_eq_true, ↓reduceIte, id_eq] using plain
  have p := attemptWith_phgr_installed (p := Concrete) stateLaws ownPhgr ran
  have g := attemptWith_groth16_installed (p := Concrete) stateLaws ownGroth ran
  have s := attemptWith_joinsplitAuthorization (p := Concrete) stateLaws ownSignature ran
  exact ⟨proof, p.verified, g.verified, s⟩

private theorem target_call {prepared projection inventory target}
    (planned : plan Sha256.hash Blake2b256.hash prepared projection = .ok inventory)
    (atTarget : target.At projection.view.transactions 0) :
    ∃ tx ∈ inventory, ∃ digest,
      signingMessage Sha256.hash Blake2b256.hash prepared.era target = .ok digest ∧
      tx.authorization = makeAuthorization prepared target (target.authorization.materialize target.view.bytes) digest ∧
      tx.proofs = exactProofs Blake2b256.hash prepared target := by
  have count := (plan_authorization_count planned target.txIndex).1.mpr ⟨target, rfl, atTarget⟩
  have member : target.txIndex ∈ inventory.map (fun tx => tx.authorization.job.txIndex) := by
    by_contra miss
    have zero := List.count_eq_zero_of_not_mem miss
    omega
  obtain ⟨tx, listed, ordinal⟩ := List.mem_map.mp member
  obtain ⟨selected, digest, atSelected, computed, auth, proofs⟩ := transaction_source planned listed
  have index : selected.txIndex = target.txIndex := by
    rw [auth] at ordinal
    exact ordinal
  obtain ⟨i, ti, atTx, _, targetAuth⟩ := atTarget
  obtain ⟨j, tj, atOther, _, selectedAuth⟩ := atSelected
  have sameIndex : j = i := by omega
  subst j
  have sameView : selected.view = target.view := by
    have select (view : TransactionView) : TransactionView.select view.supported = some view := by
      cases view <;> rfl
    have view := congrArg (Option.map TransactionView.select) (atOther.symm.trans atTx)
    simpa only [Option.map_some, select, Option.some.injEq] using view
  have sameAuth : selected.authorization = target.authorization :=
    Option.some.inj (selectedAuth.symm.trans (sameView.symm ▸ targetAuth))
  have same : selected = target := by
    cases selected
    cases target
    congr
  subst selected
  exact ⟨tx, listed, digest, computed, auth, proofs⟩

private theorem row_branch {prepared target row}
    (member : row ∈ exactProofs Blake2b256.hash prepared target) : row.branchId = branchId prepared.era := by
  obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp member
  rfl

private theorem row_format {prepared target row}
    (member : row ∈ exactProofs Blake2b256.hash prepared target) : row.format = target.view.format := by
  obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp member
  rfl

private theorem grothEra {scope : MixedBlockValidation.Prepared} {target : Target} {cursor}
    (original : MixedBlockProjection.Source Sha256.hash Blake2b256.hash cursor scope.commitments.projection)
    (transactions : LocalOriginalGates.TransactionAdmission scope.prepared.before scope)
    (atTarget : target.At scope.commitments.projection.view.transactions 0)
    (format : target.view.format = 4) : scope.prepared.era ≠ .sprout ∧ scope.prepared.era ≠ .overwinter := by
  obtain ⟨index, ordinal, atView, _, _⟩ := atTarget
  cases shape : target.view with
  | effectiveV2 | v3 => simp [shape, TransactionView.format] at format
  | v4 view =>
    have indexed : scope.commitments.projection.view.transactions[index]? = some (.v4 view) := by
      simpa only [shape, TransactionView.supported] using atView
    obtain ⟨_, tx, _, atTx, _⟩ := original.transaction_at_role indexed
    have admitted := (transactions tx (List.mem_of_getElem? atTx)).2.1
    obtain ⟨version, flag, _⟩ := UtxoProvenance.v4Fields original atTx indexed
    have wire := ((SproutSource.mixed_wire original).transaction_at indexed).1
    change Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next at wire
    obtain ⟨rawVersion, overwintered, _⟩ := wire.2.2.2.choose_spec.2.1
    constructor <;> intro era <;> simp [SourceTransactionFormat, era, flag, version, rawVersion, overwintered] at admitted

/-- JoinSplit equations and Ed25519 validity for the original occurrences,
not for independently supplied requests. The three key-package types used
here and by `Allowed` select unique checked artifacts. -/
theorem AuthorizationObserved.joinSplit {sdk keys edge}
    (seen : AuthorizationObserved sdk keys edge)
    (transactions : LocalOriginalGates.TransactionAdmission edge.result.prepared.before edge.result.checked.scope)
    (phgr : PHGR.SelectedKey) (groth : Groth16.SelectedSproutKey) :
    LocalOriginalRows.JoinSplitSource sdk phgr groth edge.result.checked.scope := by
  obtain ⟨out, same, done⟩ := seen.localProofs
  obtain ⟨inventory, compared⟩ := done.checks.joinSplit
  rw [same] at compared
  have ⟨planned, matched⟩ := check_success compared
  have original := done.source.preparation.commitments.projection
  rw [same] at original
  constructor
  · intro target atTarget row atRow
    obtain ⟨tx, member, _, _, _, proofs⟩ := target_call planned atTarget
    have inTx : row ∈ tx.proofs := proofs.symm ▸ atRow
    cases revision : row.input.revision with
    | phgr =>
      have checked := seen.phgr.proof planned member inTx revision
      obtain ⟨key, equation⟩ := checked.equation
      have phases := checked.profile.2
      rw [row_branch atRow] at phases
      change (match row.input.revision with | .phgr => _ | .groth16 => _)
      rw [revision]
      refine ⟨?_, phgr.unique key ▸ equation⟩
      have sprout (e : Era) : branchId e = branchId .sprout → e = .sprout := by cases e <;> decide
      have overwinter (e : Era) : branchId e = branchId .overwinter → e = .overwinter := by cases e <;> decide
      exact phases.elim (fun ⟨fmt, era⟩ => .inl ⟨fmt, sprout _ era⟩)
        (fun ⟨fmt, era⟩ => .inr ⟨fmt, overwinter _ era⟩)
    | groth16 =>
      have checked := seen.groth16.proof planned member inTx revision
      obtain ⟨key, equation⟩ := checked.equation
      have eras := grothEra original transactions atTarget ((row_format atRow).symm.trans checked.format)
      simpa only [LocalOriginalRows.ProofEquation, revision] using
        And.intro checked.format (And.intro eras.1 (And.intro eras.2 (groth.unique key ▸ equation)))
  · intro target digest atTarget signing
    obtain ⟨tx, member, computed, digestAt, authorization, _⟩ := target_call planned atTarget
    obtain ⟨_, _, atTx, _, _⟩ := atTarget
    have wire := ((SproutSource.mixed_wire original).transaction_at atTx).1
    have equalDigest := Except.ok.inj (((signingMessage_source _ _ _ _ wire _).2 signing).symm.trans digestAt)
    subst computed
    obtain ⟨row, rowAt, _, _, _, observation, _⟩ := signature_receipt matched member
    have signed := (seen.signature row rowAt _ observation).2
    rw [authorization] at signed
    simpa [MixedBlockValidation.Accepted.prepared, makeAuthorization, AuthorizationCall.observation] using signed

open SaplingAuthorization (Rows)

/-- Both Sapling key packages certify decoding the same pinned Spend and
Output artifacts. No additional key-agreement hypothesis is needed. -/
theorem saplingKeys_eq (left right : SaplingGroth16.Keys) : left = right := by
  obtain ⟨ls, lo⟩ := left
  obtain ⟨rs, ro⟩ := right
  cases Groth16.selectedKey_unique ls rs
  cases Groth16.selectedKey_unique lo ro
  rfl

private theorem rows_equations {keys : SaplingGroth16.Keys} {raw kind inputs spans}
    (rows : SaplingGroth16.ProofRows keys.Computed raw kind inputs spans) :
    SaplingGroth16.EquationRows keys raw kind inputs spans := by
  induction rows with
  | nil => exact .nil
  | cons h _ ih => exact .cons (Groth16.checkSaplingProof_iff.mp h) ih

/-- The two original Sapling formats retain their own signature policies,
messages and byte spans. These are equations, not receipt-success flags. -/
def SaplingEquations {keys : SaplingGroth16.Keys} : SaplingGroth16.LocalSite keys → Prop
  | .v4 source checked =>
    Rows (SaplingGroth16.V4SpendSignature source checked.plan.message) source.transaction.spends checked.plan.spends ∧
    SaplingV4.BindingValid source.policy RedJubjub.group RedJubjub.crypto checked.plan.bindingKey
      checked.plan.message source.bindingSignature ∧
    SaplingGroth16.EquationRows keys source.transaction.bytes .spend checked.plan.spends
      (source.transaction.spends.map (·.proofSpan)) ∧
    SaplingGroth16.EquationRows keys source.transaction.bytes .output checked.plan.outputs
      (source.transaction.saplingOutputs.map (·.proofSpan))
  | .modern source checked =>
    RedJubjub.Spends source checked.signatures.plan ∧ RedJubjub.Binding source checked.signatures.plan ∧
    SaplingGroth16.EquationRows keys source.transaction.bytes .spend checked.signatures.plan.spends source.component.spendProofs ∧
    SaplingGroth16.EquationRows keys source.transaction.bytes .output checked.signatures.plan.outputs source.component.outputProofs

private theorem saplingEquations {keys} (site : SaplingGroth16.LocalSite keys) : SaplingEquations site := by
  cases site with
  | v4 _ checked => exact ⟨checked.spendSignatures, checked.binding,
      rows_equations checked.spendProofs, rows_equations checked.outputProofs⟩
  | modern _ checked => exact ⟨checked.signatures.spends, checked.signatures.binding,
      rows_equations checked.spends, rows_equations checked.outputs⟩

/-- A scheduled Sapling job has a location in the exact ordered returned
inventory, including output-only jobs which still require Binding. -/
theorem AuthorizationObserved.saplingAt {sdk keys edge job}
    (seen : AuthorizationObserved sdk keys edge)
    (member : job ∈ edge.result.prepared.jobs) (kind : job.kind = .sapling) :
    ∃ (out : Ironwood.Finished Ironwood.LocalDecision.check) (_same : out.result = edge.result)
      (inventory : SaplingGroth16.LocalChecked keys out.result.checked.scope)
      (i : Nat) (site : SaplingGroth16.LocalSite keys),
      out.sapling = some ⟨keys, inventory⟩ ∧ inventory.sites[i]? = some site ∧
      site.Selected out.result.checked.scope job ∧ SaplingEquations site := by
  obtain ⟨out, same, done⟩ := seen.localProofs
  obtain ⟨inventory, returned, _⟩ := done.source.sapling
  obtain ⟨i, site, atSite, selected⟩ := inventory.atJob
    (by simpa only [same, MixedBlockValidation.Accepted.prepared] using member) kind
  exact ⟨out, same, inventory, i, site, returned, atSite, selected, saplingEquations site⟩

/-- A covered Action job has the selected source and verification plan in
the actual returned inventory, with both RedPallas roles and the original
aggregate-verifier decision. -/
theorem AuthorizationObserved.actionAt {sdk keys edge} {i : Nat} {job : Job}
    (seen : AuthorizationObserved sdk keys edge) (parent : StateInvariant edge.before)
    (atJob : (Ironwood.LocalAuthorization.jobs edge.result.checked.scope)[i]? = some job) :
    ∃ (out : Ironwood.Finished Ironwood.LocalDecision.check) (_same : out.result = edge.result)
      (inventory : Ironwood.LocalAuthorization.Inventory Ironwood.LocalDecision.check out.result.checked.scope)
      (site : Ironwood.LocalAuthorization.Site Ironwood.LocalDecision.check out.result.checked.scope),
      out.action = some inventory ∧ inventory.val[i]? = some site ∧ site.source.job = job ∧
      site.source.Original edge.result.prepared edge.result.commitments.projection edge.source.raw ∧
      ActionAuthorization.SourcePlan Zcash.Primitives.Pallas.group Blake2b256.hash site.source site.plan ∧
      Ironwood.LocalDecision.check (Ironwood.input site.source site.plan) = .accepted ∧
      site.Signatures (RedPallas.algorithms Ironwood.LocalDecision.aggregate) := by
  obtain ⟨out, same, done⟩ := seen.localProofs
  obtain ⟨inventory, site, returned, atSite, owner, full, original, plan, _, _⟩ :=
    done.source.fullActionAt parent (by simpa only [same] using atJob)
  exact ⟨out, same, inventory, site, returned, atSite, owner, by simpa only [same] using original,
    plan, site.ran, site.localSignatures full⟩

private theorem rows_exists {R : α → β → Prop} {xs ys} (rows : Rows R xs ys) :
    ∀ x ∈ xs, ∃ y, R x y := by
  induction rows with
  | nil => simp
  | @cons x y xs ys head _ ih =>
    intro a atRow
    rcases List.mem_cons.mp atRow with rfl | rest
    · exact ⟨y, head⟩
    · exact ih a rest

private theorem rows_unique {R : α → β → Prop} {xs ys zs}
    (left : Rows R xs ys) (right : Rows R xs zs)
    (unique : ∀ {x y z}, R x y → R x z → y = z) : ys = zs := by
  induction left generalizing zs with
  | nil => cases right; rfl
  | cons head _ ih =>
    cases right with
    | cons other tail => rw [unique head other, ih tail]

open Zcash.Pools.Sapling.Statement.Jubjub (Represented decodeWord decodeWord_complete)

private theorem saplingPoint_eq {g raw a b}
    (left : SaplingAuthorization.Represented g raw a) (right : SaplingAuthorization.Represented g raw b) :
    a = b := by
  let p : Represented := ⟨a, left.valid⟩
  let q : Represented := ⟨b, right.valid⟩
  have l : (decodeWord raw).map (·.val) = some p := by
    rw [← show a.representation = raw from left.encoding]
    exact decodeWord_complete p
  have r : (decodeWord raw).map (·.val) = some q := by
    rw [← show b.representation = raw from right.encoding]
    exact decodeWord_complete q
  exact congrArg Subtype.val (Option.some.inj (l.symm.trans r))

private theorem saplingV4Spend_eq {g s a b}
    (l : SaplingV4.SpendSource g s a) (r : SaplingV4.SpendSource g s b) : a = b := by
  have anchor := Option.some.inj (l.anchor.symm.trans r.anchor)
  have cv := saplingPoint_eq l.cv r.cv
  have nf := l.nullifier.trans r.nullifier.symm
  have rk := saplingPoint_eq l.rk r.rk
  cases a; cases b; congr

private theorem saplingV4Output_eq {g s a b}
    (l : SaplingV4.OutputSource g s a) (r : SaplingV4.OutputSource g s b) : a = b := by
  have cv := saplingPoint_eq l.cv r.cv
  have cmu := Option.some.inj (l.cmu.symm.trans r.cmu)
  have ep := saplingPoint_eq l.ephemeral r.ephemeral
  cases a; cases b; congr

private theorem saplingSpend_eq {g anchor s a b}
    (l : SaplingAuthorization.SpendSource g anchor s a) (r : SaplingAuthorization.SpendSource g anchor s b) : a = b := by
  have anchor := Option.some.inj (l.shared.symm.trans r.shared)
  have cv := saplingPoint_eq l.cv r.cv
  have nf := l.nullifier.trans r.nullifier.symm
  have rk := saplingPoint_eq l.rk r.rk
  cases a; cases b; congr

private theorem saplingOutput_eq {g s a b}
    (l : SaplingAuthorization.OutputSource g s a) (r : SaplingAuthorization.OutputSource g s b) : a = b := by
  have cv := saplingPoint_eq l.cv r.cv
  have cmu := Option.some.inj (l.cmu.symm.trans r.cmu)
  have ep := saplingPoint_eq l.ephemeral r.ephemeral
  cases a; cases b; congr

private theorem message_eq {hash tx previous a b}
    (left : ActionAuthorization.TxView.CommonMessage hash tx previous a)
    (right : ActionAuthorization.TxView.CommonMessage hash tx previous b) : a = b := by
  cases tx with
  | v5 v =>
    change Zcash.Transaction.SignatureDigest.V5.DigestSpec hash v _ ⟨a⟩ at left
    have read := Zcash.Transaction.SignatureDigest.V5.digest_independent_iff hash
      (V5SignatureDigest.shieldedContext previous) left.1
    exact congrArg Zcash.Transaction.SignatureDigest.V5.Signature.raw
      (Except.ok.inj ((read _ |>.mpr left).symm.trans (read _ |>.mpr right)))
  | v6 v =>
    change Zcash.Transaction.SignatureDigest.V6.DigestSpec hash v _ ⟨a⟩ at left
    have read := Zcash.Transaction.SignatureDigest.V6.digest_independent_iff hash
      (V6SignatureDigest.shieldedContext previous) left.1
    exact congrArg Zcash.Transaction.SignatureDigest.V6.Signature.raw
      (Except.ok.inj ((read _ |>.mpr left).symm.trans (read _ |>.mpr right)))

private theorem message_domain {hash tx previous m}
    (digest : ActionAuthorization.TxView.CommonMessage hash tx previous m) : tx.DigestDomain previous := by
  cases tx <;> exact digest.2.1

private theorem saplingPlan_eq {site : SaplingAuthorization.Occurrence} {a b}
    (left : SaplingAuthorization.SourcePlan RedJubjub.group Blake2b256.hash site a)
    (right : SaplingAuthorization.SourcePlan RedJubjub.group Blake2b256.hash site b) : a = b := by
  have spends := rows_unique left.spends right.spends (fun x y => saplingSpend_eq x y)
  have outputs := rows_unique left.outputs right.outputs (fun x y => saplingOutput_eq x y)
  have binding := left.binding.trans (by rw [spends, outputs, ← right.binding])
  have message := message_eq left.message right.message
  cases a with | mk a m =>
    cases b with | mk b n =>
      cases a; cases b
      congr

private theorem saplingV4Plan_eq {scope : MixedBlockValidation.Prepared} {raw site a b}
    (original : site.Original scope.prepared scope.commitments.projection raw)
    (left : SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site a)
    (right : SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site b) : a = b := by
  have spends := rows_unique left.spends right.spends (fun x y => saplingV4Spend_eq x y)
  have outputs := rows_unique left.outputs right.outputs (fun x y => saplingV4Output_eq x y)
  have binding := left.binding.trans (by rw [spends, outputs, ← right.binding])
  have read (m : Blake2b256.Digest) :=
    SaplingV4.message_iff (hash := Blake2b256.hash) (digest := m) original.wire
  have message := Except.ok.inj (((read _).mpr left.message).symm.trans ((read _).mpr right.message))
  cases a with | mk a m =>
    cases b with | mk b n =>
      cases a; cases b
      congr

private theorem v4_valid {keys raw site} {scope : MixedBlockValidation.Prepared}
    (original : SaplingV4.Occurrence.Original scope.prepared scope.commitments.projection raw site)
    (checked : SaplingGroth16.V4Inventory keys site) : LocalOriginalGates.SaplingV4Valid keys site := by
  have selected := checked.sourcePlan original.wire
  refine ⟨⟨rows_exists selected.spends, rows_exists selected.outputs⟩, ?_⟩
  intro plan normalized
  cases saplingV4Plan_eq original selected normalized
  exact saplingEquations (.v4 site checked)

private theorem modern_valid {keys raw site} {scope : MixedBlockValidation.Prepared}
    (original : SaplingAuthorization.Occurrence.Original site scope.prepared scope.commitments.projection raw)
    (checked : SaplingGroth16.Computed keys site) : LocalOriginalGates.SaplingModernValid keys site := by
  have selected : SaplingAuthorization.SourcePlan RedJubjub.group Blake2b256.hash site checked.signatures.plan :=
    ⟨checked.signatures.fields, (SaplingGroth16.LocalSite.modern site checked).originalMessage original⟩
  refine ⟨⟨rows_exists selected.spends, rows_exists selected.outputs, message_domain selected.message⟩, ?_⟩
  intro plan normalized
  cases saplingPlan_eq selected normalized
  exact saplingEquations (.modern site checked)

private theorem v4_present {sha blake cursor projection site raw prepared tx}
    (projected : MixedBlockProjection.Source sha blake cursor projection)
    (original : SaplingV4.Occurrence.Original prepared projection raw site)
    (atTx : projection.block.transactions[site.job.txIndex]? = some tx) :
    semanticHasSaplingBundle tx = true := by
  obtain ⟨spends, outputs⟩ := Zcash.Chain.Historical.SaplingHistory.transactionReadback projected atTx original.indexed
  have nonempty := original.nonempty
  cases hs : site.transaction.spends <;> cases ho : site.transaction.saplingOutputs <;>
    simp_all [semanticHasSaplingBundle, Zcash.Chain.Historical.SaplingHistory.sourceSpends,
      Zcash.Chain.Historical.SaplingHistory.sourceCommitments, SaplingTreeOccurrences.outputs]

private theorem saplingV4_original {sdk keys edge}
    (seen : AuthorizationObserved sdk keys edge) (parent : StateInvariant edge.before)
    (site : SaplingV4.Occurrence) (raw : ByteArray)
    (original : site.Original edge.result.prepared edge.result.commitments.projection raw) :
    LocalOriginalGates.SaplingV4Valid keys site := by
  obtain ⟨out, same, done⟩ := seen.localProofs
  obtain ⟨inventory, _, _⟩ := done.source.sapling
  have prep := done.source.preparation
  have source : site.Original out.result.prepared out.result.commitments.projection raw := by
    simpa only [same] using original
  obtain ⟨_, tx, _, atTx, _⟩ := prep.commitments.projection.transaction_at_role source.indexed
  have present := v4_present prep.commitments.projection source atTx
  obtain ⟨previous, context⟩ := SaplingAuthorization.contextAt (done.source.fold parent) atTx
  have atPrepared : out.result.prepared.block.transactions[site.job.txIndex]? = some tx :=
    prep.binding.2.1.symm ▸ atTx
  obtain ⟨version, _, _⟩ := UtxoProvenance.v4Fields prep.commitments.projection atTx source.indexed
  have nonmodern : ¬ SourceModernAuthorization tx := by
    simp [SourceModernAuthorization, version, source.format.2.1]
  have member : site.job ∈ out.result.prepared.jobs := by
    rw [source.job, ← SaplingAuthorization.verifyJob]
    simpa only [MixedBlockValidation.Accepted.prepared, ite_eq_right nonmodern] using
      SaplingAuthorization.saplingJob_member prep.binding.2.2.2 atPrepared context present
  have kind : site.job.kind = .sapling := by rw [source.job]; rfl
  obtain ⟨_, actual, _, selected⟩ := inventory.atJob member kind
  cases actual with
  | v4 found checked =>
    have eq := Option.some.inj (selected.symm.trans source.toSelected.selected)
    subst found
    exact v4_valid (scope := out.result.checked.scope) source checked
  | modern found _ =>
    change SaplingAuthorization.select out.result.commitments.projection site.job = some found at selected
    simp [SaplingAuthorization.select, SaplingAuthorization.modern, kind, source.indexed, bind, Option.bind] at selected

private theorem modern_relabel {keys} {site : SaplingAuthorization.Occurrence} {job : Job}
    (previous : job.previousOutputs = site.job.previousOutputs)
    (checked : LocalOriginalGates.SaplingModernValid keys {site with job := job}) :
    LocalOriginalGates.SaplingModernValid keys site := by
  refine ⟨⟨checked.represented.spends, checked.represented.outputs, ?_⟩, ?_⟩
  · have domain : site.transaction.DigestDomain job.previousOutputs := checked.represented.digest
    rwa [previous] at domain
  · intro plan source
    apply checked.equations plan
    refine ⟨⟨source.spends, source.outputs, source.binding⟩, ?_⟩
    change site.transaction.CommonMessage Blake2b256.hash job.previousOutputs plan.message
    rw [previous]
    exact source.message

private theorem saplingModern_original {sdk keys edge}
    (seen : AuthorizationObserved sdk keys edge) (parent : StateInvariant edge.before)
    (site : SaplingAuthorization.Occurrence) (raw : ByteArray)
    (original : site.Original edge.result.prepared edge.result.commitments.projection raw) :
    LocalOriginalGates.SaplingModernValid keys site := by
  obtain ⟨out, same, done⟩ := seen.localProofs
  obtain ⟨inventory, _, _⟩ := done.source.sapling
  have source : site.Original out.result.prepared out.result.commitments.projection raw := by
    simpa only [same] using original
  obtain ⟨tx, atPrepared, _, present, _, _⟩ := source.projected
  have atTx : out.result.commitments.projection.block.transactions[site.job.txIndex]? = some tx :=
    source.block.symm ▸ atPrepared
  let accepted : SaplingGroth16.LocalAccepted keys := ⟨out.result, inventory⟩
  obtain ⟨found, checked, transaction, selected⟩ := SaplingGroth16.AcceptedSite.modern_of_preparation
    (accepted := accepted) done.source.preparation done.source.prepareBlock parent atTx source.original present
  have origin : found.Original out.result.prepared out.result.commitments.projection edge.source.raw := selected.original
  have previous := Option.some.inj ((selected.owner ▸ origin.context).symm.trans source.context)
  have balance := Option.some.inj ((congrArg (fun t => (SaplingAuthorization.componentOf t).balance) transaction ▸
    origin.balance).symm.trans source.balance)
  have signature := Option.some.inj ((congrArg (fun t => (SaplingAuthorization.componentOf t).bindingSig) transaction ▸
    origin.signature).symm.trans source.signature)
  have siteEq : found = {site with job := found.job} := by
    cases found
    cases site
    cases balance
    congr
  have valid := modern_valid (scope := out.result.checked.scope) origin checked
  exact modern_relabel previous (siteEq ▸ valid)

theorem AuthorizationObserved.sapling {sdk keys edge} (seen : AuthorizationObserved sdk keys edge)
    (parent : StateInvariant edge.before) (key : SaplingGroth16.Keys) :
    LocalOriginalGates.SaplingSource key edge.result.checked.scope := by
  cases saplingKeys_eq keys key
  exact ⟨fun site raw original => saplingV4_original seen parent site raw original,
    fun site raw original => saplingModern_original seen parent site raw original⟩

open ActionAuthorization
open Zcash.Pools.Orchard.Statement (decodeBase_eq_some_iff)
open Zcash.Snark
open Zcash.Arithmetic (Fp)

/-- A successful Action byte read yields nonzero encoded points and the
expected optional permutation evaluations. This property concerns only the
proof reader, not its transcript, verifier equation or circuit. -/
def ActionReaderSound : Prop :=
  ∀ (shape : Shape) (bytes tail : List UInt8) (proof : ProofString shape Fp VestaG),
    (readProof? shape).run bytes = some (proof, tail) → LocalOriginalGates.RepresentedProof proof

theorem actionEquation_of_checked {b : Zcash.Primitives.Ironwood.Input} (codec : ActionReaderSound)
    (checked : Ironwood.LocalDecision.check b = .accepted) : LocalOriginalGates.ProofEquation b := by
  obtain ⟨supported, verdict⟩ := Ironwood.LocalDecision.check_iff.mp checked
  obtain ⟨valid, builds, describes, nonzero, proof, rest, decoded, allowed, equation⟩ :=
    (Zcash.Primitives.Ironwood.Selected.sdk_accepts_iff supported.domain).mpr verdict
  have columns : valid.columns = Zcash.Primitives.Ironwood.Selected.sdkColumns b := by
    unfold validateInstances? at builds
    split_ifs at builds
    exact congrArg ValidatedInstances.columns (Option.some.inj builds).symm
  have commits : valid.commitments (Zcash.Primitives.Ironwood.Selected.parameters b.revision).commit =
      fun p c => (Zcash.Primitives.Ironwood.Selected.parameters b.revision).commit
        ((Zcash.Primitives.Ironwood.Selected.sdkColumns b p).getD c []) := by
    funext p c
    unfold ValidatedInstances.commitments
    rw [columns]
  rw [commits] at nonzero equation
  exact ⟨describes, nonzero, proof, rest, codec _ _ _ _ decoded, readProof?_eq_some_serialize decoded, allowed, equation⟩

private theorem actionUse_eq {anchor flags restriction action sig l r}
    (left : SourceAction anchor flags restriction action sig l)
    (right : SourceAction anchor flags restriction action sig r) : l = r := by
  have point {raw p q} (hp : Zcash.Pools.Orchard.Statement.Point.Decodes raw p)
      (hq : Zcash.Pools.Orchard.Statement.Point.Decodes raw q) : p = q :=
    Option.some.inj (((Zcash.Primitives.Pallas.decode_iff _ _).mpr hp).symm.trans
      ((Zcash.Primitives.Pallas.decode_iff _ _).mpr hq))
  have a := left.actionAt.trans right.actionAt.symm
  have sigEq := left.signatureAt.trans right.signatureAt.symm
  have ep := point left.ephemeral right.ephemeral
  have inputs : l.inputs = r.inputs := by
    have eq : l.inputs.anchor = r.inputs.anchor := left.anchor.trans right.anchor.symm
    have cv := point left.cv right.cv
    have nf := Option.some.inj (left.nullifier.symm.trans right.nullifier)
    have rk := point left.rk right.rk
    have cmx := Option.some.inj (left.cmx.symm.trans right.cmx)
    have s := left.spend.trans right.spend.symm
    have o := left.output.trans right.output.symm
    have c := left.crossAddress.trans right.crossAddress.symm
    cases h : l.inputs
    cases j : r.inputs
    rw [h, j] at eq cv nf rk cmx s o c
    congr
  cases l
  cases r
  congr

private theorem actionRows_eq {anchor flags restriction actions signatures l r}
    (left : SourceRows anchor flags restriction actions signatures l)
    (right : SourceRows anchor flags restriction actions signatures r) : l = r := by
  induction actions generalizing signatures l r with
  | nil => cases signatures <;> cases l <;> cases r <;> simp_all [SourceRows]
  | cons a rest ih =>
    cases signatures with
    | nil => cases l <;> cases left
    | cons s sigs =>
      cases l with
      | nil => cases left
      | cons x xs =>
        cases r with
        | nil => cases right
        | cons y ys =>
          exact congrArg₂ List.cons (actionUse_eq left.1 right.1) (ih left.2 right.2)

private theorem actionPlan_eq {site : Occurrence} {a b : Plan}
    (left : SourcePlan Zcash.Primitives.Pallas.group Blake2b256.hash site a)
    (right : SourcePlan Zcash.Primitives.Pallas.group Blake2b256.hash site b) : a = b := by
  have anchor := Option.some.inj (left.anchor.symm.trans right.anchor)
  have acts := actionRows_eq left.rows (anchor.symm ▸ right.rows)
  have binding := left.bindingKey.trans (by rw [Plan.commitments, acts, ← Plan.commitments, ← right.bindingKey])
  have msg := message_eq left.message right.message
  cases a
  cases b
  congr

private theorem actionRows_domain {anchor flags restriction actions signatures uses}
    (rows : SourceRows anchor flags restriction actions signatures uses) :
    ∀ a ∈ actions, ActionDomain a := by
  induction actions generalizing signatures uses with
  | nil => simp
  | cons a rest ih =>
    cases signatures with
    | nil => cases uses <;> cases rows
    | cons sig sigs =>
      cases uses with
      | nil => cases rows
      | cons use tail =>
        intro selected member
        rcases List.mem_cons.mp member with rfl | later
        · have h : SourceAction anchor flags restriction selected sig use := rows.1
          exact ⟨(decodeBase_eq_some_iff _ _).mp h.nullifier ▸ use.inputs.nullifier.isLt,
            (decodeBase_eq_some_iff _ _).mp h.cmx ▸ use.inputs.cmx.isLt,
            ⟨_, h.cv⟩, ⟨_, h.rk, h.rkNonidentity⟩, ⟨_, h.ephemeral, h.ephemeralNonidentity⟩⟩
        · exact ih rows.2 _ later

private theorem action_valid {scope} (codec : ActionReaderSound)
    (site : Ironwood.LocalAuthorization.Site Ironwood.LocalDecision.check scope)
    (source : SourcePlan Zcash.Primitives.Pallas.group Blake2b256.hash site.source site.plan)
    (full : site.Full) : LocalOriginalGates.ActionValid site.source := by
  refine ⟨(decodeBase_eq_some_iff _ _).mp source.anchor ▸ site.plan.anchor.isLt,
    actionRows_domain source.rows, message_domain source.message, ?_⟩
  intro plan normalized
  cases actionPlan_eq source normalized
  have signatures := site.localSignatures full
  exact ⟨actionEquation_of_checked codec site.ran, signatures.spends, signatures.binding⟩

private theorem action_relabel {site : Occurrence} {job : Job}
    (previous : job.previousOutputs = site.job.previousOutputs)
    (checked : LocalOriginalGates.ActionValid {site with job := job}) :
    LocalOriginalGates.ActionValid site := by
  refine ⟨checked.anchor, checked.actions, ?_, ?_⟩
  · have domain : site.transaction.DigestDomain job.previousOutputs := checked.digest
    rwa [previous] at domain
  · intro plan source
    apply checked.equations plan
    refine ⟨⟨source.anchor, source.rows, source.bindingKey⟩, ?_⟩
    change site.transaction.CommonMessage Blake2b256.hash job.previousOutputs plan.message
    rw [previous]
    exact source.message

private theorem actionView_eq {a b : TxView} (same : a.supported = b.supported) : a = b := by
  cases a <;> cases b <;> cases same <;> rfl

private theorem actionSite_eq {a b : Occurrence}
    (pool : a.pool = b.pool) (revision : a.revision = b.revision) (tx : a.transaction = b.transaction)
    (component : a.component = b.component) (tail : a.tail = b.tail) : a = {b with job := a.job} := by
  cases a; cases b; congr

theorem AuthorizationObserved.action {sdk keys edge} (seen : AuthorizationObserved sdk keys edge)
    (codec : ActionReaderSound) : LocalOriginalGates.ActionSource edge.result.checked.scope := by
  intro site raw original
  obtain ⟨out, same, done⟩ := seen.localProofs
  have source : site.Original out.result.prepared out.result.commitments.projection raw := by
    simpa only [same, MixedBlockValidation.Accepted.prepared, MixedBlockValidation.Accepted.commitments] using original
  have prep := done.source.preparation
  obtain ⟨inventory, _, ran⟩ := done.source.action
  obtain ⟨coverage, full⟩ := Ironwood.LocalAuthorization.runFor_policy (full := true) ran
  obtain ⟨tx, bundle, atPrepared, present, _, _, _⟩ := source.projected
  have atTx : out.result.commitments.projection.block.transactions[site.job.txIndex]? = some tx :=
    source.block.symm ▸ atPrepared
  obtain ⟨selected, member, pool, ordinal, previous, revision⟩ :=
    inventory.atBundle prep.binding atTx present source.selected.revision (.inl coverage) source.selected.context
  have tx : selected.source.transaction = site.transaction := by
    have left := selected.atTx
    rw [ordinal] at left
    exact actionView_eq (Option.some.inj (left.symm.trans source.original))
  have component : selected.source.component = site.component :=
    Option.some.inj ((pool ▸ tx ▸ selected.region).symm.trans source.selected.region)
  have tail : selected.source.tail = site.tail :=
    Option.some.inj ((component ▸ selected.tail).symm.trans source.selected.tail)
  have eq := actionSite_eq pool revision tx component tail
  have signed := action_valid codec selected (selected.inputs prep) (full rfl _ member)
  exact action_relabel previous (eq ▸ signed)

/-- Actual successful readback, retaining only the parent cache/history
interpretations, the parent invariant, and the Action byte-reader contract. -/
theorem allowed_of_checked_authorized {sdk providers equihash replay limit controller input}
    {ok : Checked controller (candidate input)} (selection : StartupSelection sdk providers)
    (ran : Returned (attemptWith providers limit (configured providers equihash replay) controller (candidate input)) (.ok ok))
    (sprout : SproutConstruction.ParentFrontiers controller.active.state.sprout)
    (note : NoteParent controller.active.state) (history : HistoryReadDomain controller.active.state input)
    (parent : StateInvariant controller.active.state) (codec : ActionReaderSound) :
    Allowed sdk controller.active.state input (recorded ok).after := by
  have seen := authorization_of_checked selection ran
  apply allowed_of_checked_at selection ran sprout note history parent
  intro prepared
  have transactions : LocalOriginalGates.TransactionAdmission (recorded ok).result.prepared.before
      (recorded ok).result.checked.scope := by
    rw [MixedBlockValidation.Accepted.prepared, prepared.original.binding.1]
    exact prepared.transactions
  exact ⟨seen.joinSplit transactions, fun keys => ⟨seen.sapling parent keys, seen.action codec⟩⟩

end Zcash.Runtime.Historical.BranchProbe.LocalSource
