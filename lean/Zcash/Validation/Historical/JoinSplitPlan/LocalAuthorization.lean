module

public import Zcash.Validation.Historical.JoinSplitMeaning
public import Zcash.Primitives.Blake2b256.Exec
public import Zcash.Primitives.Sha256.Exec
public import Zcash.Validation.Historical.JoinSplitPlan.SourceProofs
public import Zcash.Validation.Historical.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Primitives.Historical (Job JobKind Receipt)
open Zcash.Upgrades.Historical (Era)

/-- The SDK authority of a session, not a transaction-field or version test. -/
inductive Ed25519Deployment where
  | legacy
  | modern
  deriving DecidableEq

def Ed25519Deployment.adapter (deployment : Ed25519Deployment) (era : Era) : Ed25519Adapter :=
  match signatureRevision era, deployment with
  | .canopy, _ => .zip215
  | .preCanopy, .legacy => .sodium1015
  | .preCanopy, .modern => .sodium1018ZcashPatches

def Ed25519Deployment.supports (deployment : Ed25519Deployment) (era : Era) : Bool :=
  match deployment with
  | .legacy => signatureRevision era == .preCanopy
  | .modern => true

def Ed25519Adapter.label : Ed25519Adapter → String
  | .sodium1015 => "sodium1015"
  | .sodium1018ZcashPatches => "sodium1018-zcash-patches"
  | .zip215 => "zip215"

inductive LocalSignatureMode where
  | standalone (deployment : Ed25519Deployment)
  | compare (deployment : Ed25519Deployment)

def LocalSignatureMode.deployment : LocalSignatureMode → Ed25519Deployment
  | .standalone d | .compare d => d

/-- Standalone signatures are internal slots; compare retains its original
native positive as an input to the local check. -/
def LocalSignatureMode.wireReceipts (mode : LocalSignatureMode) (rows : List Receipt) : List Receipt :=
  match mode with
  | .standalone _ => rows.filter (fun row => row.job.kind != .joinSplitSignature)
  | .compare _ => rows

/-- Reuse the signing digest and original transaction tail without scheduling
proof inputs solely to prepare the signature operation. -/
def authorizations (prepared : Prepared) (projection : MixedBlockProjection.Projection) :
    Except Error (List AuthorizationCall) := do
  let txs ← targets projection
  txs.mapM fun tx => do
    let message ← signingMessage Zcash.Primitives.Sha256.hash Zcash.Primitives.Blake2b256.hash prepared.era tx
    pure (makeAuthorization prepared tx (tx.authorization.materialize tx.view.bytes) message)

def AuthorizationCall.receipt (call : AuthorizationCall) (ok : Bool) : Receipt :=
  { job := call.job, ok, code := if ok then .ok else .joinSplitSignature,
    sigops := 0, merkleRoot := none, mutated := false, sproutRoot := none, sproutFrontier := none,
    saplingRoot := none, saplingFrontier := none, anchorTrace := [], history := none, recoveredOutputs := [],
    proofs := 0, spendSignatures := 0, bindingSignatures := 0, sproutSignature := some call.observation }

inductive BoundReceipt (era : Era) where
  | other (receipt : Receipt) : receipt.sproutSignature = none → BoundReceipt era
  | signature (call : AuthorizationCall) (native : Option Bool) :
      call.input.revision = signatureRevision era → BoundReceipt era

def BoundReceipt.receipt : BoundReceipt era → Receipt
  | .other receipt _ => receipt
  | .signature call _ _ => call.receipt true

/-- Align the full schedule (or an exact terminal refusal) before evaluating
any local verdict. In local mode the caller omits signature receipt rows;
in comparison mode it supplies the exact typed observation and verdict. -/
def bindReceipts (prepared : Prepared) (mode : LocalSignatureMode) :
    List Job → List AuthorizationCall → List Receipt → Except Error (List (BoundReceipt prepared.era))
  | [], [], [] => .ok []
  | [], _, _ => .error .receipt
  | job :: jobs, calls, receipts => do
    if job.kind = .joinSplitSignature then
      let call :: tail := calls | throw .receipt
      unless call.job = job do throw .receipt
      if revision : call.input.revision = signatureRevision prepared.era then
        match mode, receipts with
        | .standalone _, _ =>
          (bindReceipts prepared mode jobs tail receipts).map (.signature call none revision :: ·)
        | .compare _, receipt :: rest =>
          unless receipt = call.receipt receipt.ok do throw (.signature job.txIndex)
          if receipt.ok then
            (bindReceipts prepared mode jobs tail rest).map (.signature call (some true) revision :: ·)
          else if rest.isEmpty then pure [.signature call (some false) revision]
          else throw .receipt
        | .compare _, [] => throw .receipt
      else throw (.signature job.txIndex)
    else
      let receipt :: rest := receipts | throw .receipt
      if unsigned : receipt.sproutSignature = none then
        if successfulReceiptFor prepared job receipt then
          (bindReceipts prepared mode jobs calls rest).map (.other receipt unsigned :: ·)
        else if rest.isEmpty && failedReceiptFor job receipt then pure [.other receipt unsigned]
        else throw .receipt
      else throw .receipt

def BoundReceipt.signatureError (verify : Ed25519Adapter → SignatureInput → Bool)
    (deployment : Ed25519Deployment) (era : Era) : BoundReceipt era → Option Error
  | .other .. => none
  | .signature call native _ =>
      let adapter := deployment.adapter era
      if !deployment.supports era then some (.localSignatureUnsupported call.job.txIndex)
      else
        let ok := verify adapter call.input
        if native.any (· != ok) then some (.localSignatureDisagreement call.job.txIndex adapter.label call.input)
        else if ok then none
        else some (.localSignatureInvalid call.job.txIndex adapter.label call.input)

def normalizeSignatures (verify : Ed25519Adapter → SignatureInput → Bool)
    (mode : LocalSignatureMode) (prepared : Prepared) (projection : MixedBlockProjection.Projection)
    (receipts : List Receipt) (jobs : List Job := prepared.jobs) : Except Error (List Receipt) := do
  let calls ← authorizations prepared projection
  let bound ← bindReceipts prepared mode jobs calls receipts
  if let some error := bound.findSome? (BoundReceipt.signatureError verify mode.deployment prepared.era) then
    throw error
  pure (bound.map BoundReceipt.receipt)

theorem authorizations_of_plan {prepared projection inventory}
    (planned : plan Zcash.Primitives.Sha256.hash Zcash.Primitives.Blake2b256.hash prepared projection =
      .ok inventory) :
    authorizations prepared projection = .ok (inventory.map TransactionCalls.authorization) :=
  plan_authorizations planned

/-- Every local signature slot refers to the same ordinal, revision, original
key, signature and signing digest as the independently planned operation.
Support and verification are demanded only for those slots. -/
structure SignatureRows (verify : Ed25519Adapter → SignatureInput → Bool)
    (mode : LocalSignatureMode) (prepared : Prepared) (jobs : List Job)
    (calls : List AuthorizationCall) (rows : List Receipt) : Prop where
  shapes : ExactNativeReceiptShapes prepared jobs rows
  slots : rows.filter (fun row => row.job.kind == .joinSplitSignature) = calls.map (·.receipt true)
  unsigned : ∀ row ∈ rows, row.job.kind ≠ .joinSplitSignature → row.sproutSignature = none
  verified : ∀ call ∈ calls, call.input.revision = signatureRevision prepared.era ∧
    mode.deployment.supports prepared.era = true ∧ verify (mode.deployment.adapter prepared.era) call.input = true

private theorem signatureSlot (kind : JobKind) :
    (kind == .joinSplitSignature) = decide (kind = .joinSplitSignature) := by
  cases kind <;> rfl

private theorem SignatureRows.bind_complete {verify mode prepared jobs calls rows}
    (source : SignatureRows verify mode prepared jobs calls rows) :
    ∃ bound, bindReceipts prepared mode jobs calls (mode.wireReceipts rows) = .ok bound ∧
      bound.map BoundReceipt.receipt = rows ∧
      bound.findSome? (BoundReceipt.signatureError verify mode.deployment prepared.era) = none := by
  induction jobs generalizing calls rows with
  | nil =>
    cases rows with
    | cons => exact False.elim source.shapes
    | nil =>
      cases calls with
      | cons =>
        have slots := source.slots
        simp at slots
      | nil => cases mode <;> exact ⟨[], rfl, rfl, rfl⟩
  | cons job jobs ih =>
    cases rows with
    | nil => exact False.elim source.shapes
    | cons row rest =>
      obtain ⟨⟨shape,tailShapes⟩,slots,unsigned,verified⟩ := source
      have atJob : row.job = job := shape.1.1
      by_cases covered : job.kind = .joinSplitSignature
      · cases calls with
        | nil => simp [signatureSlot, atJob, covered] at slots
        | cons call calls =>
          have aligned :
              row :: rest.filter (fun r => r.job.kind == .joinSplitSignature) =
                call.receipt true :: calls.map (·.receipt true) := by
            simpa only [List.filter_cons, signatureSlot, atJob, covered, decide_true, ↓reduceIte,
              List.map_cons] using slots
          have selected := List.cons.inj aligned
          have localJob : call.job = job := (congrArg Receipt.job selected.1).symm.trans atJob
          obtain ⟨revision,support,good⟩ := verified call (by simp)
          obtain ⟨bound,binding,mapped,accepted⟩ := ih
            ⟨tailShapes, selected.2, fun r mem => unsigned r (List.mem_cons_of_mem _ mem),
              fun c mem => verified c (List.mem_cons_of_mem _ mem)⟩
          cases mode
          · simp only [LocalSignatureMode.wireReceipts, bne, signatureSlot] at binding
            refine ⟨.signature call none revision :: bound, ?_, ?_, ?_⟩
            · simp [bindReceipts, LocalSignatureMode.wireReceipts, bne, signatureSlot,
                atJob, covered, localJob, revision, binding, Except.map]
            · simp [BoundReceipt.receipt, mapped, selected.1]
            · simp only [LocalSignatureMode.deployment] at support good accepted ⊢
              simp [List.findSome?, BoundReceipt.signatureError, support, good, accepted]
          · simp only [LocalSignatureMode.wireReceipts] at binding
            refine ⟨.signature call (some true) revision :: bound, ?_, ?_, ?_⟩
            · have ok : (call.receipt true).ok = true := rfl
              simp [bindReceipts, LocalSignatureMode.wireReceipts, covered, localJob, revision,
                selected.1, ok, binding, Except.map]
            · simp [BoundReceipt.receipt, mapped, selected.1]
            · simp only [LocalSignatureMode.deployment] at support good accepted ⊢
              simp [List.findSome?, BoundReceipt.signatureError, support, good, accepted]
      · have tail : SignatureRows verify mode prepared jobs calls rest := by
          refine ⟨tailShapes, ?_, fun r mem => unsigned r (List.mem_cons_of_mem _ mem), verified⟩
          simpa only [List.filter_cons, signatureSlot, atJob, covered, decide_false, Bool.false_eq_true,
            ↓reduceIte] using slots
        have clean := unsigned row (by simp) (atJob ▸ covered)
        obtain ⟨bound,binding,mapped,accepted⟩ := ih tail
        refine ⟨.other row clean :: bound, ?_,
          by simp [BoundReceipt.receipt, mapped], by simp [List.findSome?, BoundReceipt.signatureError, accepted]⟩
        cases mode
        · simp only [LocalSignatureMode.wireReceipts, bne, signatureSlot] at binding
          simp [bindReceipts, LocalSignatureMode.wireReceipts, bne, signatureSlot,
            atJob, covered, clean, shape.successful, binding, Except.map]
        · simp only [LocalSignatureMode.wireReceipts] at binding
          simp [bindReceipts, LocalSignatureMode.wireReceipts, covered, clean, shape.successful,
            binding, Except.map]

theorem SignatureRows.complete {verify mode prepared projection jobs calls rows}
    (planned : authorizations prepared projection = .ok calls)
    (source : SignatureRows verify mode prepared jobs calls rows) :
    normalizeSignatures verify mode prepared projection (mode.wireReceipts rows) jobs = .ok rows := by
  obtain ⟨bound,binding,mapped,accepted⟩ := source.bind_complete
  simp [normalizeSignatures, planned, binding, mapped, accepted, bind, Except.bind, pure, Except.pure]

/-- Each observed output authorization is computed by the selected verifier,
independently of the supplied verdict (if comparison was requested). -/
theorem normalizeSignatures_verified {verify mode prepared projection supplied jobs receipts}
    (ok : normalizeSignatures verify mode prepared projection supplied jobs = .ok receipts)
    {r : Receipt} (member : r ∈ receipts) {observation}
    (observed : r.sproutSignature = some observation) :
    mode.deployment.supports prepared.era = true ∧
      verify (mode.deployment.adapter prepared.era)
        ⟨signatureRevision prepared.era, observation.publicKey, observation.signature, observation.sighash⟩ = true := by
  cases a : authorizations prepared projection with
  | error e => simp [normalizeSignatures, a, bind, Except.bind] at ok
  | ok calls =>
    cases b : bindReceipts prepared mode jobs calls supplied with
    | error e => simp [normalizeSignatures, a, b, bind, Except.bind] at ok
    | ok rows =>
      cases f : rows.findSome? (BoundReceipt.signatureError verify mode.deployment prepared.era) with
      | some e => simp [normalizeSignatures, a, b, f, bind, Except.bind] at ok
      | none =>
        have same : rows.map BoundReceipt.receipt = receipts := by
          simpa [normalizeSignatures, a, b, f, bind, Except.bind, pure, Except.pure] using ok
        rw [← same] at member
        obtain ⟨row, inRows, rfl⟩ := List.mem_map.mp member
        have gate := List.findSome?_eq_none_iff.mp f row inRows
        cases row with
        | other receipt unsigned =>
          simp [BoundReceipt.receipt, unsigned] at observed
        | signature call native revision =>
          have obs : call.observation = observation := Option.some.inj observed
          subst observation
          have support : mode.deployment.supports prepared.era = true := by
            cases h : mode.deployment.supports prepared.era <;>
              simp_all [BoundReceipt.signatureError]
          have verified : verify (mode.deployment.adapter prepared.era) call.input = true := by
            cases h : verify (mode.deployment.adapter prepared.era) call.input with
            | false => simp [BoundReceipt.signatureError, support, h] at gate; split at gate <;> cases gate
            | true => rfl
          refine ⟨support, ?_⟩
          simpa only [AuthorizationCall.observation, ← revision] using verified

end Zcash.Validation.Historical.JoinSplitPlan
