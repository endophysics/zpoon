module

public import Zcash.Validator.NU8Core
import all Zcash.Validator.NU8Core
import Zcash.Runtime.NU8Acceptance
import Zcash.Runtime.NU8BatchOwner
import Zcash.Validation.Historical.SaplingGroth16.LocalV4
import Zcash.Primitives.Sha256.Exec

namespace Tests.NU8ValidatorOutcomes

open Zcash.Validator.NU8Core Zcash.Runtime
open Zcash.Validator Zcash.Experimental.NU8
open Zcash.Chain.Historical Zcash.Validation.Historical Zcash.Primitives Zcash.Upgrades.Historical

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def inLive (h : Handle check) (run : Live → IO α) : IO α := do
  let .ok result ← Zcash.Validator.NU8Core.readLive h fun live => return .ok (← run live)
    | throw (IO.userError "outcome control requires an open handle")
  return result

private def isRejected (error : Error) : Bool := decide (error.category = .rejected)

private def strictQuotaError : Error → Bool
  | .quota cause => cause.resource == .spendAuthStrictAudit
  | _ => false

/-- The locally emitted payload crosses the API unchanged, including actual
available/required dimensions. The old diagnostic cannot pick a category. -/
example : (match modernError (NU8BatchOwner.strictAuditQuota 3 2) with
    | .quota cause => cause.requested == some 3 && cause.available == some 2 && cause.reached.isNone
    | _ => false) = true := by decide
example : (modernError (.operational "SpendAuth strict audit quota")).category = .operational ∧
    (modernError (.provider "SpendAuth strict audit quota")).category = .operational ∧
    (modernError (.operation .spool "wire")).code = Outcome.Operational.spool.code := by decide
example : (modernError (.provider "local-action-proof")).code =
    (modernError (.provider "no local checker")).code := by decide

private def modernCategories : List (Acceptance.Failure × Outcome.Category) :=
  [(.timeDeferred, .deferred), (.malformed (.block (.malformed .outOfRange)), .malformed),
    (.rejected (.actionProof 3 .ironwood), .rejected), (.unsupported "opaque detail", .unsupported),
    (.deployment .successor, .unsupported), (.unsupportedCause .mode "opaque detail", .unsupported),
    (.context .unknownParent, .context), (Acceptance.attemptQuota 12 12, .quota),
    (.provider "opaque detail", .operational), (.operational "opaque detail", .operational),
    (.operation .cancelled "opaque detail", .operational), (.stale "opaque detail", .ownership)]

example : modernCategories.all (fun (cause, expected) => decide ((modernError cause).category = expected)) :=
  by decide

private def statusCategories : List (Zcash.Chain.Historical.Selection.Status × Outcome.Category) :=
  [(.announced, .context), (.pending, .context), (.checked, .operational),
    (.rejected, .operational), (.timeDeferred, .deferred), (.blocked, .operational),
    (.unsupported, .unsupported), (.unknownParent, .context), (.wrongContext, .context),
    (.stale, .ownership), (.duplicate, .context), (.missingAnchor, .context),
    (.outsideAnchor, .context), (.pruned, .context), (.horizon, .context),
    (.empty, .context), (.activeExcluded, .context), (.mismatch, .context), (.published, .operational)]

example : statusCategories.all (fun (status, expected) => decide ((statusError status).category = expected)) :=
  by decide

example : ([.provider, .io, .storage, .cancelled, .incomplete, .association, .spool] :
    List Outcome.Operational).map (fun kind => (modernError (.operation kind "untrusted diagnostic")).code) =
      ["provider", "io", "storage", "cancelled", "incomplete", "association", "spool"] := by decide

example : (statusError .unknownParent).category = .context ∧
    (statusError .rejected).category = .operational ∧ (statusError .timeDeferred).category = .deferred ∧
    Error.stale.category = .ownership ∧ Error.closed.category = .ownership ∧
    (Error.malformed .transport "truncated frame").code = Outcome.Representation.transport.code :=
  by decide

example : (match modernError (.rejected (.actionSpend 8 .ironwood 4)) with
    | .rejected (.modern rule) =>
      decide (rule.occurrence = some 8 ∧ rule.site = some 4 ∧
        rule.actionPool = some .ironwood ∧ rule.actionRevision = some .postNu63)
    | _ => false) = true := by decide

example : (match modernError (.rejected (.saplingProof 3 true 1 .equation)) with
    | .rejected (.modern (.saplingProof 3 true 1 .equation)) => true
    | _ => false) = true := by decide

private def v7Wire (cause : Zcash.Transaction.V7.Envelope.Cause) : Error :=
  modernError (Economics.classify (.wire (.transaction 3 (.v7 ⟨cause, 25⟩))))

example : (v7Wire (.field .resourceRefused)).category = .quota ∧
    (v7Wire .unsupported).category = .unsupported ∧
    (match v7Wire (.field .nonCanonical) with
      | .wire (.modern (.block (.transaction 3 (.v7 ⟨.field .nonCanonical, 25⟩)))) => true
      | _ => false) = true := by decide

example : (match modernError (NU8BatchOwner.lifetimeQuota 2 1 4),
    modernError (NU8BatchOwner.fallbackQuota 4 2) with
    | .quota a, .quota b =>
      decide (a.resource = .spendAuthLifetime ∧ a.reached = some 4 ∧
        b.resource = .spendAuthFallback ∧ b.requested = some 4 ∧ b.available = some 2)
    | _, _ => false) = true := by decide

example : [Delivery.notRequested, .complete, .incomplete (IO.userError "sink closed")].map
    Delivery.status = [Outcome.Delivery.notRequested, .complete, .incomplete] := by decide

example (p : Publication) (committed : p.committed = true) :
    let delivered := p.withDelivery (.error (IO.userError "sink closed"))
    delivered.committed = true ∧ delivered.installed = p.installed ∧
      delivered.delivery.status = .incomplete :=
  ⟨committed, rfl, rfl⟩

private def recordedHistoricalRefusal (attempt : Except Branch.Failure α) : IO (Branch.Failure × Error) := do
  let reason ← IO.mkRef none
  let .error failure ← noteFailure reason historicalError (pure attempt)
    | throw (IO.userError "expected the historical checker to refuse")
  let some error ← recordedError reason (Zcash.Chain.Historical.Selection.classify failure)
    | throw (IO.userError "missing typed historical refusal")
  return (failure, error)

/-- Reach the real historical Binding decision without replaying H1–H106
or mining a new header for the one-byte signature control. -/
public def historical (h : Handle check) (genesis : Retained) (original : ByteArray) : IO Unit := do
  let .historical initial := genesis.state | throw (IO.userError "expected historical genesis")
  let some keys ← inLive h (fun live => pure live.modern.localSapling)
    | throw (IO.userError "missing selected Sapling keys")
  let parsed : Zcash.Block.Supported.View ← IO.ofExcept <|
    (Zcash.Block.Supported.decodeExact ⟨original, 0, original.size⟩).mapError fun _ => "decode original H107"
  let some (.v4 originalTx : Zcash.Transaction.Supported.View) := parsed.transactions[0]?
    | throw (IO.userError "expected H107 V4 coinbase")
  let some originalSig := originalTx.bindingSig | throw (IO.userError "missing H107 Binding")
  -- Change only the upper scalar byte: the new scalar is unconditionally out of range.
  let raw := original.set! (originalSig.stop - 1) 255
  let projection ← IO.ofExcept <| (MixedBlockProjection.decodeExact Sha256.hash Blake2b256.hash ⟨raw, 0, raw.size⟩)
    |>.mapError fun _ => "project H107 signature control"
  let some (.v4 tx : Zcash.Transaction.Supported.View) := projection.view.transactions[0]?
    | throw (IO.userError "lost H107 V4 coinbase")
  let some sig := tx.bindingSig | throw (IO.userError "lost H107 Binding interval")
  let before := {initial with height := 106, tip := projection.block.parentHash}
  let some era := eraAt before.profile.consensus 107 | throw (IO.userError "missing H107 deployment")
  let policy : SaplingV4.SignaturePolicy :=
    if Zcash.Network.Historical.activeAt before.profile.consensus.activations.nu5 107 then .canonical else .legacy
  let job := semanticBaseJob before projection.block .sapling 0 0 [] ByteArray.empty ByteArray.empty [] none
  let source : SaplingV4.Occurrence := ⟨job, tx, era, policy, sig⟩
  let (invalid, rejected) ← recordedHistoricalRefusal <|
    (SaplingGroth16.checkOriginalV4 keys source).mapError fun e =>
      Branch.localSaplingFailure (.authorization (.authorization job e))
  require (decide (invalid = .localSapling job (.signature none))) "did not reach the definite H107 Binding refusal"
  require (isRejected rejected) "invalid historical Binding is not a typed consensus rejection"
  let (_, unavailable) ← recordedHistoricalRefusal (.error .provider : Except Branch.Failure Unit)
  match unavailable with
  | .operational .provider _ => pure ()
  | _ => throw (IO.userError "historical provider refusal was not operational")
  require (isRejected (historicalError (.localSapling job (.signature (some 0)))) &&
    isRejected (historicalError (.localSapling job (.proof .output 0 .equation))))
    "historical SpendAuth or proof invalidity was not a typed consensus rejection"

/-- Use the already checked H600 and exact H601 submission. Isolate the
underfunded owner for this turn; do not replay activation or mutate the
charged control's configured lifetime quota. -/
public def strictQuota (h : Handle check) (input : Submission) : IO Unit :=
  inLive h fun live => do
    let session := live.session.book.current.session
    let owner ← NU8BatchOwner.createForTest session ⟨2, ⟨1, by decide⟩, ⟨1, by decide⟩, .strict⟩
      (fun _ => throw (IO.userError "underfunded strict audit requested entropy"))
    let controlled := {live with modern.batch := some owner, session.batch := some owner}
    let before ← snapshot controlled.session
    let (after, verdict) ← validateTurn check h.key input 1 [] controlled
    let .error refusal := verdict | throw (IO.userError "underfunded H601 strict audit succeeded")
    require (strictQuotaError refusal) "underfunded H601 strict audit did not return its typed quota refusal"
    let observed ← snapshot after.session
    require (decide (observed.rank = before.rank ∧ observed.state.ConsensusEq before.state))
      "strict quota refusal changed the published occurrence"
    require (decide (before.generation < observed.generation ∧ observed.accounting.authorization = .strictAudit ∧
      observed.accounting.cap = 2 ∧ observed.accounting.issued = 0 ∧ observed.accounting.pending = 0) &&
      (← NU8BatchOwner.sessionRows owner).isEmpty)
      "strict quota refusal did not retire the turn or spent unauthorized owner credit"

/-- Check the exact reached negative rows on the attached owner. The same
expectation after a stale retry verifies it added no reservations. -/
public def fallbackRows (h : Handle check) (start : Nat) (expected : List (List Nat × List Bool)) : IO Unit :=
  inLive h fun live => do
    let some owner := live.session.batch | throw (IO.userError "missing selected batch owner")
    let state ← snapshot live.session
    let rows := (← NU8BatchOwner.sessionTrace owner).drop start
    require (decide (state.accounting.issued = start + expected.length ∧ state.accounting.pending = 0) &&
      rows.length == expected.length) "funded fallback did not settle exactly its reached reservations"
    for (((request, row), (members, decisions)), offset) in (rows.zip expected).zipIdx do
      let .reply reply := row.aggregate | throw (IO.userError "funded fallback did not complete its aggregate")
      let .bytes _ := row.allocation | throw (IO.userError "funded fallback lost its coefficient allocation")
      require (decide (request.mode = .conditional ∧ row.gate.Allows owner.session request ∧
        row.sequence = start + offset ∧ row.members = request.opportunity.members ∧
        reply.verdict = .ok false ∧ row.individual = .reply decisions) &&
        row.members.map Zcash.Experimental.NU8.Parallel.SpendBatch.Member.index == members)
        "funded fallback lost its ordered original individual decisions"

end Tests.NU8ValidatorOutcomes
