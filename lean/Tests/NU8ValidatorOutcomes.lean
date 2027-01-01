module

public import Zcash.Validator.NU8Core
import all Zcash.Validator.NU8Core
import Zcash.Runtime.NU8Acceptance
import Zcash.Runtime.NU8BatchOwner
import Zcash.Validation.Historical.SaplingGroth16.LocalV4
import Zcash.Primitives.Sha256.Exec

namespace Tests.NU8ValidatorOutcomes

open Zcash.Validator.NU8Core Zcash.Runtime
open Zcash.Chain.Historical Zcash.Validation.Historical Zcash.Primitives Zcash.Upgrades.Historical

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def inLive (h : Handle check) (run : Live → IO α) : IO α := do
  let .ok result ← Zcash.Validator.NU8Core.readLive h fun live => return .ok (← run live)
    | throw (IO.userError "outcome control requires an open handle")
  return result

private def isRejected : Error → Bool
  | .rejected .rejected => true
  | _ => false

private def strictQuotaError : Error → Bool
  | .quota "SpendAuth strict audit quota" => true
  | _ => false

-- A provider failure with the same text must not be interpreted as a quota.
example : strictQuotaError (modernError (.operational "SpendAuth strict audit quota")) = true ∧
    strictQuotaError (modernError (.provider "SpendAuth strict audit quota")) = false := by decide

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
  | .operational "attempt did not complete" => pure ()
  | _ => throw (IO.userError "historical provider refusal was not operational")
  require (isRejected (historicalError (.localSapling job (.signature (some 0)))) &&
    isRejected (historicalError (.localSapling job (.proof .output 0 "equation"))))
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

end Tests.NU8ValidatorOutcomes
