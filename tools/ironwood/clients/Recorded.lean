import Lean.Data.Json
import Zcash.Validation.Historical.Ironwood.Observed
import Zcash.Meta.IronwoodAudit

/-! Privileged witness only. The independently sealed worker replies and
retained mixed-repair result are observations, not a proof of reachability,
native truth, circuit identification, or extraction. No supplied Action list. -/
namespace Recorded

open Lean Zcash.Primitives.Ironwood Zcash.Validation.Historical.Ironwood.Replay Zcash.Validation.Historical.Ironwood
open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Chain.Historical
open Zcash.Pools.Orchard.Statement Zcash.Validation.Historical
open Zcash.Validation.Historical.ActionAuthorization Zcash.Validation.Historical.UtxoProvenance

structure Response where
  blockHash : String
  height : Nat
  outcome : String
  deriving FromJson

structure Leaf where
  raw : String
  blockHash : String
  height : Nat
  kind : Nat
  ordinal : Nat
  pool : String
  revision : String
  ok : Bool
  proofs : Nat
  spends : Nat
  bindings : Nat
  signatures : Nat
  signaturesAccepted : Bool
  deriving FromJson

deriving instance FromJson for Boundary

structure Record where
  candidate : Response
  reference : String
  original : Leaf
  boundary : Boundary
  badBinding : Leaf
  alternate : String
  proofStart : Nat
  proofStop : Nat
  deriving FromJson

private def fixture : Option Record :=
  (Json.parse (include_str "../../../lean/.lake/h424.json") >>= fromJson?).toOption

private def bytes (s : String) : Option ByteArray :=
  (Zcash.Snark.hexDecode? s).map fun bs => ⟨bs.toArray⟩

private def retained (r : Record) (leaf : Leaf) : Option Observation := do
  guard (leaf.kind == 15 && leaf.pool == "ironwood" && leaf.revision == "postNu63" && leaf.height == 424)
  let block := r.candidate
  return ⟨← bytes leaf.raw, leaf.ordinal, .ironwood, .postNu63,
    block.outcome == "accepted" && r.reference == "accepted" && block.height == leaf.height &&
      block.blockHash == leaf.blockHash,
    leaf.ok && leaf.proofs == 1 && leaf.spends == 1 && leaf.bindings == 1,
    leaf.signatures == 2 && leaf.signaturesAccepted⟩

/-- The selected result contains the actual return value of the opt-in producer. -/
structure Published where
  receipt : Observation
  tap : Boundary
  delivered : Input
  checked : publish receipt receipt.raw 1 .ironwood .postNu63 tap = some delivered

def qualify : Option Published := do
  let r ← fixture
  let receipt ← retained r r.original
  match h : publish receipt receipt.raw 1 .ironwood .postNu63 r.boundary with
  | none => none
  | some b => return ⟨receipt, r.boundary, b, h⟩

theorem executed : qualify.isSome = true := by native_decide

def selected : Published := qualify.get executed

theorem deployed : selected.receipt.owns selected.receipt.raw 1 .ironwood .postNu63 = true ∧
    inputAt selected.receipt.raw 1 .ironwood .postNu63 = some selected.delivered ∧
    Supported selected.delivered ∧ selected.tap.matchesInput selected.delivered = true ∧
    selected.tap.description = postNu63.description ∧ selected.tap.Transcript ∧
    selected.delivered.Accepted postNu63 :=
  publish_sound selected.checked

section
variable {sha hash before receivedAt result native group decoder algorithms tx bundle}
  (observed : MixedStepObservation sha hash before selected.receipt.raw receivedAt result)
  (parent : AcceptedHistory before)
  (provider : HistoricalProviderContract native selected.receipt.raw before result.commitments.projection.block
    result.prepared result.receipts)
  (adapter : AdapterMeaning group decoder hash algorithms native before selected.receipt.raw result.prepared
    result.commitments.projection)
  (atTx : result.commitments.projection.block.transactions[1]? = some tx)
  (present : Pool.ironwood.projected tx = some bundle)
  (policy : Pool.ironwood.revision result.prepared.era = some .postNu63)

include observed parent provider adapter atTx present policy

theorem strengthen :
    ∃ source plan, source.pool = .ironwood ∧ source.job.txIndex = 1 ∧ selected.delivered = input source plan ∧
      FormalUse group decoder hash algorithms source result.prepared result.commitments.projection
        selected.receipt.raw result.receipts plan ∧ selected.tap.matchesInput (input source plan) = true ∧
      selected.tap.description = postNu63.description ∧ selected.tap.Transcript :=
  formalOfMixedStep observed parent provider adapter atTx present policy selected.checked

/-- Consume that returned use at the exact original binding span, not a second replay. -/
theorem consumed :
    ∃ source plan, source.pool = .ironwood ∧ source.job.txIndex = 1 ∧ selected.delivered = input source plan ∧
      algorithms.bindingSignature plan.bindingKey plan.message (source.tail.bindingSig.extract selected.receipt.raw) ∧
      ∃ ps, (Zcash.Snark.readProof? (postNu63.shape selected.delivered.actions.length)).run
        selected.delivered.proof.data.toList = some (ps, []) ∧
        Zcash.Snark.serializeProof ps = selected.delivered.proof.data.toList := by
  obtain ⟨source, plan, owner, idx, same, ok, _⟩ := strengthen observed parent provider adapter atTx present policy
  refine ⟨source, plan, owner, idx, same, ok.toSelectedUse.bindingSignature.2.2, ?_⟩
  rw [same]
  exact ok.formal.canonical

end

/-- A header-only change preserves every row and the proof. A genuine h421 proof
fits the h424 framing. The historical bad binding stops before native dispatch;
we check its unchanged proof here, then isolate the signature veto even with
both other approval bits set. Nothing in this control authorizes the mutant. -/
def separations : Option Unit := do
  let r ← fixture
  let good ← retained r r.original
  let raw := good.raw
  let tap := r.boundary
  let other := raw.set! 8 (raw[8]! ^^^ 1)
  let equalRows ← inputAt other 1 .ironwood .postNu63
  guard (tap.matchesInput equalRows && (publish good other 1 .ironwood .postNu63 tap).isNone)
  guard ((publish good raw 0 .ironwood .postNu63 tap).isNone &&
    (publish good raw 1 .orchard .postNu63 tap).isNone && (publish good raw 1 .ironwood .fixedPostNu62 tap).isNone)
  let alternate ← bytes r.alternate
  let swapped := raw.extract 0 r.proofStart ++ alternate ++ raw.extract r.proofStop raw.size
  let otherProof ← inputAt swapped 1 .ironwood .postNu63
  guard (swapped.size == raw.size && otherProof.proof == alternate && otherProof.proof != equalRows.proof &&
    (publish good swapped 1 .ironwood .postNu63 tap).isNone)
  let denied ← retained r r.badBinding
  let valid ← inputAt denied.raw 1 .ironwood .postNu63
  guard (!denied.signaturesAccepted && !denied.receiptAccepted && denied.ordinal == 1 &&
    decide (runInput valid tap = .formalAccept))
  guard ((publish denied denied.raw 1 .ironwood .postNu63 tap).isNone &&
    (publish { denied with blockAccepted := true, receiptAccepted := true }
      denied.raw 1 .ironwood .postNu63 tap).isNone)

theorem separated : separations.isSome = true := by native_decide

end Recorded

run_cmd Zcash.Meta.IronwoodAudit.report #[``Recorded.executed, ``Recorded.deployed,
  ``Recorded.strengthen, ``Recorded.consumed, ``Recorded.separated] #[
  ``Recorded.qualify, ``Recorded.separations, ``Zcash.Validation.Historical.Ironwood.publish]
