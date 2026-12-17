module

public import Zcash.Validation.Offline.Contracts
public import Zcash.Validation.Offline.Types

@[expose] public section

namespace Zcash.Validation.Offline

open Zcash.Primitives.Offline

/-- Context is derived from the actual checked coinbase/fees/parent pools. No
caller-provided expected target, reward, or full-validity flag is accepted. -/
def headerContext (input : Input) (prepared : Prepared) : Option Zcash.Header.Offline.HeaderContext :=
  match input.transactions with
  | [] => none
  | coinbase :: _ => some {
      height := (height input).toNat
      receivedAt := input.receivedAt
      parents := input.parentHeaders
      subsidy := {
        parentNsm := input.pools.nsm.toNat
        minerFees := prepared.finalState.fees.toNat
        transparentOutputs := prepared.coinbaseTransparent
        saplingValueBalance := Zcash.Pools.Offline.saplingBalance coinbase
        orchardValueBalance := Zcash.Pools.Offline.actionBalance coinbase.orchard
        ironwoodValueBalance := Zcash.Pools.Offline.actionBalance coinbase.ironwood
        deferredPoolChange := 0
        childNsm := prepared.childPools.nsm.toNat
      }
    }

/-- All non-foreign header rules, including exact contextual target and NSM reward. -/
def HeaderArithmetic (input : Input) (context : Zcash.Header.Offline.HeaderContext) : Prop :=
  Zcash.Header.Offline.ValidTargetBits input.header.bits ∧ Zcash.Header.Offline.TimeAccepted input.header context ∧
    Zcash.Header.Offline.expectedDifficultyBits input.header context = some input.header.bits ∧
      Zcash.Accounting.Offline.SubsidyAccepted context.height context.subsidy

instance (input : Input) (context : Zcash.Header.Offline.HeaderContext) : Decidable (HeaderArithmetic input context) := by
  unfold HeaderArithmetic
  infer_instance

def HeaderRules (input : Input) (prepared : Prepared) : Prop :=
  Zcash.Header.Offline.HeaderShape input.header ∧ input.header.previousHash = digestBytes input.parent.id ∧
    match headerContext input prepared with
    | none => False
    | some context => Zcash.Header.Offline.ParentContextComplete input.header context ∧ HeaderArithmetic input context

instance (input : Input) (prepared : Prepared) : Decidable (HeaderRules input prepared) := by
  unfold HeaderRules
  cases headerContext input prepared <;> infer_instance

/-- Hash-to-target comparison is independent of the Equihash primitive. The
input block ID must also match the separately bound genuine hash receipt. -/
def PowBound (input : Input) : Prop :=
  match Zcash.Header.Offline.decodeCompact input.header.bits with
  | none => False
  | some target => input.blockId.toNat ≤ target

instance (input : Input) : Decidable (PowBound input) := by
  unfold PowBound
  cases Zcash.Header.Offline.decodeCompact input.header.bits <;> infer_instance

/-- The pure header/work facts that must be established before any native
primitive dispatch. `targetWork` is deliberately stricter than target decoding:
the history adapter requires the SDK's representable work value, not merely a
nonzero target. -/
def HeaderWorkPrerequisites (input : Input) (prepared : Prepared) : Prop :=
  HeaderRules input prepared ∧ Zcash.Header.Offline.targetWork input.header.bits ≠ none ∧ PowBound input

/-- The pure metadata available for the opaque history-cache boundary. The
native adapter separately validates cache structure before using its partial SDK
constructor; opaque bytes are not represented as a forged Lean parsing proof. -/
def HistorySeedMetadata (input : Input) : Prop :=
  input.history.cache.isEmpty = false ∧ 0 < input.history.size ∧
    input.history.height = input.parent.height

/-- The preparation-time gate for native dispatch. It has no provider premise:
it records only facts checked by this pure transition before work is requested. -/
def NativeDispatchPrerequisites (input : Input) (prepared : Prepared) : Prop :=
  HeaderWorkPrerequisites input prepared ∧ HistorySeedMetadata input

/-- The native history operation has the stronger pure dependency on its seed
metadata as well as representable contextual work. Other native operations are
still dispatched only after the shared header/work gate. -/
def NativeJobApplicable (input : Input) (prepared : Prepared) (job : Job) : Prop :=
  match job.kind with
  | .history => NativeDispatchPrerequisites input prepared
  | _ => HeaderWorkPrerequisites input prepared

/-- Applicability is distinct from result coverage: this relation says which
calls may be made before the receipts are requested. -/
def RequiredJobsApplicable (input : Input) (prepared : Prepared) : Prop :=
  ∀ job ∈ requiredJobs input, NativeJobApplicable input prepared job

/-- Independent complete preparation includes the state transition and the
pre-dispatch native applicability graph. -/
def Preparation (input : Input) (prepared : Prepared) : Prop :=
  StatePreparation input prepared ∧ NativeDispatchPrerequisites input prepared ∧
    RequiredJobsApplicable input prepared

/-- A dispatch-ready plan makes every required call applicable before native
work starts; this is intentionally independent of any returned receipt. -/
theorem nativeDispatch_ready_implies_requiredJobs_applicable (input : Input) (prepared : Prepared)
    (ready : NativeDispatchPrerequisites input prepared) :
    RequiredJobsApplicable input prepared := by
  intro job _
  cases kind : job.kind <;> simp [NativeJobApplicable, kind, ready, ready.1]

/-- History work is never dispatched from a prepared transition without a
representable compact-work value. -/
theorem nativeDispatch_history_requires_work (input : Input) (prepared : Prepared)
    (ready : NativeDispatchPrerequisites input prepared) :
    Zcash.Header.Offline.targetWork input.header.bits ≠ none :=
  ready.1.2.1

/-- Missing state/commitment material has no zero/default-hash interpretation. -/
def SummaryReady (input : Input) (summary : Summary) : Prop :=
  summary.headerHash = some input.blockId ∧ summary.equihash = true ∧
    summary.merkleRoot.isSome = true ∧ summary.sapling.isSome = true ∧
      summary.orchard.isSome = true ∧ summary.ironwood.isSome = true ∧
        summary.history.isSome = true ∧ summary.authData.isSome = true ∧ summary.commitment.isSome = true

instance (input : Input) (summary : Summary) : Decidable (SummaryReady input summary) := by
  unfold SummaryReady
  infer_instance

structure Accepted where
  prepared : Prepared
  summary : Summary

/-- Complete profile-scoped acceptance relative to the declared trusted seed.
Preparation has already established the pure header/work and native-call
preconditions before receipts can exist. Cryptographic truth of successful
receipts is connected separately by actual-provider and per-primitive foreign
contract premises, never an axiom. -/
def Acceptance (input : Input) (receipts : List Receipt) (accepted : Accepted) : Prop :=
  Preparation input accepted.prepared ∧
    ReceiptsCover input emptySummary (requiredJobs input) receipts accepted.summary ∧
      SummaryReady input accepted.summary ∧ accepted.summary.sigops ≤ 20000

/-- The semantic foreign obligations for the exact complete job set. -/
def AllPrimitiveMeaning (input : Input) (receipts : List Receipt)
    (meaning : Input → Job → PrimitiveOutput → Prop) : Prop :=
  ∀ job ∈ requiredJobs input, ∃ receipt ∈ receipts, receipt.job = job ∧ meaning input job receipt.output

end Zcash.Validation.Offline
