import Tests.HistoricalGenesisFixtures
import Zcash.Validation.Historical.ExperimentalReservation
import Zcash.Validation.Historical.MixedBlockProjectionExec
import Zcash.Primitives.Sha256.Exec
import Zcash.Primitives.Blake2b256.Exec

namespace Tests.HistoricalExperimentalReservation

open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction
open Zcash.Upgrades.Historical (Era eraAt policy)
open Zcash.Validation.Historical
open Zcash.Validation.Historical.ExperimentalReservation

private def exact (bytes : ByteArray) : Cursor := ⟨bytes, 0, bytes.size⟩

-- The fixed transparent body has a coinbase input, a one-zatoshi output
-- and a zero lock time. Both layouts end with a zero JoinSplit count.
private def transparent : ByteArray :=
  ⟨#[1] ++ Array.replicate 32 0 ++
    #[0xff, 0xff, 0xff, 0xff, 2, 0x51, 0, 0xff, 0xff, 0xff, 0xff,
      1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0x51, 0, 0, 0, 0]⟩

private def legacyMaximum : ByteArray := ⟨#[0xff, 0xff, 0xff, 0x7f]⟩ ++ transparent ++ ⟨#[0]⟩
private def legacyNeighbor : ByteArray := ⟨#[0xfe, 0xff, 0xff, 0x7f]⟩ ++ transparent ++ ⟨#[0]⟩
private def v3 : ByteArray := ⟨#[3, 0, 0, 0x80, 0x70, 0x82, 0xc4, 0x03]⟩ ++ transparent ++ ⟨#[0, 0, 0, 0, 0]⟩
private def unknownGroup : ByteArray := ⟨#[3, 0, 0, 0x80, 0xff, 0xff, 0xff, 0xff]⟩ ++ transparent ++ ⟨#[0, 0, 0, 0, 0]⟩

-- Neither hashing nor transaction projection can turn this raw word into
-- a canonical V2 word without changing the observation.
#guard match Supported.decodeExact (exact legacyMaximum) with
  | .ok (.legacy (.effectiveV2 view)) => view.version.original == 0x7fffffff
  | _ => false

private def project (raw : ByteArray) : Option Transaction := do
  let view ← (Supported.decodeExact (exact raw)).toOption
  let plan ← (MixedBlockProjection.planTransaction 0 view).toOption
  pure (MixedBlockProjection.projectTransaction Zcash.Primitives.Sha256.hash
    Zcash.Primitives.Blake2b256.hash 0 plan)

-- A small schedule tests the boundary without pretending to be a public
-- chain. The authority comparison applies the explicit Mainnet/Testnet or
-- private interpretation to these same exact candidate transactions.
private def consensus : Zcash.Network.Historical.Consensus :=
  { Tests.HistoricalGenesisFixtures.controlConsensus with
    activations := {
      overwinter := some 2
      sapling := some 3
      blossom := some 4
      heartwood := some 5
      canopy := some 6
      nu5 := none } }

private def checkFormat (era : Era) (tx : Transaction) : Bool :=
  @decide (SourceTransactionFormat era tx) (by cases era <;> unfold SourceTransactionFormat <;> infer_instance)

private def checkNote (deployment : Deployment) (tx : Transaction) : Bool :=
  @decide (SourcePublicExperimentalReservation deployment tx) (by
    cases deployment <;> unfold SourcePublicExperimentalReservation <;> infer_instance)

private def agreementDecision (deployment : Deployment) (era : Era) (tx : Transaction) :
    Decidable (SourceExperimentalReservationAgreement deployment era tx) := by
  cases deployment <;> unfold SourceExperimentalReservationAgreement
  · letI : Decidable (SourceTransactionFormat era tx) := by
      cases era <;> unfold SourceTransactionFormat <;> infer_instance
    infer_instance
  · infer_instance

private def authorities (era : Era) (tx : Transaction) : List (Bool × Bool) :=
  [.public .mainnet, .public .testnet, .private].map fun deployment =>
    (checkFormat era tx && checkNote deployment tx, @decide _ (agreementDecision deployment era tx))

private def rejection (era : Era) (height : Nat) (tx : Transaction) : Option RejectReason :=
  match transactionChecks consensus (policy consensus height era) height 1 tx with
  | .ok () => none
  | .error reason => some reason

private def checkAt (height : Nat) (raw : ByteArray) :
    Option (Era × Int × Option RejectReason × List (Bool × Bool)) := do
  let era ← eraAt consensus height
  let tx ← project raw
  pure (era, tx.version, rejection era height tx, authorities era tx)

-- Operational contextual success and literal public-note disagreement on
-- Mainnet and Testnet, but private agreement. The adjacent alias survives.
#guard decide (checkAt 1 legacyMaximum =
  some (.sprout, 0x7fffffff, none, [(false, false), (false, false), (true, true)]))
#guard decide (checkAt 1 legacyNeighbor =
  some (.sprout, 0x7ffffffe, none, [(true, true), (true, true), (true, true)]))

-- Both interpretations now reject the old alias. The recognized flagged
-- control is wrong before activation but succeeds at activation.
#guard decide (checkAt 2 legacyMaximum =
  some (.overwinter, 0x7fffffff, some .transactionVersion, [(false, true), (false, true), (false, true)]))
#guard decide (checkAt 1 v3 =
  some (.sprout, 3, some .transactionVersion, [(false, true), (false, true), (false, true)]))
#guard decide (checkAt 2 v3 =
  some (.overwinter, 3, none, [(true, true), (true, true), (true, true)]))

-- The envelope retains the reserved group, but the body dispatcher cannot
-- select a format; separately the contextual check refuses a supplied DTO
-- with that group even when the remaining fields match a valid V3.
#guard match Envelope.read (exact unknownGroup), Supported.decodeExact (exact unknownGroup) with
  | .ok (view, _), .error (.unsupported envelope) =>
    view.value.groupId == some 0xffffffff && envelope == view.value
  | _, _ => false

#guard decide ((do
  let tx ← project v3
  let wrongGroup := {tx with versionGroupId := 0xffffffff}
  pure (rejection .overwinter 2 wrongGroup, checkNote (.public .mainnet) wrongGroup,
    checkNote .private wrongGroup, authorities .overwinter wrongGroup)) =
  some (some .transactionVersion, false, true, [(false, true), (false, true), (false, true)]))

#print axioms Zcash.Validation.Historical.ExperimentalReservation.agreement_iff_source
#print axioms Zcash.Validation.Historical.ExperimentalReservation.operational_format_iff_protocol_of_agreement

end Tests.HistoricalExperimentalReservation
