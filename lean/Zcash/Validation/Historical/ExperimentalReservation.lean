module

public import Zcash.Network.Public
public import Zcash.Validation.Historical.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.ExperimentalReservation

open Zcash.Network.Historical (Consensus)
open Zcash.Primitives.Historical (Block)
open Zcash.Upgrades.Historical (Era policy)

/-- The selected network authority, independent of a profile name or a worker
mode. A worker's selected era comes separately from its actual parent. -/
inductive Deployment where
  | «public» (network : Zcash.Network.Network)
  | «private»
  deriving DecidableEq

/-- The protocol's public reservation note, separate from the raw codec and
from the pinned zcashd operational format rules. An unflagged layout has no
serialized group ID. The private case removes only this public restriction;
it does not enable any additional layout. -/
def SourcePublicExperimentalReservation (deployment : Deployment) (tx : Transaction) : Prop :=
  match deployment with
  | .private => True
  | .public _ => tx.version ≠ 0x7fffffff ∧
      (tx.overwintered = true → tx.versionGroupId ≠ 0xffffffff)

/-- The supported operational format rules with the literal public note
added. This is format admission, not a complete transaction specification. -/
def SourceProtocolTransactionFormat (deployment : Deployment) (era : Era)
    (tx : Transaction) : Prop :=
  SourceTransactionFormat era tx ∧ SourcePublicExperimentalReservation deployment tx

/-- The exact domain of agreement between selected historical operational
format admission and the same rules with the public reservation note added.
On rejected inputs the two agree as well. -/
def SourceExperimentalReservationAgreement (deployment : Deployment) (era : Era)
    (tx : Transaction) : Prop :=
  match deployment with
  | .private => True
  | .public _ => ¬ (era = .sprout ∧ tx.version = 0x7fffffff ∧ SourceTransactionFormat era tx)

def BlockExperimentalReservationAgreement (deployment : Deployment) (era : Era)
    (block : Block) : Prop :=
  ∀ tx ∈ block.transactions, SourceExperimentalReservationAgreement deployment era tx

/-- No supported operational era admits the reserved group, independently
of how a decoder may handle it. Unflagged transactions project group zero. -/
theorem group_ne_reserved {era : Era} {tx : Transaction}
    (format : SourceTransactionFormat era tx) : tx.versionGroupId ≠ 0xffffffff := by
  cases era <;> simp only [SourceTransactionFormat] at format <;> grind

/-- The raw maximum cannot pass an era's version rules after Overwinter. -/
theorem reserved_version_sprout {era : Era} {tx : Transaction}
    (format : SourceTransactionFormat era tx) (reserved : tx.version = 0x7fffffff) :
    era = .sprout := by
  cases era <;> simp [SourceTransactionFormat, reserved] at format ⊢

/-- Both authorities accept the same format, or both reject it, exactly on
this domain. The only possible direction of disagreement is an operational
acceptance that the public note would exclude. -/
theorem agreement_iff_source (deployment : Deployment) (era : Era) (tx : Transaction) :
    SourceExperimentalReservationAgreement deployment era tx ↔
      (SourceTransactionFormat era tx ↔ SourceProtocolTransactionFormat deployment era tx) := by
  cases deployment with
  | «private» => simp [SourceExperimentalReservationAgreement, SourceProtocolTransactionFormat,
      SourcePublicExperimentalReservation]
  | «public» network =>
    constructor
    · intro agreement
      refine ⟨?_, And.left⟩
      intro format
      refine ⟨format, ?_, fun _ => group_ne_reserved format⟩
      intro reserved
      exact agreement ⟨reserved_version_sprout format reserved, reserved, format⟩
    · intro agrees disagreement
      exact ((agrees.mp disagreement.2.2).2.1) disagreement.2.1

/-- Exact execution/source comparison for the selected operational format
check, not the codec, relay policy, or entire transaction checker. -/
theorem operational_format_iff_protocol_of_agreement (deployment : Deployment)
    (consensus : Consensus) (era : Era) (height : Nat) (tx : Transaction)
    (agreement : SourceExperimentalReservationAgreement deployment era tx) :
    validTransactionFormat (policy consensus height era).format (policy consensus height era).sapling.active
      tx = true ↔ SourceProtocolTransactionFormat deployment era tx :=
  (validTransactionFormat_iff_source consensus era height tx).trans
    ((agreement_iff_source deployment era tx).mp agreement)

end Zcash.Validation.Historical.ExperimentalReservation
