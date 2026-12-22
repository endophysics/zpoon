module

public import Zcash.Network.Public

@[expose] public section

namespace Zcash.Transaction.Context

open Zcash.Network

def ValidContextHeight (height : UInt32) : Prop :=
  height.toNat ≤ 2147483647

inductive CheckOutcome where
  | accept
  | reject
  | incompleteContext
  | unsupported
deriving Repr, DecidableEq

def CheckOutcome.code : CheckOutcome → UInt32
  | .accept => 0
  | .reject => 1
  | .incompleteContext => 2
  | .unsupported => 3

structure TimingInput where
  mode : UInt8
  network : UInt8
  flags : UInt8
  height : UInt32
  blockTime : UInt32
  version : UInt8
  branch : UInt32
  lockTime : UInt32
  expiry : UInt32
  sequences : List UInt32
deriving Repr, DecidableEq


def TimingNetworkSupplied (input : TimingInput) : Prop :=
  input.flags.toNat % 2 = 1

def TimingHeightSupplied (input : TimingInput) : Prop :=
  (input.flags.toNat / 2) % 2 = 1

def TimingBlockTimeSupplied (input : TimingInput) : Prop :=
  (input.flags.toNat / 4) % 2 = 1

def ValidTimingFlags (input : TimingInput) : Prop :=
  input.flags.toNat < 8

def SupportedTimingVersion (version : UInt8) : Prop :=
  version.toNat = 4 ∨ version.toNat = 5 ∨ version.toNat = 6

def SupportedTimingMode (mode : UInt8) : Prop :=
  mode.toNat = 0 ∨ mode.toNat = 1 ∨ mode.toNat = 2 ∨ mode.toNat = 3

/-- The embedded branch field must be representable by a pinned consensus branch for v5/v6. -/
def ValidEmbeddedTimingBranch (input : TimingInput) : Prop :=
  input.version.toNat = 4 ∨
    input.branch = 0x5ba81b19 ∨ input.branch = 0x76b809bb ∨
    input.branch = 0x2bb40e60 ∨ input.branch = 0xf5b9230b ∨
    input.branch = 0xe9ff75a6 ∨ input.branch = 0xc2d6d0b4 ∨
    input.branch = 0xc8e71055 ∨ input.branch = 0x4dec4df0 ∨
    input.branch = 0x5437f330 ∨ input.branch = 0x37a5165b ∨
    input.branch = 0x77190ad9

def LockTimeEnabled (input : TimingInput) : Prop :=
  input.lockTime.toNat ≠ 0 ∧
    ∃ sequence ∈ input.sequences, sequence.toNat ≠ 0xffffffff

def LockTimeAccepted (input : TimingInput) : Prop :=
  ¬ LockTimeEnabled input ∨
    (input.lockTime.toNat < 500000000 ∧ TimingHeightSupplied input ∧
      input.lockTime.toNat < input.height.toNat) ∨
    (500000000 ≤ input.lockTime.toNat ∧ TimingBlockTimeSupplied input ∧
      input.lockTime.toNat < input.blockTime.toNat)

def CoinbaseExpiryAccepted (input : TimingInput) : Prop :=
  ∃ network,
    TimingNetworkSupplied input ∧ networkOfRaw input.network = some network ∧
      TimingHeightSupplied input ∧
        (if (selectUpgrade network input.height).code.toNat < Upgrade.nu5.code.toNat then
          input.expiry.toNat ≤ 499999999
        else
          input.expiry = input.height)

def NonCoinbaseExpiryAccepted (input : TimingInput) : Prop :=
  SupportedTimingVersion input.version ∧ TimingHeightSupplied input ∧
    (input.expiry.toNat = 0 ∨
      (input.expiry.toNat ≤ 499999999 ∧ input.height.toNat ≤ input.expiry.toNat))

def ModernVersionAllowed (upgrade : Upgrade) (version : UInt8) : Prop :=
  match upgrade with
  | .canopy => version.toNat = 4
  | .nu5 | .nu6 | .nu6_1 | .nu6_2 => version.toNat = 4 ∨ version.toNat = 5
  | .nu6_3 => version.toNat = 4 ∨ version.toNat = 5 ∨ version.toNat = 6
  | .nu7 => version.toNat = 5 ∨ version.toNat = 6
  | _ => False

def ModernTransactionAccepted (input : TimingInput) : Prop :=
  ∃ network,
    TimingNetworkSupplied input ∧ networkOfRaw input.network = some network ∧
      TimingHeightSupplied input ∧
        let upgrade := selectUpgrade network input.height
        UpgradeAtLeast upgrade .canopy ∧
          ModernVersionAllowed upgrade input.version ∧
            (input.version.toNat < 5 ∨ branchId upgrade = some input.branch)

/-- Mathematical acceptance predicate for the supported contextual timing operations. -/
def TimingAccepted (input : TimingInput) : Prop :=
  ValidTimingFlags input ∧
    (TimingHeightSupplied input → ValidContextHeight input.height) ∧
      SupportedTimingMode input.mode ∧ SupportedTimingVersion input.version ∧
        ValidEmbeddedTimingBranch input ∧
          ((input.mode.toNat = 0 ∧ LockTimeAccepted input) ∨
           (input.mode.toNat = 1 ∧ CoinbaseExpiryAccepted input) ∨
           (input.mode.toNat = 2 ∧ NonCoinbaseExpiryAccepted input) ∨
           (input.mode.toNat = 3 ∧ ModernTransactionAccepted input))

/-- The execution-facing context predicates have constructive decision procedures. -/
instance (height : UInt32) : Decidable (ValidContextHeight height) := by
  unfold ValidContextHeight
  infer_instance

instance (input : TimingInput) : Decidable (TimingNetworkSupplied input) := by
  unfold TimingNetworkSupplied
  infer_instance

instance (input : TimingInput) : Decidable (TimingHeightSupplied input) := by
  unfold TimingHeightSupplied
  infer_instance

instance (input : TimingInput) : Decidable (TimingBlockTimeSupplied input) := by
  unfold TimingBlockTimeSupplied
  infer_instance

instance (input : TimingInput) : Decidable (ValidTimingFlags input) := by
  unfold ValidTimingFlags
  infer_instance

instance (version : UInt8) : Decidable (SupportedTimingVersion version) := by
  unfold SupportedTimingVersion
  infer_instance

instance (mode : UInt8) : Decidable (SupportedTimingMode mode) := by
  unfold SupportedTimingMode
  infer_instance

instance (input : TimingInput) : Decidable (ValidEmbeddedTimingBranch input) := by
  unfold ValidEmbeddedTimingBranch
  infer_instance

instance (input : TimingInput) : Decidable (LockTimeEnabled input) := by
  unfold LockTimeEnabled
  -- Search only the supplied sequences, not the entire UInt32 domain.
  letI := List.decidableBEx (fun seq : UInt32 => seq.toNat ≠ 0xffffffff) input.sequences
  infer_instance

instance (upgrade : Upgrade) (version : UInt8) :
    Decidable (ModernVersionAllowed upgrade version) := by
  unfold ModernVersionAllowed
  cases upgrade <;> infer_instance

end Zcash.Transaction.Context
