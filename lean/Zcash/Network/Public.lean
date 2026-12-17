module

public import Std

@[expose] public section

namespace Zcash.Network

inductive Network where
  | mainnet
  | testnet
deriving Repr, DecidableEq

inductive Upgrade where
  | genesis
  | beforeOverwinter
  | overwinter
  | sapling
  | blossom
  | heartwood
  | canopy
  | nu5
  | nu6
  | nu6_1
  | nu6_2
  | nu6_3
  | nu7
deriving Repr, DecidableEq

def Upgrade.code : Upgrade → UInt32
  | .genesis => 0
  | .beforeOverwinter => 1
  | .overwinter => 2
  | .sapling => 3
  | .blossom => 4
  | .heartwood => 5
  | .canopy => 6
  | .nu5 => 7
  | .nu6 => 8
  | .nu6_1 => 9
  | .nu6_2 => 10
  | .nu6_3 => 11
  | .nu7 => 12

/-- Stable catalog label for a modeled upgrade identity. -/
def Upgrade.catalogLabel : Upgrade → String
  | .genesis => "Genesis"
  | .beforeOverwinter => "Sprout"
  | .overwinter => "Overwinter"
  | .sapling => "Sapling"
  | .blossom => "Blossom"
  | .heartwood => "Heartwood"
  | .canopy => "Canopy"
  | .nu5 => "NU5"
  | .nu6 => "NU6"
  | .nu6_1 => "NU6.1"
  | .nu6_2 => "NU6.2"
  | .nu6_3 => "NU6.3"
  | .nu7 => "NU7"

/--
The first two selections are not named network upgrades: `genesis` applies
only at height zero and `beforeOverwinter` names the positive-height Sprout
period before Overwinter.
-/
def Upgrade.catalogPhase : Upgrade → String
  | .genesis => "genesis"
  | .beforeOverwinter => "sprout"
  | _ => "network-upgrade"

def activationHeight : Network → Upgrade → UInt32
  | .mainnet, .genesis => 0
  | .mainnet, .beforeOverwinter => 1
  | .mainnet, .overwinter => 347500
  | .mainnet, .sapling => 419200
  | .mainnet, .blossom => 653600
  | .mainnet, .heartwood => 903000
  | .mainnet, .canopy => 1046400
  | .mainnet, .nu5 => 1687104
  | .mainnet, .nu6 => 2726400
  | .mainnet, .nu6_1 => 3146400
  | .mainnet, .nu6_2 => 3364600
  | .mainnet, .nu6_3 => 3428143
  | .mainnet, .nu7 => 3543405
  | .testnet, .genesis => 0
  | .testnet, .beforeOverwinter => 1
  | .testnet, .overwinter => 207500
  | .testnet, .sapling => 280000
  | .testnet, .blossom => 584000
  | .testnet, .heartwood => 903800
  | .testnet, .canopy => 1028500
  | .testnet, .nu5 => 1842420
  | .testnet, .nu6 => 2976000
  | .testnet, .nu6_1 => 3536500
  | .testnet, .nu6_2 => 4052000
  | .testnet, .nu6_3 => 4134000
  | .testnet, .nu7 => 4465026

/-- ZIP 257 start. The restriction ends at `activationHeight network .nu6_2`,
independently of the post-NU6.2 verifying key. -/
def temporaryOrchardRestrictionHeight : Network → UInt32
  | .mainnet => 3363426
  | .testnet => 4048500

/-- ZIP 257 metadata for both public networks; not a peer-handshake implementation. -/
def nu62MinimumNetworkProtocolVersion : UInt32 := 170150

def branchId : Upgrade → Option UInt32
  | .genesis | .beforeOverwinter => none
  | .overwinter => some 0x5ba81b19
  | .sapling => some 0x76b809bb
  | .blossom => some 0x2bb40e60
  | .heartwood => some 0xf5b9230b
  | .canopy => some 0xe9ff75a6
  | .nu5 => some 0xc2d6d0b4
  | .nu6 => some 0xc8e71055
  | .nu6_1 => some 0x4dec4df0
  | .nu6_2 => some 0x5437f330
  | .nu6_3 => some 0x37a5165b
  | .nu7 => some 0x77190ad9

/-- The independent half-open activation interval for each configured upgrade. -/
def UpgradeInterval (network : Network) (height : UInt32) : Upgrade → Prop
  | .genesis => height.toNat = 0
  | .beforeOverwinter =>
      0 < height.toNat ∧ height.toNat < (activationHeight network .overwinter).toNat
  | .overwinter =>
      (activationHeight network .overwinter).toNat ≤ height.toNat ∧
        height.toNat < (activationHeight network .sapling).toNat
  | .sapling =>
      (activationHeight network .sapling).toNat ≤ height.toNat ∧
        height.toNat < (activationHeight network .blossom).toNat
  | .blossom =>
      (activationHeight network .blossom).toNat ≤ height.toNat ∧
        height.toNat < (activationHeight network .heartwood).toNat
  | .heartwood =>
      (activationHeight network .heartwood).toNat ≤ height.toNat ∧
        height.toNat < (activationHeight network .canopy).toNat
  | .canopy =>
      (activationHeight network .canopy).toNat ≤ height.toNat ∧
        height.toNat < (activationHeight network .nu5).toNat
  | .nu5 =>
      (activationHeight network .nu5).toNat ≤ height.toNat ∧
        height.toNat < (activationHeight network .nu6).toNat
  | .nu6 =>
      (activationHeight network .nu6).toNat ≤ height.toNat ∧
        height.toNat < (activationHeight network .nu6_1).toNat
  | .nu6_1 =>
      (activationHeight network .nu6_1).toNat ≤ height.toNat ∧
        height.toNat < (activationHeight network .nu6_2).toNat
  | .nu6_2 =>
      (activationHeight network .nu6_2).toNat ≤ height.toNat ∧
        height.toNat < (activationHeight network .nu6_3).toNat
  | .nu6_3 =>
      (activationHeight network .nu6_3).toNat ≤ height.toNat ∧
        height.toNat < (activationHeight network .nu7).toNat
  | .nu7 => (activationHeight network .nu7).toNat ≤ height.toNat

def selectUpgrade (network : Network) (height : UInt32) : Upgrade :=
  let value := height.toNat
  if value = 0 then .genesis
  else if value < (activationHeight network .overwinter).toNat then .beforeOverwinter
  else if value < (activationHeight network .sapling).toNat then .overwinter
  else if value < (activationHeight network .blossom).toNat then .sapling
  else if value < (activationHeight network .heartwood).toNat then .blossom
  else if value < (activationHeight network .canopy).toNat then .heartwood
  else if value < (activationHeight network .nu5).toNat then .canopy
  else if value < (activationHeight network .nu6).toNat then .nu5
  else if value < (activationHeight network .nu6_1).toNat then .nu6
  else if value < (activationHeight network .nu6_2).toNat then .nu6_1
  else if value < (activationHeight network .nu6_3).toNat then .nu6_2
  else if value < (activationHeight network .nu7).toNat then .nu6_3
  else .nu7

def UpgradeAtLeast (upgrade minimum : Upgrade) : Prop :=
  minimum.code.toNat ≤ upgrade.code.toNat
instance (upgrade minimum : Upgrade) : Decidable (UpgradeAtLeast upgrade minimum) := by
  unfold UpgradeAtLeast
  infer_instance

def networkOfRaw (raw : UInt8) : Option Network :=
  if raw.toNat = 0 then some .mainnet
  else if raw.toNat = 1 then some .testnet
  else none

end Zcash.Network
