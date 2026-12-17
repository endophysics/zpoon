module

public import Zcash.Network.Public

@[expose] public section

namespace Zcash.Network.NU8

/-! Read-only identity and registry data for Draft ZIPs 280 and 248 at
`fe4349d6a619e05226c261a9b2517c86a5fe18bf`. This namespace is not an executable
`Upgrade` or transaction policy. No value here schedules a configured activation. -/

inductive DraftActivation where
  | unpublished
  | proposed (height : UInt32)
  deriving Repr, DecidableEq, BEq

/-- ZIP 280:102–104. An unpublished height is not a configured omission. -/
def activation : Network → DraftActivation
  | .mainnet => .unpublished
  | .testnet => .proposed 4726000

def branchId : UInt32 := 0x42e13092

/-- ZIP 280:106–110. Peer protocol metadata, not a handshake capability. -/
def minimumNetworkProtocolVersion : Network → UInt32
  | .mainnet => 170210
  | .testnet => 170200

def transactionVersion : UInt32 := 7

def versionGroupId : UInt32 := 0x8787a320

abbrev BundleId := UInt8 × UInt8

structure BundleRegistration where
  id : BundleId
  valuePoolDelta : Bool
  effects : Bool
  authorization : Bool
  deriving Repr, DecidableEq, BEq

/-- ZIP 248:380–396. The booleans indicate where the type may appear. -/
def registeredBundles : List BundleRegistration := [
  ⟨(0, 0), true, true, true⟩,  -- Transparent
  ⟨(1, 0), true, true, false⟩, -- Coinbase
  ⟨(2, 0), true, true, true⟩,  -- Sapling
  ⟨(3, 0), true, true, true⟩,  -- Orchard
  ⟨(4, 0), true, true, true⟩,  -- Ironwood
  ⟨(5, 0), true, false, false⟩, -- Explicit fee
  ⟨(6, 0), true, false, false⟩  -- NSM removal
]

/-- ZIP 280:73–87. Draft activation is independent of registration. -/
def activeBundleIds : List BundleId := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)]

/-- ZIP 248:411–427. Non-normative examples with provisional number pairs. -/
def provisionalBundleIds : List BundleId := [(2, 1), (3, 1), (3, 2), (4, 1)]

/-- ZIP 280:89–92. Entries are `(bundleType, sighashVariant)`. -/
def activeSighashVariants : List (UInt8 × UInt8) := [(0, 0), (2, 0), (3, 0), (4, 0)]

/-- ZIP 248:2184–2206. Assignment is not activation of a funding stream. -/
def lockboxRecipients : List (UInt8 × String) := [(0, "DEFERRED_POOL"), (1, "FDLDF_POOL")]

end Zcash.Network.NU8
