module

public import Zcash.Network.NU8
meta import Zcash.Network.NU8

@[expose] public section

namespace Tests.NU8Source

open Zcash.Network
open Zcash.Network.NU8 (DraftActivation BundleRegistration registeredBundles activeBundleIds
  provisionalBundleIds activeSighashVariants lockboxRecipients)

-- Keep the draft identity separate from the published historical schedule and code.
#guard NU8.activation .mainnet == .unpublished
#guard NU8.activation .testnet == .proposed 4726000
#guard NU8.branchId == 0x42e13092
#guard branchId .nu7 == some 0x77190ad9
#guard (NU8.minimumNetworkProtocolVersion .testnet, NU8.minimumNetworkProtocolVersion .mainnet) == (170200, 170210)
#guard (NU8.transactionVersion, NU8.versionGroupId) == (7, 0x8787a320)

#guard activeBundleIds == [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)]
#guard registeredBundles.map BundleRegistration.id == activeBundleIds
#guard (registeredBundles.filter BundleRegistration.effects).map BundleRegistration.id ==
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)]
#guard (registeredBundles.filter BundleRegistration.authorization).map BundleRegistration.id ==
  [(0, 0), (2, 0), (3, 0), (4, 0)]
#guard (registeredBundles.filter BundleRegistration.valuePoolDelta).map BundleRegistration.id == activeBundleIds
#guard provisionalBundleIds == [(2, 1), (3, 1), (3, 2), (4, 1)]
#guard !provisionalBundleIds.any (fun id => activeBundleIds.contains id)
#guard activeSighashVariants == [(0, 0), (2, 0), (3, 0), (4, 0)]
#guard lockboxRecipients == [(0, "DEFERRED_POOL"), (1, "FDLDF_POOL")]

end Tests.NU8Source
