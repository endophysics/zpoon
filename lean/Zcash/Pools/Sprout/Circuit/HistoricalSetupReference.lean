module

import Zcash.Pools.Sprout.Circuit.HistoricalSetupOffline

/-- Build without `lean_sprout.c` or any linker wrapping. -/
public def main := Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline.runReference
