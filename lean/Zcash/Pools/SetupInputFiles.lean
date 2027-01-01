module

@[expose] public section

namespace Zcash.Pools

/-- The four original file roles for offline Bellman setup association.
The circuit-sized phase-one radix and the shared radix-two anchor are distinct inputs. -/
structure SetupInputFiles where
  matrix : System.FilePath
  parameters : System.FilePath
  phase1Radix : System.FilePath
  phase1RadixOne : System.FilePath

end Zcash.Pools
