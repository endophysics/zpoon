module

public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Statements
public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Capability

/-! Opt-in NU8 Sapling authorization. `Validation` alone gives the literal-base
consumer; this facade also provides the source-derived protocol corollaries.
Production collector, retained switch and publication proofs live separately
in `Zcash.Runtime.NU8RedJubjubPublication`. Policy rejection of unknown metadata or an
inactive bundle stays distinct from the typed checker's capability refusal.
Neither changes the default validator or adds Sapling note-tree primitives. -/
