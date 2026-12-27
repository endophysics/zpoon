module

public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Statements
public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Capability
public import Zcash.Runtime.NU8RedJubjubPublication

/-! Opt-in NU8 Sapling authorization. `Validation` alone gives the literal-base
consumer; this facade also provides the source-derived protocol corollaries.
The execution theorems use the production checked collector, retained switch,
and selection publication. Policy rejection of unrecognized metadata or an
inactive bundle stays distinct from the typed checker's capability refusal.
Neither changes the default validator or adds Sapling note-tree primitives. -/
