module

public import Zcash.Pools.Sapling.Circuit.HistoricalSetup

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.HistoricalSetup

open Zcash.Primitives.Groth16

/-- Public and algebraic certification, indexed by the exact key, validated
    recorder output and complete parameter file. The offline checker produces
    this result; deterministic transaction authorization does not require it. -/
structure Certified {k : SaplingCircuitKind} (key : SelectedKey k)
    (artifact : Artifact.Validated k) (raw : ByteArray) : Prop where
  publicFacts : PublicCertificate key artifact raw
  algebraic : Algebraic key artifact raw

theorem Certified.association {k : SaplingCircuitKind} {key : SelectedKey k}
    {artifact : Artifact.Validated k} {raw : ByteArray} (cert : Certified key artifact raw) :
    Association key artifact :=
  ⟨raw, cert.publicFacts, cert.algebraic⟩

end Zcash.Pools.Sapling.Circuit.HistoricalSetup
