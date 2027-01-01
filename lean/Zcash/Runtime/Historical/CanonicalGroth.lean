module

public import Zcash.Runtime.Historical.RawLocalOpeningKeys
import all Zcash.Primitives.Groth16.KeyCertificate
import all Zcash.Runtime.Historical.CanonicalGrothData

namespace Zcash.Runtime.Historical.BranchProbe.RawLocalOpening

open Zcash.Primitives.Groth16 Zcash.Primitives.Groth16.KeyCertificate
open Zcash.Pools.Sapling (SaplingCircuitKind)

private def certify {n : Nat} {raw : ByteArray} (w : Coordinates)
    (ok : w.check = true) (wire : w.bytes = raw) (arity : w.ic.length = n) (count : n < 2 ^ 32) :
    Groth16KeyPin n raw :=
  let eq := w.arity.trans arity
  let sound := w.sound ok (eq.symm ▸ count)
  ⟨w.key, sound.1, eq, sound.2.trans wire⟩

macro "literal_key_bytes" "[" ids:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Coordinates.bytes, CanonicalGrothData.alpha, CanonicalGrothData.betaG1,
      CanonicalGrothData.beta, CanonicalGrothData.gamma, G1Words.bytes, G2Words.bytes, fieldBytes,
      KeyWire.countBytes, List.foldl_cons, List.foldl_nil, List.length_cons, List.length_nil,
      ByteArray.append_assoc, $ids,*])

public section

-- The checks run once for each immutable artifact. Curve and subgroup
-- arithmetic reduces in the model, not in the production Montgomery field.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- The selected Sapling Spend key, with the circuit's leading IC term. -/
def canonicalSpend : Groth16KeyPin (SaplingCircuitKind.spend.arity + 1) (selectedBytes .spend) :=
  certify CanonicalGrothData.spend (by decide +kernel)
    (by literal_key_bytes [CanonicalGrothData.spend, selectedBytes]) rfl (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- The selected Sapling Output key, with the circuit's leading IC term. -/
def canonicalOutput : Groth16KeyPin (SaplingCircuitKind.output.arity + 1) (selectedBytes .output) :=
  certify CanonicalGrothData.output (by decide +kernel)
    (by literal_key_bytes [CanonicalGrothData.output, selectedBytes]) rfl (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- The selected Sprout Groth16 key, with the circuit's leading IC term. -/
def canonicalSproutGroth16 : Groth16KeyPin (sproutArity + 1) sproutKeyBytes :=
  certify CanonicalGrothData.sprout (by decide +kernel)
    (by literal_key_bytes [CanonicalGrothData.sprout, sproutKeyBytes]) rfl (by decide)

end

end Zcash.Runtime.Historical.BranchProbe.RawLocalOpening
