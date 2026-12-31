module

import Zcash.Pools.Sapling.Circuit.BellmanSetupPhase2
meta import Zcash.Pools.Sapling.Circuit.BellmanSetupPhase2

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Circuit Zcash.Primitives.Groth16
open R1CS BellmanParameters
open EthLib.Cryptography.Bls (G1 G2)

/-- One synthesis row, `z + 2u` × `3` = `u`, plus two public density
    rows. The fourth row is padding. Wire order is `1,z,u`. -/
private def system (auxCoeff : Fr := 2) : R1CS.System :=
  ⟨2, 1, [⟨[⟨.primary 1, 1⟩, ⟨.aux 0, auxCoeff⟩], [⟨.primary 0, 3⟩], [⟨.aux 0, 1⟩]⟩]⟩

private def lag (i : Nat) : Fr :=
  let w := BellmanQAP.node system i
  let x := w⁻¹ * (2 : Fr)
  (1 + x + x * x + x * x * x) * ((4 : Fr)⁻¹)

private def basis : BellmanSetupBasis.Points where
  alpha := commitG1 5
  betaG1 := commitG1 7
  betaG2 := commitG2 7
  tau := commitG2 2
  l1 := (Array.range 4).map (commitG1 ∘ lag)
  l2 := (Array.range 4).map (commitG2 ∘ lag)
  alpha1 := (Array.range 4).map fun i => commitG1 (5 * lag i)
  beta1 := (Array.range 4).map fun i => commitG1 (7 * lag i)
  h := #[commitG1 15, commitG1 30, commitG1 60]

private def ic : List G1 := [commitG1 (7 * lag 1 + 15 * lag 0), commitG1 (7 * (lag 0 + lag 2))]
private def unscale : Fr := (11 : Fr)⁻¹
private def h : Array G1 := #[commitG1 (15 * unscale), commitG1 (30 * unscale), commitG1 (60 * unscale)]
private def l : Array G1 := #[commitG1 (15 * lag 0 * unscale)]
private def a : Array G1 := #[commitG1 (lag 1), commitG1 (lag 0 + lag 2), commitG1 (2 * lag 0)]
private def b1 : Array G1 := #[commitG1 (3 * lag 0)]
private def b2 : Array G2 := #[commitG2 (3 * lag 0)]

private def counts : ParameterWire.Counts := ⟨3, 1, 3, 1, 1⟩

private def queryBytes {P : Type} (xs : Array P) (encode : P → ByteArray) : ByteArray :=
  xs.foldl (fun out p => out ++ encode p) (KeyWire.countBytes xs.size)

private def key (ic : List G1) : VerifyingKey :=
  ⟨commitG1 5, commitG1 7, commitG2 7, G2.generator, commitG1 11, commitG2 11, ic⟩

private def coreBytes (key : VerifyingKey) (h l a b1 : Array G1) (b2 : Array G2) : ByteArray :=
  key.encode ++ queryBytes h KeyWire.encodeG1 ++ queryBytes l KeyWire.encodeG1 ++
    queryBytes a KeyWire.encodeG1 ++ queryBytes b1 KeyWire.encodeG1 ++ queryBytes b2 KeyWire.encodeG2

private def queries (sys : R1CS.System) : BellmanSetupQueries.Queries :=
  BellmanSetupQueries.compute sys basis.l1 basis.l2 basis.alpha1 basis.beta1

private def finalCheck (ic : List G1) (h l a b1 : Array G1) (b2 : Array G2) : Bool :=
  let vk := key ic
  let final : BellmanSetupCore.Final := ⟨vk, BellmanSetupBasis.at1 h, BellmanSetupBasis.at1 l⟩
  BellmanSetupCore.check basis (queries system) final (coreBytes vk h l a b1 b2) counts

private def require (name : String) (actual expected : Bool) : IO Unit := do
  if actual != expected then throw (IO.userError s!"{name}: expected {expected}, got {actual}")

/-- A valid complete wire parse does not pin the synthesis matrix: changing
    just one coefficient leaves the dimensions and points intact but fails the
    exact same ordered query check as the historical certificate. The suffix
    here is only a parser fixture; no historical provenance is asserted. -/
private def checkParsedMatrix : IO Unit := do
  let raw := coreBytes (key ic) h l a b1 b2 ++ ⟨Array.replicate 64 0⟩ ++ KeyWire.countBytes 0
  match SaplingCeremonyWire.readPhase2 2 counts raw with
  | .error e => throw (IO.userError s!"fixture failed full wire admission: {reprStr e}")
  | .ok phase =>
    let f := BellmanSetupPhase2.finalPoints phase
    require "parsed core and original matrix" (BellmanSetupCore.check basis (queries system) f raw counts) true
    require "parsed core and changed auxiliary coefficient"
      (BellmanSetupCore.check basis (queries (system 4)) f raw counts) false

#eval checkParsedMatrix

/-- All negative points are finite standard-generator multiples. No parser
    or selected historical digest can mask a failed algebraic check. -/
public def main : IO Unit := do
  require "known public radix" (BellmanSetupBasis.check basis system) true
  require "missing radix slot" (BellmanSetupBasis.check { basis with l2 := basis.l2.pop } system) false
  require "wrong G2 Lagrange slot" (BellmanSetupBasis.check
    { basis with l2 := basis.l2.set! 1 (commitG2 (lag 1 + 1)) } system) false
  require "original ordered core" (finalCheck ic h l a b1 b2) true
  require "swapped constant IC" (finalCheck ic.reverse h l a b1 b2) false
  require "swapped sparse A slots" (finalCheck ic h l a.reverse b1 b2) false
  require "wrong cross-group B" (finalCheck ic h l a b1 #[commitG2 (3 * lag 0 + 1)]) false
  require "wrong H position 1" (finalCheck ic (h.set! 1 (commitG1 30)) l a b1 b2) false
  require "wrong L delta scaling" (finalCheck ic h #[commitG1 (15 * lag 0)] a b1 b2) false
  require "correct contribution" (BellmanSetupUpdate.checkTransition
    (commitG1 2) (commitG1 22) (commitG1 3) (commitG1 33) (commitG2 13) (commitG2 143)) true
  require "wrong cumulative delta with valid knowledge ratio" (BellmanSetupUpdate.checkTransition
    (commitG1 2) (commitG1 23) (commitG1 3) (commitG1 33) (commitG2 13) (commitG2 143)) false
  IO.println "Sapling exact setup synthetic relations passed"
