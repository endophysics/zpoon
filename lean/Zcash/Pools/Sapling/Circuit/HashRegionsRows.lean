module

public import Zcash.Pools.Sapling.Circuit.HashRegionsPorts
public import Zcash.Pools.Sapling.Circuit.SignedWindowsRows

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.HashRegions

open Statement R1CS GadgetRows
open Zcash.Pools.Sapling.Circuit.System (RowFragment)
open Zcash.Primitives.Pedersen

/-- The selected hash site fixes candidate row and wire indices, separately
    from the compiler that produces all of its coefficient triples. -/
structure Site where
  firstRow : Nat
  firstAux : Nat
  personalization : BitVec 6
  wires : List Var
  out : XY

def Site.literals (s : Site) : List SignedWindows.Port :=
  (NoteTree.leBits 6 s.personalization.toNat).map .constant ++ s.wires.map .wire

def Site.port (s : Site) : Nat → SignedWindows.Port :=
  let ports := s.literals.toArray
  fun i => ports[i]?.getD (.constant false)

def compileSegment (width : Nat) (ports : Nat → SignedWindows.Port) (i aux : Nat) : SignedWindows.Compiled :=
  SignedWindows.compile (Protocol.segmentMeaning i) ports (63 * i) (segmentLength width i) aux

/-- Exactly the Edwards accumulator update in the SDK: convert the new
    Montgomery segment first, then add the prior Edwards accumulator to it.
    The first segment initializes the accumulator without an addition. -/
def appendSegment (prior next : SignedWindows.Compiled) : SignedWindows.Compiled :=
  let a := next.next
  let out := adjacentPair (a + 4)
  ⟨prior.rows ++ next.rows ++ add next.out prior.out out (.aux a) (.aux (a + 1))
    (.aux (a + 2)) (.aux (a + 3)), out, a + 6⟩

/-- `extra` counts segments after the initial one. Appending a segment
    consumes exactly six additional scratch wires and six rows. -/
def compile (width : Nat) (ports : Nat → SignedWindows.Port) (aux : Nat) : Nat → SignedWindows.Compiled
  | 0 => compileSegment width ports 0 aux
  | extra + 1 =>
    let prior := compile width ports aux extra
    appendSegment prior (compileSegment width ports (extra + 1) prior.next)

def Site.width (s : Site) : Nat := 6 + s.wires.length

def Site.compiled (s : Site) : SignedWindows.Compiled :=
  compile s.width s.port s.firstAux (segmentCount s.width - 1)

def Site.fragment (s : Site) : RowFragment := ⟨s.firstRow, s.compiled.rows⟩

def Site.check (s : Site) (system : R1CS.System) : Bool :=
  let compiled := s.compiled
  decide (compiled.out.x = s.out.x ∧ compiled.out.y = s.out.y) &&
    (RowFragment.mk s.firstRow compiled.rows).check system

def noteSite : SaplingCircuitKind → Site
  | .output => ⟨5836, 5831, 63, noteWires .output, adjacentPair 6811⟩
  | .spend => ⟨30679, 30623, 63, noteWires .spend, adjacentPair 31603⟩

def merkleSite (layer : Fin 32) : Site :=
  ⟨33184 + 1382 * layer.val, 33127 + 1381 * layer.val, BitVec.ofNat 6 layer.val,
    merkleWires layer, adjacentPair (33992 + 1381 * layer.val)⟩

def captureSites : SaplingCircuitKind → List Site
  | .output => [noteSite .output]
  | .spend => noteSite .spend :: (List.finRange 32).map merkleSite

def captureFragments (kind : SaplingCircuitKind) : List RowFragment :=
  (captureSites kind).map Site.fragment

/-- A literal row comparison against every selected hash, including the
    Edwards accumulator rows and the exact positions of both result wires. -/
def checkCapture {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind) : Bool :=
  (captureSites kind).all (Site.check · artifact.system)

end Zcash.Pools.Sapling.Circuit.HashRegions
