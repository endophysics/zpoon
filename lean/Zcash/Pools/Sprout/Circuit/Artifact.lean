module

public import Zcash.Pools.Sapling.Circuit.ArtifactWire

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.Artifact

open Sapling.Circuit.R1CS
open Sapling.Circuit.Artifact (Error)
open Sapling.Circuit.Artifact.Wire

/-- Recorder role of the historical JoinSplit. This is neither a third
Sapling circuit nor a proof revision byte on the transaction wire. -/
def tag : Nat := 2

def decodeSystem (bytes : ByteArray) : Except Error System := systemFor tag bytes

/-- A complete ordered matrix, including the recorder's final density rows.
Checking that these are the JoinSplit rows and binding them to the historical
parameters are separate from this grammar and index check. -/
structure Validated where
  bytes : ByteArray
  system : System
  decoded : decodeSystem bytes = .ok system
  primaryCount : system.primaryCount = 10
  wellFormed : system.WellFormed

def validate (bytes : ByteArray) : Except Error Validated :=
  match h : decodeSystem bytes with
  | .error e => .error e
  | .ok s =>
    if primary : s.primaryCount = 10 then
      if valid : s.checkBounds = true then
        .ok ⟨bytes, s, h, primary, (System.checkBounds_eq_true _).mp valid⟩
      else .error .variableBounds
    else .error (.primaryCount s.primaryCount)

theorem Validated.encoding (artifact : Validated) :
    SystemEncoding tag artifact.bytes artifact.system :=
  (systemFor_exact _ _ _).mp artifact.decoded

theorem validate_exact {bytes : ByteArray} {artifact : Validated}
    (ok : validate bytes = .ok artifact) : artifact.bytes = bytes := by
  unfold validate at ok
  split at ok
  · contradiction
  · split at ok
    · split at ok
      · cases ok; rfl
      · contradiction
    · contradiction

def Validated.readAssignment (artifact : Validated) (bytes : ByteArray) : Except Error Assignment := do
  let a ← assignmentFor tag bytes
  if a.Fits artifact.system then pure a else throw .assignmentShape

/-- Check only the supplied assignment. Bounds were checked once while
reading the matrix, independently of any witness. -/
def Validated.check (artifact : Validated) (a : Assignment) : Bool :=
  decide (a.Fits artifact.system) && artifact.system.rows.all (fun r => decide (r.Holds a.get))

@[simp] theorem Validated.check_eq_true (artifact : Validated) (a : Assignment) :
    artifact.check a = true ↔ Satisfied artifact.system a := by
  simp [Validated.check, Satisfied, artifact.wellFormed]

end Zcash.Pools.Sprout.Circuit.Artifact
