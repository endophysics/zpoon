module

public import Zcash.Primitives.Pedersen.Spec
public import Zcash.Pools.Sapling.Statement.JubjubCertificate

@[expose] public section

namespace Zcash.Primitives.Pedersen

open Zcash.Pools.Sapling.Statement
open Jubjub.Certificate

-- The same subtype as Jubjub.SubgroupPoint, without the order proof's wire codec.
local notation "SubgroupPoint" => {p : Point // Coordinates.group.InSubgroup p}

/-- Read consecutive little-endian chunks using a Horner recurrence. Higher
    windows are evaluated first; no digit or intermediate point list is built. -/
def encode (bits : BitVec width) (first : Nat) : Nat → Int
  | 0 => 0
  | n+1 => window bits first + 16 * encode bits (first + 1) n

def segmentScalar (bits : BitVec width) (i : Nat) : Int :=
  encode bits (63 * i) (segmentLength width i)

def scaled (p : SubgroupPoint) (k : Int) : Triple :=
  let scalar := (k % Int.ofNat jubjubR).toNat
  steps (enc p.val) 252 scalar

/-- Sum exactly `n` segments using an explicitly sized, subgroup-typed table. -/
def aggregate (bits : BitVec width) : (n : Nat) → (Fin n → SubgroupPoint) → Triple
  | 0, _ => neutral
  | n+1, base =>
    plus (aggregate bits n (fun i => base i.castSucc))
      (scaled (base (Fin.last n)) (segmentScalar bits n))

def hashPoint (bits : BitVec width) (base : Fin (segmentCount width) → SubgroupPoint) : Point :=
  normalize (aggregate bits (segmentCount width) base)

def hash (bits : BitVec width) (base : Fin (segmentCount width) → SubgroupPoint) : BaseField :=
  (hashPoint bits base).u

def commit (bits : BitVec width) (base : Fin (segmentCount width) → SubgroupPoint)
    (randomnessBase : SubgroupPoint) (randomness : Int) : Point :=
  normalize (plus (aggregate bits (segmentCount width) base) (scaled randomnessBase randomness))

-- The dynamic path cannot manufacture a point for an unresolved lookup.
def runSegments (lookup : Nat → Except Error SubgroupPoint) (bits : BitVec width) :
    Nat → Except Error Triple
  | 0 => .ok neutral
  | n+1 => do
    let prev ← runSegments lookup bits n
    let p ← lookup n
    return plus prev (scaled p (segmentScalar bits n))

def run (lookup : Generator) (request : Request) : Except Error Point := do
  let n := segmentCount request.width
  if request.width = 0 then throw .empty
  if request.budget < n then throw .budget
  if n > 2 ^ 32 then throw .segmentIndex
  let sum ← runSegments (fun i =>
    if h : i < 2 ^ 32 then
      match lookup request.domain ⟨i, h⟩ with
      | some p => .ok p
      | none => .error (.missingBase i)
    else .error .segmentIndex) request.bits n
  return normalize sum

def runHash (lookup : Generator) (request : Request) : Except Error BaseField :=
  (run lookup request).map (·.u)

end Zcash.Primitives.Pedersen
