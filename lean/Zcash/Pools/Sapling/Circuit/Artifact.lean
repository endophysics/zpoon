module

public import Zcash.Pools.Sapling.Circuit.R1CS
public import Zcash.Encoding.Fields.Exec

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.Artifact

open R1CS
open Zcash.Encoding.Fields (Cursor readLE)

/-- The frozen recorder wire format, not a proof or parameter encoding. -/
inductive Error where
  | magic
  | kind (actual : Nat)
  | truncated
  | trailingBytes
  | fieldElement (offset : Nat)
  | variableTag (offset tag : Nat)
  | primaryCount (actual : Nat)
  | variableBounds
  | assignmentShape
  deriving DecidableEq, Repr

def kindByte : SaplingCircuitKind → Nat
  | .spend => 0
  | .output => 1

namespace Wire

abbrev Read (α : Type) := Cursor → Except Error (α × Cursor)

def word (width : Nat) : Read Nat := fun cursor =>
  (readLE width cursor).mapError fun _ => .truncated

def header (magic : String) (expected : Nat) : Read Unit := fun cursor => do
  let (actualMagic, cursor) ← word 8 cursor
  let expectedMagic := magic.toUTF8.data.foldr (fun b acc => b.toNat + 256 * acc) 0
  if actualMagic != expectedMagic then throw .magic
  let (tag, cursor) ← word 1 cursor
  if tag = expected then pure ((), cursor) else throw (.kind tag)

def field : Read Fr := fun cursor => do
  let (value, next) ← word 32 cursor
  if h : value < Statement.jubjubQ then
    pure (Statement.Jubjub.toField ⟨value, h⟩, next)
  else throw (.fieldElement cursor.position)

def term : Read Term := fun cursor => do
  let (tag, next) ← word 1 cursor
  let (index, next) ← word 4 next
  let var ← match tag with
    | 0 => pure (.primary index)
    | 1 => pure (.aux index)
    | _ => throw (.variableTag cursor.position tag)
  let (coeff, next) ← field next
  pure (⟨var, coeff⟩, next)

/-- Tail recursion in both dimensions of the sparse matrix. The reverse is
    only traversal bookkeeping; duplicates, zero terms and order are retained. -/
def manyList (read : Read α) : Nat → Cursor → List α → Except Error (List α × Cursor)
  | 0, cursor, acc => .ok (acc.reverse, cursor)
  | count + 1, cursor, acc =>
    match read cursor with
    | .error e => .error e
    | .ok (entry, next) => manyList read count next (entry :: acc)

def manyArray (read : Read α) : Nat → Cursor → Array α → Except Error (Array α × Cursor)
  | 0, cursor, acc => .ok (acc, cursor)
  | count + 1, cursor, acc =>
    match read cursor with
    | .error e => .error e
    | .ok (entry, next) => manyArray read count next (acc.push entry)

def lc : Read LC := fun cursor => do
  let (count, next) ← word 4 cursor
  if count * 37 > next.remaining then throw .truncated
  manyList term count next []

def row : Read Constraint := fun cursor => do
  let (a, cursor) ← lc cursor
  let (b, cursor) ← lc cursor
  let (c, cursor) ← lc cursor
  pure (⟨a, b, c⟩, cursor)

end Wire

open Wire

/-- Syntax interpretation of exactly one file: magic, circuit kind, three
    little-endian 32-bit counts and the ordered triples of sparse forms. The
    variable namespace is a byte tag followed by a little-endian 32-bit index;
    each coefficient is strictly below Fr, not reduced from an invalid word. -/
def Wire.systemFor (tag : Nat) (bytes : ByteArray) : Except Error System := do
  let ((), cursor) ← header "ZPR1CS01" tag ⟨bytes, 0, bytes.size⟩
  let (p, cursor) ← word 4 cursor
  let (n, cursor) ← word 4 cursor
  let (r, cursor) ← word 4 cursor
  if r * 12 > cursor.remaining then throw .truncated
  let (rows, endCursor) ← manyList row r cursor []
  if endCursor.position != bytes.size then throw .trailingBytes
  pure ⟨p, n, rows⟩

def decodeSystem (kind : SaplingCircuitKind) (bytes : ByteArray) : Except Error System :=
  Wire.systemFor (kindByte kind) bytes

/-- The original bytes plus their literal decoded system and checked dimensions.
    Well-formedness alone neither selects historical parameters nor authenticates
    the Rust source or its extractor. Those associations are separate. -/
structure Validated (kind : SaplingCircuitKind) where
  bytes : ByteArray
  system : System
  decoded : decodeSystem kind bytes = .ok system
  primaryCount : system.primaryCount = kind.arity + 1
  wellFormed : system.WellFormed

def validate (kind : SaplingCircuitKind) (bytes : ByteArray) : Except Error (Validated kind) :=
  match h : decodeSystem kind bytes with
  | .error e => .error e
  | .ok system =>
    if hp : system.primaryCount = kind.arity + 1 then
      if hb : system.checkBounds = true then
        .ok ⟨bytes, system, h, hp, (System.checkBounds_eq_true _).mp hb⟩
      else .error .variableBounds
    else .error (.primaryCount system.primaryCount)

/-- Syntax interpretation of the separate assignment snapshot. The leading
    primary one is a recorded value, not injected or repaired by this parser. -/
def Wire.assignmentFor (tag : Nat) (bytes : ByteArray) : Except Error Assignment := do
  let ((), cursor) ← header "ZPRASN01" tag ⟨bytes, 0, bytes.size⟩
  let (p, cursor) ← word 4 cursor
  let (n, cursor) ← word 4 cursor
  if (p + n) * 32 > cursor.remaining then throw .truncated
  let (primary, cursor) ← manyArray field p cursor (Array.emptyWithCapacity p)
  let (aux, endCursor) ← manyArray field n cursor (Array.emptyWithCapacity n)
  if endCursor.position != bytes.size then throw .trailingBytes
  pure ⟨primary, aux⟩

def decodeAssignment (kind : SaplingCircuitKind) (bytes : ByteArray) : Except Error Assignment :=
  Wire.assignmentFor (kindByte kind) bytes

namespace Validated

def readAssignment {kind : SaplingCircuitKind} (artifact : Validated kind) (bytes : ByteArray) :
    Except Error Assignment := do
  let a ← decodeAssignment kind bytes
  if a.Fits artifact.system then pure a else throw .assignmentShape

/-- The bound checks on every term are already stored in the validated value. -/
def check {kind : SaplingCircuitKind} (artifact : Validated kind) (assignment : Assignment) : Bool :=
  decide (assignment.Fits artifact.system) &&
    artifact.system.rows.all (fun c => decide (c.Holds assignment.get))

@[simp] theorem check_eq_true {kind : SaplingCircuitKind} (artifact : Validated kind)
    (assignment : Assignment) :
    artifact.check assignment = true ↔ Satisfied artifact.system assignment := by
  simp [check, Satisfied, artifact.wellFormed]

/-- Combine full matrix satisfaction with the exact ordered statement projection.
    In particular this checks the nullifier limbs, not just the queue size. -/
def checkInput {kind : SaplingCircuitKind} (artifact : Validated kind)
    (input : kind.Inputs) (assignment : Assignment) : Bool :=
  decide (assignment.publicInputs = kind.primary input) && artifact.check assignment

@[simp] theorem checkInput_eq_true {kind : SaplingCircuitKind} (artifact : Validated kind)
    (input : kind.Inputs) (assignment : Assignment) :
    artifact.checkInput input assignment = true ↔
      assignment.publicInputs = kind.primary input ∧ Satisfied artifact.system assignment := by
  simp [checkInput]

end Validated

end Zcash.Pools.Sapling.Circuit.Artifact
