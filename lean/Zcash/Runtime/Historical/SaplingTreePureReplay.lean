module

public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Validation.Historical.ConcreteShaExec
public import Zcash.Validation.Historical.SaplingTreeStagedSpec

public section

/-! Qualification-only replay of the actual pure finisher. The tables contain
primitive observations made by the checked staged execution, not an independent
cryptographic oracle. Each observed semantic key must have a unique value.
Unobserved inputs have an explicit total default; no primitive truth is claimed. -/
namespace Zcash.Runtime.Historical.SaplingTreePureReplay

open Zcash.Validation.Historical
open Zcash.Primitives.Historical (Receipt)
open Zcash.Primitives.Blake2b256 (Digest Interpretation)

abbrev BlakeKey := ByteArray × ByteArray
abbrev TreeKey := String × List Bool
abbrev OrchardNode := Zcash.Pools.Orchard.NoteTree.Node
abbrev SaplingNode := Zcash.Pools.Sapling.NoteTree.Node

structure Recorder where
  private blake : IO.Ref (List (BlakeKey × Digest))
  private note : IO.Ref (List (TreeKey × Option OrchardNode))
  private sapling : IO.Ref (List (TreeKey × SaplingNode))
  private invalid : IO.Ref Bool

def create : IO Recorder := do
  pure ⟨← IO.mkRef [], ← IO.mkRef [], ← IO.mkRef [], ← IO.mkRef false⟩

/-- The wrapper calls this only for replies returned by the real exchange.
The staged finisher independently verifies echo, cardinality and width. -/
def recordBlake (recorder : Recorder)
    (replies : List Zcash.Primitives.Blake2b256.Batch.Reply) : IO Unit := do
  for reply in replies do
    if h : reply.digest.size = 32 then
      recorder.blake.modify (((reply.request.personalization.val, reply.request.input),
        ⟨reply.digest, h⟩) :: ·)
    else
      recorder.invalid.set true

def recordNote (recorder : Recorder) (request : NoteTreeStaged.Request)
    (replies : List NoteTreeStaged.Reply) : IO Unit := do
  for reply in replies do
    if reply.echo != request then recorder.invalid.set true
    let call := request.call
    let key := (Zcash.Pools.Orchard.NoteTree.domain,
      Zcash.Pools.Orchard.NoteTree.sourceMessage
        (Zcash.Pools.Orchard.NoteTree.layer call.level) call.left call.right)
    recorder.note.modify ((key, reply.result) :: ·)

def recordSapling (recorder : Recorder) (request : SaplingTreeStaged.Request)
    (replies : List SaplingTreeStaged.Reply) : IO Unit := do
  for reply in replies do
    if reply.echo != request then recorder.invalid.set true
    let call := request.call
    let key := (Zcash.Pools.Sapling.NoteTree.domain,
      Zcash.Pools.Sapling.NoteTree.sourceMessage
        (Zcash.Pools.Sapling.NoteTree.layer call.level) call.left call.right)
    recorder.sapling.modify ((key, reply.result) :: ·)

/-- Immutable, total finite interpretation. The fallback concerns only keys
not represented in the transcript. -/
private def lookup [BEq κ] (table : List (κ × α)) (key : κ) (fallback : α) : α :=
  ((table.find? fun entry => entry.1 == key).map Prod.snd).getD fallback

/-- Every recorded response must agree with the resulting total interpretation,
including repeated inputs with different transport roles. -/
private def consistent [BEq κ] [BEq α] (table : List (κ × α)) (fallback : α) : Bool :=
  table.all fun (key, value) => lookup table key fallback == value

-- Distinct transport occurrences of the same semantic request must not
-- silently select one of two contradictory provider outputs.
example : consistent [(1, 2), (1, 2), (3, 4)] 0 = true := by decide
example : consistent [(1, 2), (1, 3)] 0 = false := by decide
example : lookup [(1, 2)] 3 0 = 0 := by decide

/-- A total extension of exactly the observed Sapling compression graph.
Staged success covers every reached input of the same deterministic plan. -/
def interpretation (recorder : Recorder) : IO (Except String Zcash.Pools.Sapling.NoteTree.Pedersen) := do
  if ← recorder.invalid.get then return .error "invalid recorded primitive response"
  let table ← recorder.sapling.get
  let fallback := Zcash.Pools.Sapling.NoteTree.uncommitted
  unless consistent table fallback do return .error "conflicting Pedersen replies"
  return .ok fun domain message => lookup table (domain, message) fallback

private def treeReplay {ε : Type} (recorder : Recorder)
    (validate : Zcash.Pools.Orchard.NoteTree.Sinsemilla → Zcash.Pools.Sapling.NoteTree.Pedersen →
      Except ε MixedBlockValidation.Accepted) : IO (Except String MixedBlockValidation.Accepted) := do
  let .ok pedersen ← interpretation recorder | return .error "inconsistent recorded Pedersen response"
  let note ← recorder.note.get
  unless consistent note none do return .error "conflicting Sinsemilla replies"
  let sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla := fun domain message =>
    lookup note (domain, message) none
  match validate sinsemilla pedersen with
  | .error _ => return .error "pure original-byte validation refused"
  | .ok accepted => return .ok accepted

/-- Only SHA, Sinsemilla and Pedersen are observed; BLAKE is computed again. -/
def concreteExact (recorder : Recorder) (sha : Zcash.Primitives.Sha256.Interpretation)
    (before : State) (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (receipts : List Receipt) : IO (Except String MixedBlockValidation.Accepted) :=
  treeReplay recorder fun sinsemilla pedersen =>
    ConcreteBlake.validateExact sha sinsemilla pedersen before cursor receivedAt (fun _ => receipts)

/-- Only the two note trees are observed. No SHA table or default digest. -/
def shaExact (recorder : Recorder) (before : State) (cursor : Zcash.Encoding.Fields.Cursor)
    (receivedAt : Nat) (receipts : List Receipt) : IO (Except String MixedBlockValidation.Accepted) :=
  treeReplay recorder fun sinsemilla pedersen =>
    ConcreteSha.validateExact sinsemilla pedersen before cursor receivedAt (fun _ => receipts)

/-- Only the other providers' observations, for replay with local note
compression. The mixed finisher still checks their association. -/
def otherInputs (recorder : Recorder) :
    IO (Except String (Interpretation × Zcash.Pools.Sapling.NoteTree.Pedersen)) := do
  let .ok pedersen ← interpretation recorder | return .error "inconsistent recorded Pedersen response"
  let blake ← recorder.blake.get
  unless consistent blake Zcash.Primitives.Blake2b256.zero do return .error "conflicting BLAKE replies"
  let hash : Interpretation := fun personal input =>
    lookup blake (personal.val, input) Zcash.Primitives.Blake2b256.zero
  return .ok (hash, pedersen)

/-- Evaluate the real pure finisher on the staged preparation and native
receipts. Every recorded primitive response is checked against the selected
total interpretations. This is execution evidence, not provider truth. -/
def replay (recorder : Recorder) (scope : MixedBlockValidation.Prepared)
    (receipts : List Receipt) : IO (Except String (Except MixedBlockValidation.Error MixedBlockValidation.Accepted)) := do
  let .ok (hash, pedersen) ← otherInputs recorder | return .error "conflicting primitive replay inputs"
  let note ← recorder.note.get
  unless consistent note none do return .error "conflicting primitive replay inputs"
  let sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla := fun domain message =>
    lookup note (domain, message) none
  return .ok (MixedBlockValidation.finish hash sinsemilla pedersen scope receipts)

/-- Composed replay uses the selected local meaning directly, consulting a
    recorded table only for a provider that actually supplied the exchanges. -/
def selectedInputs (recorder : Recorder)
    (localNote : Option Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (localSapling : Option Zcash.Pools.Sapling.NoteTree.Pedersen) :
    IO (Except String (Interpretation × Zcash.Pools.Orchard.NoteTree.Sinsemilla × Zcash.Pools.Sapling.NoteTree.Pedersen)) := do
  if ← recorder.invalid.get then return .error "invalid recorded primitive response"
  let pedersen ← match localSapling with
    | some meaning => pure (.ok meaning)
    | none => interpretation recorder
  let .ok pedersen := pedersen | return .error "inconsistent recorded Pedersen response"
  let sinsemilla : Except String Zcash.Pools.Orchard.NoteTree.Sinsemilla ← match localNote with
    | some meaning => pure (.ok meaning)
    | none => do
      let note ← recorder.note.get
      if consistent note none then pure (.ok fun domain message => lookup note (domain, message) none)
      else pure (.error "conflicting Sinsemilla replies")
  let .ok sinsemilla := sinsemilla | return .error "inconsistent recorded Sinsemilla response"
  let blake ← recorder.blake.get
  unless consistent blake Zcash.Primitives.Blake2b256.zero do return .error "conflicting BLAKE replies"
  let hash : Interpretation := fun personal input =>
    lookup blake (personal.val, input) Zcash.Primitives.Blake2b256.zero
  return .ok (hash, sinsemilla, pedersen)

end Zcash.Runtime.Historical.SaplingTreePureReplay
