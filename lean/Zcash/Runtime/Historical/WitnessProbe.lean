module

public import Lean.Data.Json
public import Zcash.Chain.Historical.BranchExec
import Zcash.Chain.Historical.Witness.Retained
import Zcash.Runtime.Historical.NoteTree

public section

namespace Zcash.Runtime.Historical.WitnessProbe

open Lean Zcash.Types Zcash.Validation.Historical
open Zcash.Chain.Historical Branch ShieldedHistory
open Zcash.Pools.Orchard
open Zcash.Pools.Orchard.NoteTree (Node depth uncommitted exceptional domain layer sourceMessage referenceMerge)
open Zcash.Pools.Orchard.Statement (encodeBase decodeBase)
open Zcash.Runtime.LegacyIdentity (encodeHex decodeHex)
open ActionAuthorization (Pool)
open CheckedHistory (AcceptedOccurrence)
open ShieldedEvents (Event)

private def wire (key : Hash32) := Json.str (encodeHex key.toWireBytes)

private def eventJson (e : Event) : List (String × Json) :=
  [("height", toJson e.height), ("transactionIndex", toJson e.transactionIndex),
    ("actionIndex", toJson e.actionIndex), ("commitment", wire e.action.commitment)]

private def original (e : Event) := Json.mkObj (("nullifier", wire e.action.nullifier) :: eventJson e)

private def source (c : Controller) (pool : Pool) : Json :=
  Json.mkObj [("root", wire (poolState pool c.active.state).current.root),
    ("events", .arr ((events pool (occurrences c.active)).toArray.map original))]

private def raw (json : Json) : Option Hash32 := (decodeHex json).toOption.bind Hash32.ofWireBytes
private def node (json : Json) := (raw json).bind decodeBase

/-- The SDK supplies a finite comparison graph, never a trusted root or a
witness. A key is the full 520-bit source message, not a digest. -/
private abbrev Table := Std.HashMap (List Bool) Node
private abbrev CheckedRows := Std.HashMap (List Bool) (Option Node)

private def parseTable (input : Array Json) : Option Table := do
  if input.size > 8192 then none else
    let mut table : Table := {}
    for row in input do
      let [level, l, r, value] := (← row.getArr?.toOption).toList | return ← none
      let n ← level.getNat?.toOption
      if h : n < depth then
        let key := sourceMessage (layer ⟨n, h⟩) (← node l) (← node r)
        let answer ← node value
        if let some prev := table[key]? then
          if prev != answer then return ← none
        table := table.insert key answer
      else return ← none
    return table

private abbrev Check := OptionT IO

/-- Ask a separate provider session for every distinct reached call, including
intermediate append roots, retaining the exceptional-result distinction. The
observer cannot consume a validator job, retire its stream or alter its state. -/
private def confirm (native : Zcash.Runtime.Historical.NoteTree.Backend) (offered : Table)
    (checked : IO.Ref CheckedRows) (ctx : NoteTreeStaged.Context) (role : NoteTreeStaged.Site)
    (level : NoteTree.Level) (l r : Node) : Check Node := do
  let key := sourceMessage (layer level) l r
  let known ← checked.get
  if let some actual := known[key]? then return actual.getD exceptional
  let some claimed := offered[key]? | failure
  let .ok request := NoteTreeStaged.checkRequest ctx known.size ⟨role, level, l, r⟩ | failure
  let .ok replies ← native.exchange none request | failure
  let .ok value := NoteTreeStaged.checkReply request replies | failure
  guard (value == claimed)
  let [reply] := replies | failure
  checked.modify (·.insert key reply.result)
  return value

private def cover (native : Zcash.Runtime.Historical.NoteTree.Backend) (offered : Table)
    (checked : IO.Ref CheckedRows) (job : Nat) (pool : Pool) (xs : List AcceptedOccurrence) : Check Unit := do
  let owner : NoteTreeOccurrences.Pool := match pool with | .orchard => .orchard | .ironwood => .ironwood
  let candidate : NoteTree.Sinsemilla := fun _ msg => offered[msg]?
  let mut tree := Witness.seed candidate
  for x in xs do
    let ctx : NoteTreeStaged.Context := ⟨job, x.block.hash, x.block.parentHash, x.block.rawSha256⟩
    for event in ShieldedEvents.blockEvents pool x.height x.block do
      let some leaf := decodeBase event.action.commitment | failure
      let i := tree.count
      let some next := NoteTree.Witness.append (referenceMerge candidate) tree [leaf] | failure
      let some path := NoteTree.Witness.lookup next i | failure
      let mut value := leaf
      for sibling in path.siblings, n in [:depth] do
        if h : n < depth then
          let (l, r) := if i.testBit n then (sibling, value) else (value, sibling)
          value ← confirm native offered checked ctx (.append owner i) ⟨n, h⟩ l r
      guard (path.siblings.length == depth && value == next.root)
      tree := next
    guard (encodeBase tree.root == poolRoot pool x.roots)

/-- Source-independent padding, then the actual pre/post lineages. Unreached
inputs of the total extension are irrelevant: coverage failure rejects the
observation, never maps an unavailable primitive to a successful exception. -/
private def interpretation (native : Zcash.Runtime.Historical.NoteTree.Backend) (offered : Table)
    (before after : Controller) : Check NoteTree.Sinsemilla := do
  let .ok job ← native.allocateJob | failure
  let checked ← IO.mkRef ({} : CheckedRows)
  let genesis := before.active.state.profile.consensus.genesis
  let mut empty := uncommitted
  for n in [:depth] do
    if h : n < depth then
      empty ← confirm native offered checked ⟨job, genesis.blockHash, 0, genesis.rawSha256⟩ .empty ⟨n, h⟩ empty empty
  guard (encodeBase empty == emptyOrchardState.current.root)
  let xs := occurrences before.active
  let ys := occurrences after.active
  for pool in [Pool.orchard, .ironwood] do
    cover native offered checked job pool xs
    if before.generation != after.generation then cover native offered checked job pool ys
  let table ← checked.get
  return fun d msg => if d == domain then table[msg]?.join else none

private def pathJson (w : Witness.Located) : Json :=
  Json.mkObj (eventJson w.event ++ [("position", toJson w.path.index), ("root", wire (encodeBase w.path.root)),
    ("siblings", .arr (w.path.siblings.toArray.map (wire ∘ encodeBase)))])

private def inspect {s pool owner c} (store : Witness.Retained s pool owner c) (request : Json) : Option Json := do
  let k ← (request.getObjValAs? Nat "cut").toOption
  let i ← (request.getObjValAs? Nat "position").toOption
  let a ← (request.getObjValAs? Nat "start").toOption
  let b ← (request.getObjValAs? Nat "end").toOption
  let key ← raw (← (request.getObjVal? "nullifier").toOption)
  let v ← Witness.view store k
  let located : Option Witness.Located := (v.atPosition i).map (·.witness)
  let rebuilt : Option Witness.Located := (Witness.track v.scope i).map (·.witness)
  guard (decide (located = rebuilt))
  let answer := match (v.interval a b key).result with
    | .invalidBounds => Json.mkObj [("status", .str "invalid")]
    | .absent _ => Json.mkObj [("status", .str "absent")]
    | .present hit => Json.mkObj [("status", .str "present"), ("occurrence", original hit.event)]
  return Json.mkObj [("path", (located.map pathJson).getD .null), ("absence", answer)]

/-- Read-only campaign endpoint. Reconstruct the prior store once for this
batch, then consume precisely the controller publication. `progress` on a
failure refers to discarded private work, never to published records. -/
private def batch (native : Zcash.Runtime.Historical.NoteTree.Backend) (before : Controller)
    (keys : List Handle) (answer : Outcome) (frame : Json) : Check Json := do
  let .ok rows := frame.getObjValAs? (Array Json) "table" | failure
  let .ok queries := frame.getObjValAs? (Array Json) "queries" | failure
  guard (queries.size ≤ 1024)
  let some offered := parseTable rows | failure
  let s ← interpretation native offered before answer.published
  let some orchard := Witness.retain s .orchard 0 before | failure
  let some ironwood := Witness.retain s .ironwood 0 before | failure
  let some newOrchard := Witness.Observer.follow orchard keys answer | failure
  let some newIronwood := Witness.Observer.follow ironwood keys answer | failure
  let mut results := #[]
  for request in queries do
    let some result := (match (request.getObjValAs? String "pool").toOption with
      | some "orchard" => inspect newOrchard request
      | some "ironwood" => inspect newIronwood request
      | _ => none) | failure
    results := results.push result
  return .arr results

structure Publication where
  before : Controller
  answer : Outcome

/-- On success, the old height minus the retained height counts exactly the
top handles selected from the old stack. On failure follow ignores the keys. -/
private def Publication.keys (p : Publication) : List Handle :=
  if p.answer.failure.isSome then [] else
    let retained := p.answer.published.active.state.height - p.answer.progress
    (p.before.active.records.take (p.before.active.state.height - retained)).map (handle p.before.generation)

def observe (path : String) (c : Controller) (prior : Option Publication) (frame : Json) : IO Json := do
  let header := [("generation", toJson c.generation), ("cut", toJson c.active.state.height),
    ("tip", .str c.active.state.tip.displayHex)]
  let refuse := fun code => Json.mkObj ([("status", .str "refused"), ("code", .str code)] ++ header)
  if (frame.getObjValAs? String "op").toOption == some "witnessSource" then
    return Json.mkObj ([("status", .str "ok"), ("pools", Json.mkObj [
      ("orchard", source c .orchard), ("ironwood", source c .ironwood)])] ++ header)
  if (frame.getObjValAs? Nat "generation").toOption != some c.generation then return refuse "stale"
  let transition := prior.getD ⟨c, ⟨c, none, 0⟩⟩
  let native ← Zcash.Runtime.Historical.NoteTree.Backend.create path
  try
    let some results ← (batch native transition.before transition.keys transition.answer frame).run
      | return refuse "unavailable"
    return Json.mkObj ([("status", .str "ok"), ("results", results)] ++ header)
  catch _ => return refuse "unavailable"
  finally native.retire

end Zcash.Runtime.Historical.WitnessProbe
