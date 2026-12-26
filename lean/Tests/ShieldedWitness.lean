module

import Tests.HistoricalGenesisFixtures
import Zcash.Chain.Historical.Witness.Proofs
meta import Tests.HistoricalGenesisFixtures
meta import Zcash.Chain.Historical.Witness.Proofs

namespace Tests.ShieldedWitness

open Zcash.Types Zcash.Validation.Historical Zcash.Pools.Orchard
open Zcash.Chain.Historical Zcash.Chain.Historical.Witness
open Tests.HistoricalGenesisFixtures
open ActionAuthorization (Pool)
open CheckedHistory (AcceptedOccurrence)

-- Frozen source models, not validator successes. Both a disabled spend and
-- a disabled output are present; the two pools share some, but not all, keys.
private def tx (o w : Option Historical.Bundle) : Transaction :=
  ⟨0, 6, true, 0, 0, 0, 0, [], [], by decide, [], 0, [], [], none, none, o, w⟩

private def bundle (enabled : Bool) (actions : List Historical.Action) : Option Historical.Bundle :=
  some ⟨enabled, !enabled, 0, 0, actions, 0, false⟩

private def occurrence (height : Nat) (txs : List Transaction) : AcceptedOccurrence :=
  ⟨⟨#[UInt8.ofNat height]⟩, { controlBlock with transactions := txs }, height, ⟨0, 0, 0⟩⟩

private def word (n : Nat) : Hash32 := BitVec.ofNat 256 n

private def populated (h : Nat) : AcceptedOccurrence :=
  occurrence h [tx (bundle false [⟨word h, 2⟩, ⟨word (10 + h), 7⟩]) (bundle true [⟨word (10 + h), 7⟩]),
    tx none none, tx (bundle true [⟨word (20 + h), 7⟩]) (bundle false [⟨word (30 + h), 2⟩])]

private def blocks (n mask : Nat) := (List.range n).map fun i =>
  if mask.testBit i then populated (i+1) else occurrence (i+1) []

private def tag : Pool → Nat | .orchard => 0 | .ironwood => 1

private def eventRow (e : ShieldedEvents.Event) : List Nat :=
  [tag e.pool, e.height, e.transactionIndex, e.actionIndex, e.action.nullifier.toNat, e.action.commitment.toNat]

-- Challenge the independent propositions directly, without invoking the
-- query, a cache, the verifier, or an equality of recomputed roots.
example : ¬ Absent .orchard [populated 1] 0 1 11 := by
  intro missed
  exact missed.2.2 0 (populated 1) (by decide) (by decide) rfl
    ⟨.orchard, 1, 0, 1, ⟨11, 7⟩⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl

example : Absent .ironwood [populated 1] 0 1 1 := by
  refine ⟨by decide, by decide, ?_⟩
  intro j block _ hi read e member
  obtain rfl : j = 0 := by omega
  obtain rfl := Option.some.inj (show some (populated 1) = some block from read)
  change e ∈ [⟨.ironwood, 1, 0, 0, ⟨11, 7⟩⟩, ⟨.ironwood, 1, 2, 0, ⟨31, 2⟩⟩] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> decide

private def collapse (_ _ _ : Nat) := 0

example : NoteTree.Witness.Inclusion collapse 2 2 [2, 2] 1 ⟨2, [2, 0], 0, 1⟩ :=
  ⟨rfl, by decide, by decide, rfl, rfl, rfl⟩

example : ¬ NoteTree.Witness.Inclusion collapse 2 2 [2] 1 ⟨2, [2, 0], 0, 1⟩ :=
  fun h => (by decide : ¬ 1 < [2].length) h.strict

example : ¬ NoteTree.Witness.Inclusion collapse 2 2 [2, 2] 1 ⟨2, [3, 0], 0, 1⟩ :=
  fun h => (by decide : [3, 0] ≠ [2, 0]) h.siblings

-- Emit facts, not a local verdict. A separate reader generates the complete
-- expected stream with bottom-up arrays and an independent list of Actions.
private def emit (fields : List Nat) := IO.println (toString fields)

private def merge (level a b : Nat) : Nat := (31 * a + 251 * b + 1009 * (level+1)) % 65521

private def small : IO Unit := do
  for d in [:6] do
    let size := 2 ^ d
    for n in [:size + 1] do
      let values := (List.range n).map fun i => [2, 7, 7, 5, 2, 11, 3][i % 7]!
      let some tree := NoteTree.Witness.build merge 2 d values | throw (IO.userError "missing tree")
      -- Every split, including full followed by empty, and a refused append
      -- that would fit at least its first leaf whenever capacity remains.
      let mut agree := 0
      for k in [:n+1] do
        let some start := NoteTree.Witness.build merge 2 d (values.take k) | throw (IO.userError "missing split")
        let some rebuilt := NoteTree.Witness.append merge start (values.drop k) | throw (IO.userError "split")
        if rebuilt.root == tree.root && (List.range (n+1)).all (fun i =>
            decide (NoteTree.Witness.lookup rebuilt i = NoteTree.Witness.lookup tree i)) then agree := agree + 1
      let overflow := NoteTree.Witness.append merge tree (List.replicate (size - n + 1) 3)
      for i in [:size+1] do
        let got := match NoteTree.Witness.lookup tree i with
          | none => []
          | some p => [p.index, p.leaf, p.root] ++ p.siblings ++ (p.recomputeRoot merge d).toList
        emit ([0, d, n, i, agree, overflow.isSome.toNat, tree.count, tree.root,
          NoteTree.interval merge 2 d values] ++ NoteTree.Witness.referenceSiblings merge 2 d values i ++ got)

private def spans : IO Unit := do
  for n in [:5] do
    for mask in [:2^n] do
      let xs := blocks n mask
      for pool in [Pool.orchard, .ironwood] do
        for a in [:n+2] do
          for b in [:n+2] do
            for key in [1,2,3,4,11,12,13,14,21,22,23,24,31,32,33,34,41] do
              let got := match query pool xs a b (word key) with
                | .invalidBounds => [0]
                | .absent _ => [1]
                | .present hit => [2, hit.blockIndex, hit.occurrence.raw[0]!.toNat] ++ eventRow hit.event
              emit ([1, n, mask, tag pool, a, b, key] ++ got)

private def mix : NoteTree.Sinsemilla := fun domain bits =>
  if domain != "z.cash:Orchard-MerkleCRH" then none
  else some (Statement.baseOfNat (bits.foldl (fun n bit => (31 * n + bit.toNat) % 65521) 1))

private def pathRow (w : Located) : List Nat :=
  [w.path.index, w.path.leaf.val, w.path.root.val] ++ w.path.siblings.map Fin.val ++ eventRow w.event

private def full : IO Unit := do
  for pool in [Pool.orchard, .ironwood] do
    let mut snapshot := seed mix
    let mut xs := []
    for k in [:8] do
      if k > 0 then
        let block := if k == 4 then occurrence k [] else populated k
        let some next := push mix pool snapshot block | throw (IO.userError "push")
        snapshot := next
        xs := xs ++ [block]
      let v : View mix := ⟨⟨controlProfile, pool, xs⟩, snapshot⟩
      for i in [:snapshot.count+1] do
        let data := match v.atPosition i with
          | none => []
          | some t => pathRow t.witness ++ ((t.witness.path.recomputeRoot (NoteTree.referenceMerge mix) 32).toList.map Fin.val)
        emit ([2, tag pool, k, i, snapshot.count, snapshot.root.val] ++ data)

private def faults : IO Unit := do
  let a := populated 1
  let b := populated 2
  let c := populated 3
  let prior : Scope mix := ⟨controlProfile, .orchard, [a]⟩
  let tip : Scope mix := { prior with blocks := [a,b,c] }
  let some t := track prior 1 | throw (IO.userError "interior")
  let some mid := t.update [b] | throw (IO.userError "extension")
  let some next := mid.update [c] | throw (IO.userError "second extension")
  let some batch := t.update [b,c] | throw (IO.userError "batch")
  let some last := t.added [b,c] 5 | throw (IO.userError "added")
  let some quiet := next.update [occurrence 4 []] | throw (IO.userError "quiet")
  let bad := occurrence 3 [tx (bundle true [⟨32, word (2^255)⟩]) none]
  emit ([3, (t.update [b,bad]).isSome.toNat, (mid.update [bad]).isSome.toNat,
    (t.added [b,c] 6).isSome.toNat, quiet.scope.cut, (decide (quiet.witness = next.witness)).toNat,
    (recheck prior 1 t.witness).toNat, (recheck tip 1 next.witness).toNat, (recheck tip 1 t.witness).toNat] ++
    pathRow next.witness ++ pathRow batch.witness ++ pathRow last.witness)
  let p := next.witness.path
  let swapped := {p with siblings := [p.siblings[1]!, p.siblings[0]!] ++ p.siblings.drop 2}
  let short := {p with siblings := p.siblings.drop 1}
  let long := {p with siblings := p.siblings ++ [NoteTree.uncommitted]}
  let wrong := {p with index := 2}
  let eq := fun (q : NoteTree.Witness.Path NoteTree.Node) =>
    q.recomputeRoot (NoteTree.referenceMerge mix) 32 == some p.root
  let verify := fun q => recheck tip 1 { next.witness with path := q }
  let level := p.recomputeRoot (fun h => NoteTree.referenceMerge mix ((h + 1) % 32)) 32
  let reverse := p.recomputeRoot (fun h l r => NoteTree.referenceMerge mix h r l) 32
  let some other := track tip 2 | throw (IO.userError "equal cmx")
  emit (4 :: [eq p, verify p, eq swapped, verify swapped, eq short, verify short, eq long, verify long,
    eq wrong, verify wrong, level == some p.root, reverse == some p.root,
    recheck tip 1 {next.witness with event := other.witness.event},
    recheck tip 1 {next.witness with event := {next.witness.event with pool := .ironwood}},
    recheck tip 1 {next.witness with path := {p with leaf := NoteTree.uncommitted}},
    recheck tip 1 {next.witness with path := {p with root := NoteTree.uncommitted}}].map Bool.toNat)
  let join := fun l r => (recheckJoin tip.blocks l r).isSome
  let left : IntervalRequest := ⟨.orchard,0,1,41⟩
  emit (5 :: [join left ⟨.orchard,1,3,41⟩, join left ⟨.orchard,1,1,41⟩,
    join left ⟨.orchard,2,3,41⟩, join left ⟨.orchard,0,3,41⟩, join left ⟨.orchard,1,0,41⟩,
    join {left with a := 2} ⟨.orchard,1,3,41⟩, join left ⟨.orchard,1,4,41⟩,
    join left ⟨.ironwood,1,3,41⟩, join left ⟨.orchard,1,3,42⟩,
    join {left with key := 2} ⟨.orchard,1,3,2⟩, join {left with key := 1} ⟨.orchard,1,3,1⟩].map Bool.toNat)
  let fork := {tip with blocks := [a,b,occurrence 3 [tx (bundle false [⟨41,2⟩,⟨13,7⟩,⟨23,7⟩]) none]]}
  let sameRows := {tip with blocks := [a,b,{c with raw := ⟨#[92]⟩}]}
  let .absent common := tip.interval 0 2 41 | throw (IO.userError "shared")
  let .absent abandoned := tip.interval 0 3 41 | throw (IO.userError "suffix")
  let some new := track fork 6 | throw (IO.userError "fork")
  let some old := track tip 6 | throw (IO.userError "old")
  let some cut := fork.select 2 | throw (IO.userError "detach")
  let .present changed := fork.interval 0 3 41 | throw (IO.userError "different key set")
  emit (6 :: [new.witness.path.root == old.witness.path.root, recheck fork 6 new.witness,
    recheck fork 6 old.witness, (transport tip fork common).isSome, (transport tip fork abandoned).isSome,
    (transport tip sameRows abandoned).isSome, (transport tip {tip with pool := .ironwood} common).isSome,
    (transport tip {tip with profile := {controlProfile with profileId := "different"}} common).isSome,
    (track cut 6).isSome, (track cut 5).isSome, (fork.select 4).isSome].map Bool.toNat ++ eventRow changed.event)
  -- Coupled root-equation mutants: manufacture a padded position or an
  -- arbitrary path under a deliberately nonbinding interpretation.
  let exceptional : NoteTree.Sinsemilla := fun _ _ => none
  let source : Scope exceptional := ⟨controlProfile, .orchard, [a]⟩
  let expanded : Scope exceptional := { source with blocks := [a, occurrence 2 [tx (bundle false [⟨41,2⟩]) none]] }
  let some padded := track expanded 3 | throw (IO.userError "padding")
  let some real := track source 1 | throw (IO.userError "exception")
  let forged := {real.witness.path with siblings := List.replicate 32 NoteTree.uncommitted}
  let weaker := fun (q : NoteTree.Witness.Path NoteTree.Node) =>
    q.recomputeRoot (NoteTree.referenceMerge exceptional) 32 == some real.witness.path.root
  emit (7 :: [real.witness.path.root == NoteTree.exceptional, weaker real.witness.path,
    recheck source 1 real.witness, weaker padded.witness.path, (track source 3).isSome,
    recheck source 3 padded.witness, weaker forged, recheck source 1 {real.witness with path := forged}].map Bool.toNat)
  let start : Branch.Controller := ⟨⟨controlState, []⟩, 7⟩
  let some store := retain mix .ironwood 13 start | throw (IO.userError "genesis")
  let key := Observer.liveHandle store 0
  let detached := Branch.detach start []
  let some after := Observer.follow store [] detached | throw (IO.userError "detach genesis")
  let lost : Retained mix .ironwood 13 start := {store with checkpoints := []}
  emit (8 :: [(liveView store key).isSome, (liveView store {key with owner := 12}).isSome,
    (liveView store {key with originals := [⟨.empty, 0⟩]}).isSome, (liveView store {key with cut := 1}).isSome,
    (liveView lost key).isSome, (liveView after key).isSome, (liveView after (Observer.liveHandle after 0)).isSome,
    detached.failure.isNone].map Bool.toNat)

-- One trace line per actual compression on this small lineage. Trace the
-- interpretation, not a predicted cost or the shape of the data structure.
private def observed : NoteTree.Sinsemilla := fun domain bits =>
  let level := (bits.take 10).foldr (fun b n => b.toNat + 2*n) 0
  dbgTrace s!"merge:{level}" fun _ => mix domain bits

private def counts : IO Unit := do
  let a := populated 1
  let b := populated 2
  let scope : Scope observed := ⟨controlProfile, .orchard, [a]⟩
  IO.eprintln "track-3"
  let some old := track scope 1 | throw (IO.userError "counted position")
  IO.eprintln "append-3"
  let some refreshed := old.update [b] | throw (IO.userError "counted append")
  IO.eprintln "lookup"
  let v : View observed := ⟨refreshed.scope, refreshed.tree⟩
  let some last := v.atPosition 5 | throw (IO.userError "counted lookup")
  IO.eprintln "interval"
  let .present hit := (v.interval 0 2 22).result | throw (IO.userError "counted hit")
  IO.eprintln "rebuild-6"
  let some fresh := track v.scope 1 | throw (IO.userError "counted rebuild")
  IO.eprintln "equation"
  let result := last.witness.path.recomputeRoot (NoteTree.referenceMerge observed) 32
  emit ([9, (decide (fresh.witness = refreshed.witness)).toNat, hit.blockIndex] ++
    pathRow last.witness ++ (result.toList.map Fin.val))
  IO.eprintln "done"

-- Model only. The inputs below deliberately include impossible candidate
-- duplicates. Mutate the projected source itself, then execute both the
-- path/interval consumer and the independent ordered source queries.
private def lifecycle : IO Unit := do
  let first := populated 1
  let parent : Scope mix := ⟨controlProfile, .orchard, [first, occurrence 2 []]⟩
  let some anchor := parent.select 1 | throw (IO.userError "anchor")
  let some old := track anchor 1 | throw (IO.userError "old")
  let some equalX := track anchor 2 | throw (IO.userError "equal x")
  let some quiet := track parent 1 | throw (IO.userError "quiet cut")
  let foreign := { parent with pool := .ironwood }
  let some other := track foreign 0 | throw (IO.userError "foreign")
  let present := fun (s : Scope mix) a nf => match s.interval a s.cut nf with
    | .present hit => eventRow hit.event
    | .absent _ => []
    | .invalidBounds => [99]
  emit ([10, (decide (old.witness = quiet.witness)).toNat,
    (decide (Shared parent anchor 2)).toNat, (parent.select 3).isSome.toNat,
    (recheck anchor 1 old.witness).toNat, (recheck anchor 1 equalX.witness).toNat,
    (recheck anchor 1 other.witness).toNat] ++ present parent 0 11 ++
    [100] ++ present parent 1 11 ++ [100] ++ present foreign 0 11)
  for nf in [word 40, word 11, word 39] do
    let block := occurrence 3 [tx (bundle false [⟨37, 8⟩]) none,
      tx (bundle true [⟨39, 8⟩, ⟨nf, 7⟩]) none]
    let priorEvents := precedingCandidate .orchard 3 block.block 1 1
    let some fresh := old.added [occurrence 2 [], block] 2 | throw (IO.userError "new")
    let next : Scope mix := { parent with blocks := parent.blocks ++ [block] }
    emit ([11, nf.toNat, priorEvents.length] ++ priorEvents.flatMap eventRow ++
      [(!priorEvents.any (·.action.nullifier == nf)).toNat,
       (recheck next 5 fresh.witness).toNat, (recheck anchor 1 fresh.witness).toNat] ++
      present parent 0 nf ++ [100] ++ present parent 1 nf)

end Tests.ShieldedWitness

public def main : IO Unit := do
  Tests.ShieldedWitness.small
  Tests.ShieldedWitness.spans
  Tests.ShieldedWitness.full
  Tests.ShieldedWitness.faults
  Tests.ShieldedWitness.counts
  Tests.ShieldedWitness.lifecycle
