module

import Zcash.Runtime.NU8Prefix
import Zcash.Experimental.NU8.Acceptance.Ready
import Zcash.Runtime.WireV7.Transport
meta import Zcash.Runtime.NU8Prefix
meta import Zcash.Experimental.NU8.Acceptance.Ready
meta import Zcash.Runtime.WireV7.Transport

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Runtime.NU8Prefix Zcash.Commitments.History
open Zcash.Validation.Historical.CheckedHistory
open Zcash.Validation.Historical (TreeState)
open Zcash.Experimental.NU8.ShieldedState (assemble)
open Zcash.Runtime.WireV7.Transport
open Lean

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

-- Relocated History.prepare: the sole semantic change is replacing parent.root
-- with the activation-reset child MMR root before checking the header commitment.
private def prematurePrepare (s : State) (b : Block.Result) (rows : List ShieldedState.Events)
    (roots : PoolRoots) (childRoot : Zcash.Types.Hash32) : Except Failure History.Prepared := do
  let some start := s.profile.consensus.activations.nu8
    | throw (.unsupported "NU8 activation is not configured")
  if start = 0 || s.height + 1 < start then
    throw (.unsupported "outside configured NU8 history interval")
  let some old := History.parentWindow s start
    | throw (.unsupported "missing predecessor history window")
  let some parent := s.history
    | throw (.context .pending)
  let resetRoot := if start = s.height + 1 then childRoot else parent.root
  let ctx := Policy.selectedContext (s.deployment none) b.view.cursor b.view.header resetRoot
  let _ ← (Block.check Zcash.Primitives.Blake2b256.Model.hash ctx.block b).mapError
    (fun cause => Failure.rejected (.history (.commitment cause)))
  if !History.associated b.rows rows then throw (.operation .association "history event occurrences")
  if !cacheCapacity (s.height + 1 - start + 1) then
    throw (.quota {resource := .checkerBudget})
  let leaf ← (makeLeaf .v3 (History.fields s b rows roots)).mapError
    (fun cause => Failure.rejected (.history (.leaf cause)))
  return ⟨start, old, parent, leaf⟩

-- Relocated Acceptance.historyFor. Only the installed-root expression is
-- replaced with the retained predecessor roots; no comparison callback.
private def staleHistoryFor (q : Scope) (c : Economics.Candidate) (w : Work) (_trees : TreesAt) :
    Except Failure MMR :=
  History.construct q.before c.prepared.block w.effects.rows
    (ShieldedState.roots q.before.pools)

public def main (args : List String) : IO Unit := do
  let [profile, init, advance, sha, blake, native, block, v5fixture, h601] := args
    | throw (IO.userError "expected profile init advance sha blake native h600.raw v5-fixture.json h601.json")
  let replay ← replay ⟨profile, init, advance, sha, blake, native⟩ (legacyH600 := true)
  let before := embed replay.controller.active.state
  require (before.height == 599) "expected genuine H599"
  let raw ← IO.FS.readBinFile block
  let q := scope before 1 ⟨raw, 1795826167⟩
  let .ok candidate := Economics.staged (Digest.send Digest.sha) q
    | throw (IO.userError "H600 economics preparation failed")
  let b := candidate.prepared.block
  let .ok header := Header.prepare q b
    | throw (IO.userError "H600 header preparation failed")
  let .ok effects := Acceptance.effects before candidate.prepared
    | throw (IO.userError "H600 effects preparation failed")
  let .ok plan := MixedShielded.prepare candidate.prepared
    | throw (IO.userError "H600 shielded schedule failed")
  let work : Work := ⟨header, effects, plan⟩
  -- H601's previously observed real Ironwood tree is a supplied stage fixture,
  -- not an assertion that it is the H600 child or authenticated ancestry.
  let observed ← IO.ofExcept (Json.parse (← IO.FS.readFile h601))
  let historical ← IO.ofExcept (observed.getObjVal? "observed" >>= (·.getObjVal? "historical"))
  let modern ← IO.ofExcept (historical.getObjVal? "modern" >>= (·.getObjVal? "pools"))
  let iron ← IO.ofExcept (modern.getObjVal? "ironwood")
  let rootText ← IO.ofExcept (iron.getObjValAs? String "root")
  require (rootText == "18f97d65e52b37b37885beeef351917b76f5bb9709e532de7779fa348aaad71b")
    "foreign H601 Ironwood root"
  let some root := Zcash.Types.Hash32.ofDisplayHex rootText
    | throw (IO.userError "invalid H601 Ironwood root")
  let frontier ← IO.ofExcept (decodeHex (← IO.ofExcept (iron.getObjValAs? String "frontier")))
  let count ← IO.ofExcept (iron.getObjValAs? Nat "leafCount")
  require (count == 10 && root != before.ironwood.current.root) "non-separating H601 tree"
  let nextIronwood : TreeState := ⟨root, frontier, count⟩
  let nextTrees : TreesAt := ⟨before.sapling.current, before.orchard.current, nextIronwood⟩
  let staleTrees : TreesAt := ⟨before.sapling.current, before.orchard.current, before.ironwood.current⟩
  let .ok correct := historyFor q candidate work nextTrees
    | throw (IO.userError "actual historyFor failed")
  -- Exact semantic diff: assembled installed roots -> predecessor pool roots.
  let .ok wrong := staleHistoryFor q candidate work nextTrees
    | throw (IO.userError "stale-cut historyFor failed")
  let .ok activationChild := historyFor q candidate work staleTrees
    | throw (IO.userError "activation historyFor failed")
  let .ok installedLeaf := History.prepare before b effects.rows
      (assemble before.asState effects nextTrees).historyRoots
    | throw (IO.userError "installed leaf preparation failed")
  require (installedLeaf.leaf.ironwood.any (fun pool => pool.firstRoot == nextIronwood.root))
    "history leaf does not carry the installed Ironwood root"
  require (decide (correct.root ≠ wrong.root)) "stale and installed historyFor roots failed to separate"
  require (effects.inputs.sapling.leaves.isEmpty && effects.inputs.orchard.leaves.isEmpty &&
    effects.inputs.ironwood.leaves.isEmpty) "H600 unexpectedly changes note trees"
  let some parent := before.history | throw (IO.userError "missing genuine parent")
  require (decide (activationChild.root ≠ parent.root)) "reset child root matched parent root"
  match prematurePrepare before b effects.rows (assemble before.asState effects staleTrees).historyRoots activationChild.root with
  | .error (.rejected (.history (.commitment .commitment))) => pure ()
  | _ => throw (IO.userError "premature reset did not fail parent commitment check")
  let funding : Fees.Funding := ⟨before.cut, 100, [(0, 7), (1, 11)]⟩
  let .some settled := Fees.settleBy before.profile.consensus before.balances funding
    (fun (_ : Unit) => Zcash.Accounting.PoolEffects.Deltas.zero) []
    | throw (IO.userError "funding settlement failed")
  require (decide (settled.deferred = before.balances.deferred + 7 ∧
    settled.fdldf = before.balances.fdldf + 11)) "funding credits omitted or misdirected"
  let omitted := {funding with deposits := [(0, 7)]}
  let .some wrongFunding := Fees.settleBy before.profile.consensus before.balances omitted
    (fun (_ : Unit) => Zcash.Accounting.PoolEffects.Deltas.zero) []
    | throw (IO.userError "omitted-funding fixture did not settle")
  require (decide (wrongFunding.fdldf ≠ before.balances.fdldf + 11))
    "omitted credit was not detected"
  let fixture ← IO.ofExcept (Json.parse (← IO.FS.readFile v5fixture))
  let bytes ← IO.ofExcept (decodeHex (← IO.ofExcept (fixture.getObjVal? "legacyBytes")))
  let cursor : Zcash.Encoding.Fields.Cursor := ⟨bytes, 0, bytes.size⟩
  let .ok v5 := Zcash.Transaction.V5.decodeExact cursor
    | throw (IO.userError "V5 fixture decoding failed")
  let occurrence : Coins.Occurrence := ⟨0,cursor,.all⟩
  let .ok frame := Coins.readFrame ⟨v5.branchId.toNat,17,200000⟩ occurrence
    | throw (IO.userError "V5 fixture frame failed")
  let .ok (.old row) := MixedShielded.old 0 ⟨frame,[]⟩ (.v5 v5)
    | throw (IO.userError "V5 fixture row failed")
  let inventory := fun (p : MixedShielded.Plan) =>
    (MixedShielded.jobs p).filterMap fun (job : MixedShielded.Job) =>
      match job with
      | .old r pool => some (r.ordinal,pool)
      | .modern _ => none
  let withRow := {plan with rows := [.old row]}
  let omittedRow := {plan with rows := []}
  let expected := [(0, MixedShielded.OldPool.sapling), (0, MixedShielded.OldPool.orchard)]
  require (decide (inventory withRow = expected)) "V5 Sapling/Orchard inventory disagrees with frozen fixture"
  require (decide (inventory omittedRow ≠ expected)) "omitted V5 occurrence escaped frozen inventory"
  IO.println "H599/H600: historyFor separates supplied H601 tree from stale cut without comparator (not an H600 reachable-child claim); premature-reset prepare uses H600 child root; settlement detects omitted FDLDF; V5 row inventory omission detected"
