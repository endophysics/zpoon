module

import all Zcash.Experimental.NU8.Acceptance.LateState
import Zcash.Header.CompactProofs
import Zcash.Encoding.Words.Proofs
import all Zcash.Commitments.History.NodeSpec
import all Zcash.Commitments.History.FrontierExec

namespace Tests.NU8LateStateCases

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Experimental.NU8.Acceptance.LateState Zcash.Experimental.NU8.ShieldedState
open Zcash.Types Zcash.Pools Zcash.Validation.Historical
open Zcash.Primitives.Blake2b256

private def poolAt (p : NotePoolState) : NotePoolState :=
  {p with anchors := (∅ : HashSet).insert 7 7, nullifiers := ∅}

private def inventoryParent (s : Acceptance.State) : Acceptance.State :=
  {s with sapling := poolAt s.sapling, orchard := poolAt s.orchard, ironwood := poolAt s.ironwood}

private def bundle (anchor : Hash32) (fields : List Field := []) : Bundle :=
  ⟨0, some (anchor, ⟨0,32⟩), fields, []⟩

private def row (ordinal : Nat) (sapling orchard ironwood : Bundle) : Events :=
  ⟨ordinal, ⟨.empty,0,0⟩, 7, false, some sapling, some orchard, some ironwood⟩

private def anchoredRows (bad : Pool) : List Events :=
  [row 1 (bundle 7) (bundle 7) (bundle 7), row 2
    (bundle (if bad = .sapling then 8 else 7))
    (bundle (if bad = .orchard then 8 else 7))
    (bundle (if bad = .ironwood then 8 else 7))]

private theorem anchorKnown (s : Acceptance.State) (bad p : Pool) (ok : p ≠ bad) :
    Anchored (inventoryParent s) (anchoredRows bad) p := by
  cases p <;> cases bad <;> first | contradiction | exact ⟨rfl, by
    change ∀ key ∈ ([7,7] : List Hash32), ∃ value,
      ((∅ : HashSet).insert 7 7)[key]? = some value
    intro key mem
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at mem
    subst key
    exact ⟨7,rfl⟩⟩

private theorem anchorMissing (s : Acceptance.State) (bad : Pool) :
    ¬ Anchored (inventoryParent s) (anchoredRows bad) bad := by
  intro agreed
  cases bad <;> have missing := agreed.2 8 (by decide) <;>
    obtain ⟨value, found⟩ := missing <;>
    change (none : Option Hash32) = some value at found <;> contradiction

-- All three members of the anchored prefix are known. Substitute a single
-- absent root at the next occurrence, in the indicated pool only.
example (s : Acceptance.State) (p : Pool) :
    Inventory.check (inventoryParent s).asState (anchoredRows p) = .error (.anchor p) := by
  apply InventoryRefusal.check
  cases p with
  | sapling => exact .saplingAnchor (anchorMissing s _)
  | orchard => exact .orchardAnchor (anchorKnown s .orchard .sapling (by decide)) (anchorMissing s _)
  | ironwood =>
    exact .ironwoodAnchor (anchorKnown s .ironwood .sapling (by decide))
      (anchorKnown s .ironwood .orchard (by decide)) (anchorMissing s _)

private def duplicateRows (p : Pool) : List Events :=
  [1,2].map fun i =>
    let nf := fun pool => if p = pool then [⟨0,⟨i*32,i*32+32⟩,9⟩] else []
    row i (bundle 7 (nf .sapling)) (bundle 7 (nf .orchard)) (bundle 7 (nf .ironwood))

private theorem dupAnchored (s : Acceptance.State) (bad p : Pool) :
    Anchored (inventoryParent s) (duplicateRows bad) p := by
  cases p <;> cases bad <;> refine ⟨rfl, ?_⟩ <;>
    change ∀ key ∈ ([7,7] : List Hash32), ∃ value, ((∅ : HashSet).insert 7 7)[key]? = some value <;>
    intro key mem <;> simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at mem <;>
    subst key <;> exact ⟨7,rfl⟩

private theorem dupFresh (s : Acceptance.State) (bad p : Pool) (ok : p ≠ bad) :
    Fresh (inventoryParent s) (duplicateRows bad) p := by
  cases p <;> cases bad <;> first | contradiction | exact ⟨∅, .empty _⟩

private theorem duplicate (s : Acceptance.State) (bad : Pool) :
    ¬ Fresh (inventoryParent s) (duplicateRows bad) bad := by
  rintro ⟨out, fresh⟩
  have both : SourceFreshEntries (∅ : HashSet) [9,9] out := by cases bad <;> exact fresh
  cases both with
  | add _ rest =>
    cases rest with
    | add absent _ =>
      change (some 9 : Option Hash32) = none at absent
      contradiction

-- The two nullifiers have the same value at distinct source occurrences;
-- neither is already in the parent and all three anchor checks pass.
example (s : Acceptance.State) (p : Pool) :
    Inventory.check (inventoryParent s).asState (duplicateRows p) = .error (.duplicate p) := by
  apply InventoryRefusal.check
  cases p with
  | sapling => exact .saplingDuplicate (dupAnchored s _) (duplicate s _)
  | orchard =>
    exact .orchardDuplicate (dupAnchored s _) (dupFresh s .orchard .sapling (by decide)) (duplicate s _)
  | ironwood =>
    exact .ironwoodDuplicate (dupAnchored s _) (dupFresh s .ironwood .sapling (by decide))
      (dupFresh s .ironwood .orchard (by decide)) (duplicate s _)

private def goodField : Field := ⟨0,⟨100,132⟩,0⟩
private def badField : Field := ⟨1,⟨180,212⟩, BitVec.ofNat 256 (2^256 - 1)⟩
private def withCommitments (fields : List Field) : Bundle := {bundle 7 with commitments := fields}
private def saplingRows : List Events :=
  [row 2 (withCommitments [goodField,badField]) (bundle 7) (bundle 7)]

-- Field zero is accepted before the noncanonical base-field word in slot 1.
example {s : Acceptance.State} {fr}
    (parent : SaplingTreeValidation.checkParent s.profile s.sapling = .ok fr)
    (room : fr.count + 2 ≤ Orchard.NoteTree.capacity Sapling.NoteTree.depth) :
    Trees.prepare s.asState saplingRows = .error (.sapling (.commitmentEncoding 2 1)) := by
  apply TreeRefusal.check
  · refine .saplingEncoding parent room (site := ⟨2,badField⟩) ?_
    refine ⟨[⟨2,goodField⟩], [], rfl, ?_, rfl⟩
    intro site mem
    simp only [List.mem_singleton] at mem
    subst site
    exact ⟨0, rfl⟩
  · decide
  · decide

-- The same invalid second encoding is never decoded if the parent is
-- one position short of its physical capacity (two appends requested).
example {s : Acceptance.State} {fr}
    (parent : SaplingTreeValidation.checkParent s.profile s.sapling = .ok fr)
    (nearFull : fr.count + 1 = Orchard.NoteTree.capacity Sapling.NoteTree.depth) :
    Trees.prepare s.asState saplingRows = .error (.sapling .capacity) := by
  apply TreeRefusal.check
  · apply TreeRefusal.saplingCapacity parent
    change fr.count + 2 > Orchard.NoteTree.capacity Sapling.NoteTree.depth
    omega
  · decide
  · decide

private def actionSites : List Site := [⟨3,goodField⟩, ⟨3,badField⟩]

private theorem actionEncoding : BadField Orchard.Statement.decodeBase actionSites ⟨3,badField⟩ := by
  refine ⟨[⟨3,goodField⟩], [], rfl, ?_, rfl⟩
  intro site mem
  simp only [List.mem_singleton] at mem
  subst site
  exact ⟨0,rfl⟩

-- Both modern pool paths must preserve the failing transaction and Action
-- indices. The parent comparison and capacity are independent earlier gates.
example {pool parent fr} (checked : NoteTreeValidation.checkParent pool parent = .ok fr)
    (room : fr.count + 2 ≤ Orchard.NoteTree.capacity Orchard.NoteTree.depth) :
    Trees.prepareModern pool parent actionSites = .error (.modern (.commitmentEncoding pool 3 1)) := by
  exact (ModernRefusal.encoding (sites := actionSites) checked room actionEncoding).check

example {pool parent fr} (checked : NoteTreeValidation.checkParent pool parent = .ok fr)
    (nearFull : fr.count + 1 = Orchard.NoteTree.capacity Orchard.NoteTree.depth) :
    Trees.prepareModern pool parent actionSites = .error (.modern (.capacity pool)) := by
  apply ModernRefusal.check
  apply ModernRefusal.capacity checked
  change fr.count + 2 > Orchard.NoteTree.capacity Orchard.NoteTree.depth
  omega

private def bothActionRows : List Events :=
  [row 3 (bundle 7) (withCommitments [goodField,badField]) (withCommitments [goodField,badField])]

-- The same invalid commitment in both pools cannot move the reported
-- failure past the Orchard side of the combined preparer.
example {s : Acceptance.State} {sap orc}
    (sapling : SaplingTreeValidation.checkParent s.profile s.sapling = .ok sap)
    (orchard : NoteTreeValidation.checkParent .orchard s.orchard = .ok orc)
    (sapRoom : sap.count ≤ Orchard.NoteTree.capacity Sapling.NoteTree.depth)
    (orcRoom : orc.count + 2 ≤ Orchard.NoteTree.capacity Orchard.NoteTree.depth) :
    Trees.prepare s.asState bothActionRows = .error (.modern (.commitmentEncoding .orchard 3 1)) := by
  apply TreeRefusal.check
  · have sapBound : sap.count + (commitments .sapling bothActionRows).length ≤
        Orchard.NoteTree.capacity Sapling.NoteTree.depth := sapRoom
    have orcBad : ModernRefusal .orchard s.orchard (commitments .orchard bothActionRows)
        (.modern (.commitmentEncoding .orchard 3 1)) :=
      .encoding (sites := actionSites) orchard orcRoom actionEncoding
    exact .action sapling sapBound (leaves := []) rfl (.inl orcBad)
  · decide
  · decide

private def ironwoodRows : List Events :=
  [row 3 (bundle 7) (bundle 7) (withCommitments [goodField,badField])]

-- The ordered combined preparer finishes its Sapling and Orchard branches
-- before exposing the bad Ironwood commitment. Neither preceding branch
-- asks for a compressor or assumes the combined preparation result.
example {s : Acceptance.State} {sap orc iron}
    (sapling : SaplingTreeValidation.checkParent s.profile s.sapling = .ok sap)
    (orchard : NoteTreeValidation.checkParent .orchard s.orchard = .ok orc)
    (ironwood : NoteTreeValidation.checkParent .ironwood s.ironwood = .ok iron)
    (sapRoom : sap.count ≤ Orchard.NoteTree.capacity Sapling.NoteTree.depth)
    (orcRoom : orc.count ≤ Orchard.NoteTree.capacity Orchard.NoteTree.depth)
    (ironRoom : iron.count + 2 ≤ Orchard.NoteTree.capacity Orchard.NoteTree.depth) :
    Trees.prepare s.asState ironwoodRows = .error (.modern (.commitmentEncoding .ironwood 3 1)) := by
  have ready : Trees.prepareModern .orchard s.orchard [] = .ok ⟨.orchard, s.orchard.current,orc,[]⟩ := by
    simp [Trees.prepareModern, orchard, Nat.not_lt_of_ge orcRoom, Except.mapError, bind,
      Except.bind, pure, Except.pure]
  apply TreeRefusal.check
  · have sapBound : sap.count + (commitments .sapling ironwoodRows).length ≤
        Orchard.NoteTree.capacity Sapling.NoteTree.depth := sapRoom
    have ironBad : ModernRefusal .ironwood s.ironwood (commitments .ironwood ironwoodRows)
        (.modern (.commitmentEncoding .ironwood 3 1)) :=
      .encoding (sites := actionSites) ironwood ironRoom actionEncoding
    exact .action sapling sapBound (leaves := []) rfl (.inr ⟨⟨_,ready⟩, ironBad⟩)
  · decide
  · decide

open Zcash.Commitments.History

private def different (x : Hash32) : Hash32 := if x = 0 then 1 else 0

private theorem different_ne (x : Hash32) : different x ≠ x := by
  unfold different
  split
  · rename_i h
    subst x
    decide
  · rename_i h
    exact Ne.symm h

-- A wrong parent is reported before the deliberately absent epoch; with
-- the original parent restored, zero epoch precedes either commitment.
example {ctx : Block.Context} {b : Block.Result} (mode : ctx.mode = .historyAuthorization) :
    Block.check Model.hash {ctx with cut.parentId := .empty, epoch := 0} b = .error .parent := by
  let changed := {ctx with cut.parentId := ByteArray.empty, epoch := 0}
  have bad : Mismatch changed b .parent := by
    apply Mismatch.parent
    intro same
    have width := congrArg ByteArray.size same
    simp [changed] at width
  exact bad.check mode

example {ctx : Block.Context} {b : Block.Result} (mode : ctx.mode = .historyAuthorization)
    (parent : b.view.header.parentHash.toWireBytes = ctx.cut.parentId) :
    Block.check Model.hash {ctx with epoch := 0} b = .error .branch :=
  (Mismatch.epoch (ctx := {ctx with epoch := 0}) parent (.inl rfl)).check mode

-- Change only the Merkle root. The current context still selects the same
-- history-authorization mode, parent and branch for the original transaction roster.
example {ctx : Block.Context} {b : Block.Result} (mode : ctx.mode = .historyAuthorization)
    (parent : b.view.header.parentHash.toWireBytes = ctx.cut.parentId) (epoch : ctx.epoch ≠ 0)
    (branches : ∀ t ∈ b.view.transactions, Block.matchesEpoch ctx.epoch t = true) :
    Block.check Model.hash ctx {b with view.header.merkleRoot := different b.transactionTree.root} =
      .error .merkle := by
  let changed := {b with view.header.merkleRoot := different b.transactionTree.root}
  have bad : Mismatch ctx changed .merkle := .merkle parent epoch branches (different_ne _)
  exact bad.check mode

private def setCommitment (b : Block.Result) (digest : Hash32) : Block.Result :=
  {b with view.header.commitment := digest}

-- A changed combined commitment is selected only after the parent, branch,
-- and transaction Merkle tree match. It must not be rejected as a leaf/cache defect.
example {ctx : Block.Context} {b : Block.Result} (mode : ctx.mode = .historyAuthorization)
    (parent : b.view.header.parentHash.toWireBytes = ctx.cut.parentId) (epoch : ctx.epoch ≠ 0)
    (branches : ∀ t ∈ b.view.transactions, Block.matchesEpoch ctx.epoch t = true)
    (merkle : b.view.header.merkleRoot = b.transactionTree.root) :
    Block.check Model.hash ctx (setCommitment b (different
      (Zcash.Commitments.HistoryAuthorization.combine Model.hash ctx.history b.authorizationRoot))) =
      .error .commitment := by
  have changed (digest : Hash32)
      (bad : digest ≠ Zcash.Commitments.HistoryAuthorization.combine Model.hash ctx.history b.authorizationRoot) :
      Block.check Model.hash ctx (setCommitment b digest) = .error .commitment :=
    Mismatch.check (.commitment parent epoch branches merkle bad) mode
  exact changed _ (different_ne _)

example {q c w trees start old parent ctx}
    (window : WindowAt q.before start old parent)
    (selected : ctx = headerContext q.before c.prepared.block parent)
    (mode : ctx.mode = .historyAuthorization)
    (link : c.prepared.block.view.header.parentHash.toWireBytes = ctx.cut.parentId)
    (epoch : ctx.epoch ≠ 0)
    (branches : ∀ t ∈ c.prepared.block.view.transactions, Block.matchesEpoch ctx.epoch t = true)
    (merkle : c.prepared.block.view.header.merkleRoot = c.prepared.block.transactionTree.root)
    (changed : c.prepared.block.view.header.commitment = different
      (Zcash.Commitments.HistoryAuthorization.combine Model.hash ctx.history c.prepared.block.authorizationRoot)) :
    historyFor q c w trees = .error (.rejected (.history (.commitment .commitment))) := by
  subst ctx
  apply HistoryRefusal.check
  refine .header window mode (.commitment link epoch branches merkle ?_)
  rw [changed]
  exact different_ne _

-- At the history component boundary, zero compact bits have no work witness.
-- Header/association/range gates pass independently; this does not assert
-- that the earlier worker proof-of-work check accepts zero nBits.
example {q c w trees start old parent checked}
    (window : WindowAt q.before start old parent)
    (prior : Block.HeaderMatch Model.hash (headerContext q.before c.prepared.block parent) c.prepared.block checked)
    (assoc : History.associated c.prepared.block.rows w.effects.rows = true)
    (capacity : cacheCapacity (q.before.height + 1 - start + 1) = true)
    (bits : c.prepared.block.view.header.nBits = 0) :
    historyFor q c w trees = .error (.rejected (.history (.leaf .outOfRange))) := by
  apply HistoryRefusal.check
  refine .leaf window prior assoc capacity ?_
  rintro ⟨node,leaf⟩
  have work := (Zcash.Header.Compact.workFor_eq_some_iff _ _).mpr leaf.work
  change Zcash.Header.Compact.workFor c.prepared.block.view.header.nBits.toNat = some node.work at work
  rw [bits] at work
  change (none : Option Nat) = some node.work at work
  contradiction

-- A predecessor cache carries its own epoch. A foreign branch is diagnosed
-- after preparation and before hashing, as an operating association error.
example {q c w trees p}
    (prior : History.prepare q.before c.prepared.block w.effects.rows (historyRoots q w trees) = .ok p)
    (wrongEpoch : p.parent.branchId ≠ p.old.epoch.branch.toNat) :
    historyFor q c w trees = .error (.operation .association ("parent history cache: " ++ reprStr Error.branch)) := by
  apply HistoryRefusal.check
  refine .parentCache prior ?_
  simpa [History.parentPlan, History.importCache, wrongEpoch, Plan.ofExcept, bind, Plan.bind] using
    (CacheStop.fail : CacheStop (Plan.fail Error.branch : Plan Frontier) Error.branch)

private def countedLeaf (height count : Nat) : Node :=
  sourceLeafFields ⟨0,0,0x2100ffff,height,⟨0,count⟩,some ⟨0,0⟩,some ⟨0,0⟩⟩ 1

private def largePeak := countedLeaf 600 Zcash.Encoding.Fields.maxCompactSize64
private def onePeak : Frontier := ⟨1,1,[⟨⟨0,0,0⟩,largePeak⟩]⟩

private def countedCarry : HashCall :=
  ⟨History.epoch, .carry, 0, 2, sourceBytes .v3 largePeak ++ sourceBytes .v3 (countedLeaf 601 1)⟩

-- The two original child nodes fit their serialization individually. The
-- old cache's supplied Sapling counter is at the wire ceiling. Appending a
-- new active leaf first hashes a carry, then fails on the exact summed count.
-- This is a supplied-cache control, not a claim about a faithful ancestry.
private theorem countedChildStop {s : Acceptance.State} {p : History.Prepared}
    (notReset : p.start ≠ s.height + 1) (leaf : p.leaf = countedLeaf 601 1) :
    CacheStop (History.childPlan s p onePeak) (.node .outOfRange) := by
  have room : cacheCapacity 2 = true := by
    unfold cacheCapacity
    apply decide_eq_true
    unfold persistentNodes
    omega
  have reached : History.childPlan s p onePeak =
      .hash countedCarry (fun _ => .fail (.node .outOfRange)) := by
    simp only [History.childPlan, notReset, leaf, appendPlan, onePeak, room,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> rfl
  rw [reached]
  exact .hash .fail

example {q c w trees p}
    (prior : History.prepare q.before c.prepared.block w.effects.rows (historyRoots q w trees) = .ok p)
    (retained : (History.parentPlan q.before p).eval Model.hash = .ok onePeak)
    (notReset : p.start ≠ q.before.height + 1) (leaf : p.leaf = countedLeaf 601 1) :
    historyFor q c w trees = .error (.operation .association
      ("child history construction: " ++ reprStr (.node .outOfRange : Zcash.Commitments.History.Error))) :=
  (HistoryRefusal.childCache prior retained (countedChildStop notReset leaf)).check

end Tests.NU8LateStateCases
