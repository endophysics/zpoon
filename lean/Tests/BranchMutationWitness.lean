module

public import Tests.HistoricalGenesisFixtures
public import Zcash.Chain.Historical.BranchExec
meta import Tests.HistoricalGenesisFixtures
meta import Zcash.Chain.Historical.BranchExec

@[expose] public section

namespace Tests.BranchMutationWitness

open Zcash.Types Zcash.Validation.Historical Zcash.Upgrades.Historical
open Zcash.Chain.Historical.Branch
open Tests.HistoricalGenesisFixtures

/-! Supplied-state discrimination only: these are not accepted histories.
The expected booleans are held independently by the campaign. -/
def point : OutPoint := ⟨1, 0⟩
def coin : Utxo := ⟨point, ⟨5, ByteArray.mk #[0x51]⟩, 1, false, 1⟩
def withCoin : State := { controlState with utxos := controlState.utxos.insert point coin }
def pool : NotePoolState := { controlState.sapling with
  anchors := controlState.sapling.anchors.insert 7 7
  nullifiers := controlState.sapling.nullifiers.insert 8 8 }
def sprout : SproutState := { controlState.sprout with
  anchors := controlState.sprout.anchors.insert 7 ⟨7, ByteArray.mk #[1], 1⟩
  nullifiers := controlState.sprout.nullifiers.insert 8 8 }
def base : State := { withCoin with
  sprout := sprout
  sapling := pool
  orchard := pool
  ironwood := pool
  history := some ⟨1, 1, 1, 7, #[⟨0, ByteArray.mk #[1]⟩]⟩
  nsmValueBalance := 12
  deferredValueBalance := 13 }

def source : Input := ⟨ByteArray.mk #[1], 10⟩
def controller : Controller := ⟨⟨base, []⟩, 4⟩
def plan : Pending := ⟨4, base, source, []⟩
def oldPlan : Pending := ⟨3, base, source, []⟩

/- The following arbitrary DTO is deliberately only a supplied record. It is
not an accepted history and never enters the public controller's validator. -/
def fakeSha : Zcash.Primitives.Sha256.Interpretation := fun _ =>
  ⟨⟨Array.replicate 32 0⟩, by simp only [ByteArray.size, Array.size_replicate]⟩
def fakeBlake : Zcash.Primitives.Blake2b256.Interpretation := fun _ _ =>
  ⟨⟨Array.replicate 32 0⟩, by simp only [ByteArray.size, Array.size_replicate]⟩
def rawBlock : ByteArray :=
  ByteArray.mk (Array.replicate 140 0) ++ ByteArray.mk #[0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    5, 0, 0, 0x80, 0x0a, 0x27, 0xa7, 0x26, 0xb4, 0xd0, 0xd6, 0xc2,
    0x21, 0x43, 0x65, 0x87, 0x78, 0x56, 0x34, 0x12, 0, 0, 0, 0, 0]
def supplied (after : State) : Option MixedBlockValidation.Accepted :=
  match MixedBlockCommitments.decodeExact fakeSha fakeBlake ⟨rawBlock, 0, rawBlock.size⟩ with
  | .error _ => none
  | .ok commitments =>
    let prepared : Zcash.Validation.Historical.Prepared := {
      block := commitments.projection.block, before := base, era := .canopy,
      candidateUtxos := base.utxos, candidateSproutNullifiers := base.sprout.nullifiers,
      candidateSaplingNullifiers := base.sapling.nullifiers, scriptContexts := [],
      feeTotal := 0, deferredNetChange := 0, sproutDelta := 0, saplingDelta := 0,
      transparentDelta := 0, sproutCommitments := 0, saplingCommitments := 0, jobs := [] }
    let completion : Completion := {
      sigops := 0, sprout := base.sprout.current, sapling := base.sapling.current,
      trace := [], history := base.history, recovered := [] }
    some ⟨⟨⟨commitments, policy base.profile.consensus 1 .canopy, prepared⟩, none⟩,
      [], completion, after⟩

def child : State := { base with
  height := 1, headers := #[], nsmValueBalance := 7, «prefix» := ∅,
  sprout := { base.sprout with anchors := base.sprout.anchors.erase 7 },
  sapling := { base.sapling with active := true },
  orchard := { base.orchard with nullifiers := base.orchard.nullifiers.erase 8 } }
def grandchild : State := { child with height := 2 }

def undoChecks : List (String × Bool) :=
  match supplied child, supplied grandchild with
  | some accepted, some accepted2 =>
    let first : Edge := ⟨1, source, base, accepted⟩
    let second : Edge := ⟨2, source, child, accepted2⟩
    let path : Path := ⟨grandchild, [second, first]⟩
    let firstKey := handle 4 first
    let secondKey := handle 4 second
    let one := undo 4 ⟨child, [first]⟩ firstKey
    let restored := match one with
      | .ok p => p.state
      | .error _ => child
    [("undo-positive", match one with | .ok p => sameState p.state base | _ => false),
     ("undo-headers", restored.headers == base.headers),
     ("undo-sprout-anchor", restored.sprout.anchors.toList == base.sprout.anchors.toList),
     ("undo-nullifier", restored.orchard.nullifiers.toList == base.orchard.nullifiers.toList),
     ("undo-active", restored.sapling.active == base.sapling.active),
     ("undo-reserve", restored.nsmValueBalance == base.nsmValueBalance),
     ("undo-prefix", restored.prefix.toList == base.prefix.toList),
     ("undo-wrong-child", match undo 4 ⟨grandchild, [first]⟩ firstKey with | .error .record => true | _ => false),
     ("undo-wrong-generation", match undo 5 ⟨child, [first]⟩ firstKey with | .error .record => true | _ => false),
     ("rewind-positive", match rewind 4 path [secondKey, firstKey] with
       | .ok p => sameState p.state base && p.records.isEmpty | _ => false),
     ("rewind-reordered", match rewind 4 path [firstKey, secondKey] with | .error .record => true | _ => false)]
  | _, _ => [("supplied-decode-failed", false)]

def cases : List (String × Bool) := [
  ("positive", sameState base base),
  ("profile", !sameState base { base with profile := { base.profile with profileId := "other" } }),
  ("height", !sameState base { base with height := base.height + 1 }),
  ("tip", !sameState base { base with tip := 2 }),
  ("work", !sameState base { base with chainWork := base.chainWork + 1 }),
  ("headers", !sameState base { base with headers := #[] }),
  ("utxo-value", !sameState base { base with utxos := base.utxos.insert point { coin with originHeight := 2 } }),
  ("sprout-anchor-value", !sameState base { base with sprout := { base.sprout with
    anchors := base.sprout.anchors.insert 7 ⟨7, ByteArray.mk #[2], 1⟩ } }),
  ("sprout-nullifier", !sameState base { base with sprout := { base.sprout with
    nullifiers := base.sprout.nullifiers.erase 8 } }),
  ("sapling-anchor", !sameState base { base with sapling := { base.sapling with
    anchors := base.sapling.anchors.erase 7 } }),
  ("sapling-nullifier-value", !sameState base { base with sapling := { base.sapling with
    nullifiers := base.sapling.nullifiers.insert 8 9 } }),
  ("orchard-nullifier", !sameState base { base with orchard := { base.orchard with
    nullifiers := base.orchard.nullifiers.erase 8 } }),
  ("ironwood-nullifier", !sameState base { base with ironwood := { base.ironwood with
    nullifiers := base.ironwood.nullifiers.erase 8 } }),
  ("active", !sameState base { base with ironwood := { base.ironwood with active := true } }),
  ("frontier", !sameState base { base with sapling := { base.sapling with
    current := { base.sapling.current with frontier := ByteArray.mk #[1] } } }),
  ("history", !sameState base { base with history := some ⟨1, 1, 1, 7, #[⟨0, ByteArray.mk #[2]⟩]⟩ }),
  ("transparent-balance", !sameState base { base with transparentValueBalance := 1 }),
  ("pool-balance", !sameState base { base with orchard := { base.orchard with valueBalance := 1 } }),
  ("deferred", !sameState base { base with deferredValueBalance := 14 }),
  ("reserve", !sameState base { base with nsmValueBalance := 11 }),
  ("prefix", !sameState base { base with «prefix» := base.prefix.erase 0 }),
  ("current-positive", current controller plan 4 source),
  ("current-aba", !current controller oldPlan 3 source),
  ("current-token", !current controller plan 3 source),
  ("current-source", !current controller plan 4 ⟨ByteArray.mk #[2], 10⟩),
  ("current-parent", !current controller { plan with parent := controlState } 4 source),
  ("settle-failure", let out := settle controller 2 (.error ⟨.provider, 1, 5⟩)
    out.failure.isSome && out.progress == 1 && sameState out.published.active.state base &&
      out.published.generation > 5),
  ("settle-success", let out := settle controller 1 (.ok controller)
    out.failure.isNone && out.progress == 1 && sameState out.published.active.state base) ] ++ undoChecks

def main : IO Unit := do
  for (name, value) in cases do
    IO.println s!"{name}:{value}"

end Tests.BranchMutationWitness

public def main : IO Unit := Tests.BranchMutationWitness.main
