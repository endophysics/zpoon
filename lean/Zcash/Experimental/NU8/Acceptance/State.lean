module

public import Zcash.Experimental.NU8.Acceptance.Contract
public import Zcash.Experimental.NU8.Coins.Legacy
public import Zcash.Chain.Historical.BranchJournal

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Chain.Historical Zcash.Types
open Zcash.Validation.Historical (UtxoTable Utxo)

/-- The extra coordinates are compared in addition to *all* old coordinates.
The old table is a deterministic function of `entries`, so this test never
needs to rebuild it or compare two balanced-tree representations. -/
def ConsensusEq (a b : State) : Prop :=
  a.profile = b.profile ∧ a.height = b.height ∧ a.tip = b.tip ∧ a.chainWork = b.chainWork ∧
  a.headers = b.headers ∧ a.entries = b.entries ∧ Branch.SproutEq a.sprout b.sprout ∧
  Branch.NotePoolEq a.sapling b.sapling ∧ Branch.NotePoolEq a.orchard b.orchard ∧
  Branch.NotePoolEq a.ironwood b.ironwood ∧ a.history = b.history ∧
  a.transparentValueBalance = b.transparentValueBalance ∧ a.deferredValueBalance = b.deferredValueBalance ∧
  a.fdldf = b.fdldf ∧ a.nsmValueBalance = b.nsmValueBalance ∧ a.prefix.toList = b.prefix.toList

instance (a b : State) : Decidable (ConsensusEq a b) := by unfold ConsensusEq; infer_instance

theorem ConsensusEq.refl (s : State) : ConsensusEq s s := by
  simp [ConsensusEq, Branch.SproutEq, Branch.NotePoolEq]


/-- Only the transient index is erased. Physical output ordinals, creator
height, raw version, coinbase bit and the entire typed payload survive. -/
def retainCoin (c : Coins.Coin) : Coins.Coin := { c with creator := none }

def retainedEntries (t : Coins.Table) : List (OutPoint × Coins.Coin) :=
  t.toList.map fun (k,c) => (k,retainCoin c)


/-- Only the activation predecessor is lifted. This is a representation
conversion; the history theorem supplies ancestry, not the converter. -/
def embed (s : Zcash.Validation.Historical.State) : State :=
  ⟨s.profile,s.height,s.tip,s.chainWork,s.headers,Coins.legacyEntries s.utxos,s.sprout,
    s.sapling,s.orchard,s.ironwood,s.history,s.transparentValueBalance,s.deferredValueBalance,
    0,s.nsmValueBalance,s.prefix⟩

structure Embedding (old : Zcash.Validation.Historical.State) (s : State) : Prop where
  inherited : Branch.ConsensusEq s.asState old
  entries : ∀ k c, (k,c) ∈ s.entries ↔ ∃ u, old.utxos[k]? = some u ∧ Coins.embedLegacy u = c
  noPQ : ∀ e ∈ s.entries, e.2.payload.kind = .legacy
  lockbox : s.fdldf = 0
  reserve : s.reserve = old.logicalNsmValueBalance


end Zcash.Experimental.NU8.Acceptance
