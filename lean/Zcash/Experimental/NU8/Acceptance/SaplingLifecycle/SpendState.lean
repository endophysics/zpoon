module

public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Origin
public import Zcash.Chain.Historical.SaplingLifecycle.Nullifier

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingLifecycle

open Zcash.Types Zcash.Chain.Historical Zcash.Validation.Historical UtxoProvenance
open Zcash.Transaction.V7.Shielded (Owned)
open Zcash.Transaction.Digest.V7 (Joined)
open Zcash.Pools.Sapling.Statement
open Zcash.Accounting.PoolEffects (Flow)
open ShieldedState (Bundle Events Site)

/-- The selected position indexes Spends, not Outputs or Actions. Every
preceding transaction, then the preceding Spends of this transaction, count. -/
def spendOffset (rows : List Events) (i j : Nat) : Nat :=
  (ShieldedState.Inventory.keys .sapling (rows.take i)).length + j

def nullifierSite (i j : Nat) (effect : Zcash.Pools.Sapling.WireV5.Spend.View) : Site :=
  ⟨i, ShieldedState.fieldAt j effect.span.start 32 effect.nullifier⟩

abbrev V7Sapling := Owned Zcash.Transaction.V7.Shielded.Sapling.View

private theorem modern_event {r : Coins.Resolved} {v : Joined} {digests} {owned : V7Sapling}
    (body : r.frame.body = .modern v digests) (bundle : v.shielded.sapling = some owned) :
    ∃ b, (ShieldedState.events r).sapling = some b ∧
      b.balance = owned.owner.balance ∧ b.anchor = owned.body.auth.anchor.map
        (fun a => (ShieldedState.anchorValue owned.owner.authCursor.bytes a,a)) ∧
      ShieldedState.SaplingReadback owned.body.effects.spends owned.body.effects.outputs b := by
  have read := (ShieldedState.events_readback r).2.2.2.2
  rw [body] at read
  have own := read.1
  rw [bundle] at own
  cases h : (ShieldedState.events r).sapling with
  | none => simp [ShieldedState.ModernSaplingReadback,h] at own
  | some b => exact ⟨b,rfl,by simpa only [ShieldedState.ModernSaplingReadback,h] using own⟩

/-- Exact current map immediately before the selected insertion; `prior`
here includes all modern edges before the candidate, even after MMR reset. -/
structure Insertion (before after : State) (prior : List Hash32) (rows : List Events)
    (position : Nat) (key : Hash32) : Prop where
  selected : (ShieldedState.Inventory.keys .sapling rows)[position]? = some key
  parentAbsent : before.sapling.nullifiers[key]? = none
  ordered : ∃ middle final : HashSet,
    SourceFreshEntries before.sapling.nullifiers ((ShieldedState.Inventory.keys .sapling rows).take position) middle ∧
    ShieldedInventory.Exact middle (prior ++ (ShieldedState.Inventory.keys .sapling rows).take position) ∧
    middle[key]? = none ∧ (middle.insert key key)[key]? = some key ∧
    SourceFreshEntries (middle.insert key key) ((ShieldedState.Inventory.keys .sapling rows).drop (position+1)) final ∧
    ∀ k v : Hash32, final[k]? = some v ↔ after.sapling.nullifiers[k]? = some v
  installed : after.sapling.nullifiers[key]? = some key

theorem Insertion.fresh {before after prior rows pos k}
    (h : Insertion before after prior rows pos k) :
    k ∉ prior ++ (ShieldedState.Inventory.keys .sapling rows).take pos := by
  obtain ⟨middle, _, _, inv, absent, _⟩ := h.ordered
  exact (inv.absent_iff k).mp absent

theorem insertion {m q child build c work replies a trees mmr past recent pos key}
    (step : Transition (ProtocolPedersen.meaning m) q child build c work replies a trees mmr)
    (parent : Parent m past recent q.before)
    (found : (ShieldedState.Inventory.keys .sapling work.effects.rows)[pos]? = some key) :
    Insertion q.before child (keys (Branch.occurrences past) recent) work.effects.rows pos key := by
  let ks := ShieldedState.Inventory.keys .sapling work.effects.rows
  obtain ⟨bound, read⟩ := List.getElem?_eq_some_iff.mp found
  have split : ks.take pos ++ key :: ks.drop (pos+1) = ks := by
    rw [← read, ← List.drop_eq_getElem_cons bound, List.take_append_drop]
  have all := stepFresh step
  change SourceFreshEntries _ ks _ at all
  have present := (ShieldedState.Inventory.fresh_lookup all key key).2 (.inl ⟨List.mem_of_getElem? found,rfl⟩)
  rw [← split] at all
  obtain ⟨middle, leading, absent, trailing⟩ := ShieldedState.Inventory.fresh_prefix all
  have inv := parent.inventory
  have exactPrior := (ShieldedInventory.fresh_exact_nodup leading inv.1 inv.2).1
  have priorAbsent := (inv.1.absent_iff key).mpr fun h =>
    ((exactPrior.absent_iff key).mp absent) (List.mem_append_left _ h)
  exact ⟨found,priorAbsent,
    ⟨middle,_,leading,exactPrior,absent,by simp,trailing,fun _ _ => (stepKeys step _ _).symm⟩,
    (stepKeys step key key).mpr present⟩

/-- The source-defined delta and checked accounting at the physical row.
Gross resources and per-pool checks do not disappear into a net total. -/
structure AccountingAt (before after : State) (c : Economics.Candidate) (rows : List Events)
    (i : Nat) (r : Coins.Resolved) (v : Zcash.Transaction.Digest.V7.Joined) (publicBalance : Int) : Prop where
  delta : publicBalance = Fees.delta v.envelope 2
  indexed : ∃ e, c.prepared.proposal.economics.rows[i]? = some e ∧ e.resolved = r ∧
    Coins.EconomicReadback before.profile.consensus r e.detail e.flows ∧
    SourceMoney before.profile.consensus (e.gross Flow.release) ∧
    SourceMoney before.profile.consensus (e.gross Flow.deposit) ∧
    ShieldedState.poolDelta .sapling e.flows.deltas = -publicBalance
  zip219 : Zip219.Permitted true (Fees.saplingFacts v.shielded)
  installed : after.sapling.valueBalance = before.sapling.valueBalance -
    (((rows.take i).map (·.balance .sapling)).sum + publicBalance +
      ((rows.drop (i+1)).map (·.balance .sapling)).sum)

private theorem rowChecks {co xs es} (h : Coins.EconomicRows co xs es) {i : Nat} {row}
    (found : xs[i]? = some row) :
    ∃ e, es[i]? = some e ∧ e.resolved = row ∧ Coins.EconomicReadback co row e.detail e.flows ∧
      SourceMoney co (e.gross Flow.release) ∧ SourceMoney co (e.gross Flow.deposit) := by
  induction h generalizing i with
  | nil => simp at found
  | @cons r rs x xs same read release deposit later ih =>
    cases i with
    | zero =>
      have eq : r = row := Option.some.inj found
      subst row
      exact ⟨x,rfl,same,read,release,deposit⟩
    | succ i => exact ih found

private theorem accounting {m q child build c work replies a trees mmr i row v digests owned bundle}
    (step : Transition m q child build c work replies a trees mmr)
    (atRow : c.prepared.proposal.rows[i]? = some row)
    (body : row.frame.body = .modern v digests) (atEvent : work.effects.rows[i]? = some (ShieldedState.events row))
    (atBundle : (ShieldedState.events row).sapling = some bundle) (balance : bundle.balance = owned) :
    AccountingAt q.before child c work.effects.rows i row v owned := by
  have assessed := step.contextual.assessed.2.2.1
  rw [step.sameRows] at assessed
  obtain ⟨e, atE, same, read, release, deposit⟩ := rowChecks assessed atRow
  have field : (ShieldedState.events row).balance .sapling = owned := by
    simp only [ShieldedState.Events.balance,ShieldedState.Events.bundle,atBundle,Option.map_some,Option.getD_some,balance]
  have delta := field.symm.trans (ShieldedState.modern_linked_balance body read).1
  have flow := ShieldedState.economic_balance read .sapling
  rw [field] at flow
  have zip := ShieldedState.economic_zip219 read
  rw [body] at zip
  refine ⟨delta,⟨e,atE,same,read,release,deposit,by omega⟩,zip,?_⟩
  obtain ⟨bound, readAt⟩ := List.getElem?_eq_some_iff.mp atEvent
  have split : work.effects.rows.take i ++ (ShieldedState.events row) :: work.effects.rows.drop (i+1) =
      work.effects.rows := by
    rw [← readAt, ← List.drop_eq_getElem_cons bound, List.take_append_drop]
  have installed := step.writes.pools.balances .sapling
  change child.sapling.valueBalance = q.before.sapling.valueBalance -
    (work.effects.rows.map (·.balance .sapling)).sum at installed
  rw [← split,List.map_append,List.map_cons,List.sum_append,List.sum_cons,field] at installed
  exact installed.trans (by omega)

/-- The original public Spend supplies the exact insertion and an eligible
parent cut. No proof meaning, hidden amount or authentication path is needed. -/
structure SpendStateAt (m : Meaning) (past : Branch.Path) (recent : List SuffixOccurrence) (q : Scope)
    (child : State) (c : Economics.Candidate) (work : Work) (i j : Nat)
    (r : Coins.Resolved) (v : Joined) (owned : V7Sapling)
    (effect : Zcash.Pools.Sapling.WireV5.Spend.View) (a : Zcash.Encoding.Fields.Span) : Prop where
  original : owned.body.effects.spends[j]? = some effect
  anchorSpan : owned.body.auth.anchor = some a
  atEvent : work.effects.rows[i]? = some (ShieldedState.events r)
  localSite : (ShieldedState.nullifiers .sapling [ShieldedState.events r])[j]? = some (nullifierSite i j effect)
  nullifier : (ShieldedState.nullifiers .sapling work.effects.rows)[spendOffset work.effects.rows i j]? =
    some (nullifierSite i j effect)
  cut : ∃ old suffix, AnchorCut m past recent (ShieldedState.anchorValue owned.owner.authCursor.bytes a) old suffix
  insert : Insertion q.before child (keys (Branch.occurrences past) recent) work.effects.rows
    (spendOffset work.effects.rows i j) effect.nullifier
  accounted : AccountingAt q.before child c work.effects.rows i r v owned.owner.balance

theorem spendStateAt {m q child build c work replies auth trees mmr past recent i j}
    {row : Coins.Resolved} {v : Joined} {digests} {owned : V7Sapling} {effect a}
    (parent : Parent m past recent q.before)
    (step : Transition (ProtocolPedersen.meaning m) q child build c work replies auth trees mmr)
    (atRow : c.prepared.proposal.rows[i]? = some row) (ord : row.frame.request.ordinal = i)
    (body : row.frame.body = .modern v digests) (bundle : v.shielded.sapling = some owned)
    (hit : owned.body.effects.spends[j]? = some effect) (anchor : owned.body.auth.anchor = some a) :
    SpendStateAt m past recent q child c work i j row v owned effect a := by
  obtain ⟨b,own,balance,anchorEq,read⟩ := modern_event body bundle
  have atEvent : work.effects.rows[i]? = some (ShieldedState.events row) := by
    rw [step.events,List.getElem?_map,atRow,Option.map_some]
  have atField := read.1.2 j effect hit
  have single : (ShieldedState.sites .sapling Bundle.nullifiers [ShieldedState.events row])[j]? =
      some (nullifierSite i j effect) := by
    simp [ShieldedState.sites,ShieldedState.Events.bundle,own,List.getElem?_map,atField,
      nullifierSite,(ShieldedState.events_readback row).1,ord]
  have nf := indexFlat (f := fun e => (ShieldedState.sites .sapling Bundle.nullifiers [e])) atEvent single
  have atSite : (ShieldedState.nullifiers .sapling work.effects.rows)[spendOffset work.effects.rows i j]? =
      some (nullifierSite i j effect) := by
    simpa only [spendOffset,ShieldedState.Inventory.keys,List.length_map,ShieldedState.nullifiers,
      ShieldedState.sites,List.flatMap_singleton] using nf
  have atKey : (ShieldedState.Inventory.keys .sapling work.effects.rows)[spendOffset work.effects.rows i j]? =
      some effect.nullifier := by
    rw [ShieldedState.Inventory.keys,List.getElem?_map,atSite]
    rfl
  have member : ShieldedState.anchorValue owned.owner.authCursor.bytes a ∈
      ShieldedState.anchors .sapling work.effects.rows := by
    exact List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? atEvent,
      by simp [ShieldedState.Events.bundle,own,anchorEq,anchor]⟩
  obtain ⟨value, known⟩ := step.contextual.inventory.1.2 _ member
  exact ⟨hit,anchor,atEvent,single,atSite,(parent.anchor known).2.2,insertion step parent atKey,
    accounting step atRow body atEvent own balance⟩

theorem SpendStateAt.positionUnique {m past recent q child c work i j r v owned effect a i' j' r' v' owned' effect' a'}
    (first : SpendStateAt m past recent q child c work i j r v owned effect a)
    (second : SpendStateAt m past recent q child c work i' j' r' v' owned' effect' a')
    (same : spendOffset work.effects.rows i j = spendOffset work.effects.rows i' j') : i = i' ∧ j = j' := by
  apply flatPositionUnique (f := fun e => ShieldedState.nullifiers .sapling [e])
    first.atEvent first.localSite second.atEvent second.localSite
  simpa only [spendOffset,ShieldedState.Inventory.keys,List.length_map,ShieldedState.nullifiers,
    ShieldedState.sites,List.flatMap_singleton] using same

/-- A zero Spend still has the same current insertion and public account as
any other Spend; this theorem does not assign it a creator. -/
theorem SpendStateAt.current {m past recent q child c work i j r v owned effect a}
    (selected : SpendStateAt m past recent q child c work i j r v owned effect a)
    {w : SpendWitness} (nf : effect.nullifier = (Concrete.derive w).nullifier) :
    (Concrete.derive w).nullifier ∉ keys (Branch.occurrences past) recent ++
      (ShieldedState.Inventory.keys .sapling work.effects.rows).take (spendOffset work.effects.rows i j) ∧
    child.sapling.nullifiers[(Concrete.derive w).nullifier]? = some (Concrete.derive w).nullifier := by
  rw [← nf]
  exact ⟨selected.insert.fresh,selected.insert.installed⟩

/-- The current insertion is indexed in the same full chronological stream
as each prior insertion. This index does not depend on the anchor cut. -/
theorem Insertion.global {prior before child rows} {pos : Nat} {key} (h : Insertion before child prior rows pos key) :
    (prior ++ ShieldedState.Inventory.keys .sapling rows)[prior.length + pos]? = some key := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact h.selected

theorem Parent.sameInsertion {m past recent s} {i j : Nat} {k} (parent : Parent m past recent s)
    (first : (keys (Branch.occurrences past) recent)[i]? = some k)
    (second : (keys (Branch.occurrences past) recent)[j]? = some k) : i = j :=
  (parent.inventory.2.getElem?_inj (List.getElem?_eq_some_iff.mp first).1).mp (first.trans second.symm)

/-- Deterministic equality of the actual nullifier preimages identifies the
same insertion only within this history, not across competing suffixes. -/
theorem Parent.samePreimageInsertion {m past recent s} {i j : Nat} {a b} (parent : Parent m past recent s)
    (first : (keys (Branch.occurrences past) recent)[i]? = some (Concrete.derive a).nullifier)
    (second : (keys (Branch.occurrences past) recent)[j]? = some (Concrete.derive b).nullifier)
    (eq : SaplingNullifier.preimage a = SaplingNullifier.preimage b) : i = j :=
  parent.sameInsertion first ((SaplingNullifier.repeatPreimage eq).symm ▸ second)

theorem Parent.sameNoteInsertion {m past recent s} {i j : Nat} {a b creator p} (parent : Parent m past recent s)
    (first : (keys (Branch.occurrences past) recent)[i]? = some (Concrete.derive a).nullifier)
    (second : (keys (Branch.occurrences past) recent)[j]? = some (Concrete.derive b).nullifier)
    (openA : SaplingOpening.Agrees creator a) (openB : SaplingOpening.Agrees creator b)
    (posA : a.path.position.toNat = p) (posB : b.path.position.toNat = p)
    (keys : SaplingNullifier.KeyConsistent a b) : i = j :=
  parent.samePreimageInsertion first second (SaplingNullifier.sameNotePreimage openA openB posA posB keys)

end Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
