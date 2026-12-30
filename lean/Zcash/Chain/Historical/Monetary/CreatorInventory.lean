module

public import Zcash.Chain.Historical.Monetary.OpeningMatch
public import Zcash.Chain.Historical.Monetary.Ledger

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open CheckedHistory (AcceptedOccurrence)
open Zcash.Pools.Orchard.Statement (Primitives AuxiliaryInputs)
open Zcash.Pools.Sapling.Statement (OutputWitness)
open UtxoProvenance

/-- The selected prefix, in actual branch order, and the batches from its one
witness family. No creator slots or position ownership are supplied here. -/
inductive CreatorInventory (h : Branch.Interpreters) (p : Primitives) (base : Branch.Path)
    (notes : List Note) (witnesses authority : Occurrence → InitialWitness) : Branch.Path → Inventory → Type where
  | initial : InitialCut p h.pedersen h.sinsemilla (Branch.occurrences base) base.state notes witnesses →
      (∀ n ∈ notes, authority n.occurrence = witnesses n.occurrence) →
      CreatorInventory h p base notes witnesses authority base (Inventory.initial notes)
  | next {parent current issued source result origins}
      (prior : CreatorInventory h p base notes witnesses authority parent current)
      (family : BlockOpenings ⟨issued, source, parent.state, result⟩ Pallas.group p h.blake)
      (projection : MixedBlockProjection.Source h.sha h.blake ⟨source.raw, 0, source.raw.size⟩
        result.commitments.projection)
      (installed : Installation ⟨issued, source, parent.state, result⟩)
      (counts : ∀ pool : ShieldedPool, pool.leafCount parent.state = (pool.commitments (Branch.occurrences parent)).length) :
      CreatorInventory h p base notes witnesses authority
        ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩
        (current.advance (openedBatch ⟨issued, source, parent.state, result⟩ family.rows origins))

variable {h : Branch.Interpreters} {p : Primitives} {base parent : Branch.Path}
  {notes : List Note} {witnesses authority : Occurrence → InitialWitness} {current : Inventory}

/-- Only records added by this opening history have a selected modern
opening. A pre-cut lookup cannot select anything from a sibling branch. -/
def CreatorInventory.openingAt : {path : Branch.Path} → {live : Inventory} →
    CreatorInventory h p base notes witnesses authority path live → Nat →
    Option ((edge : Branch.Edge) × BlockOpenings edge Pallas.group p h.blake)
  | _, _, .initial .., _ => none
  | _, _, .next (parent := path) prior family _ _ _, i =>
    if i = path.records.length then some ⟨_, family⟩ else prior.openingAt i

theorem CreatorInventory.initialOpening (history : CreatorInventory h p base notes witnesses authority parent current)
    {n : Note} (member : n ∈ notes) : n ∈ current.creations ∧ CreationAt (Branch.occurrences base) n ∧
      InitialOpening p n (authority n.occurrence) := by
  induction history with
  | initial cut fixed => exact ⟨member, cut.created n member, (fixed n member).symm ▸ (cut.opened n member).1⟩
  | next _ _ _ _ _ ih => exact ⟨List.mem_append_left _ ih.1, ih.2⟩

/-- The immutable item obtained by reading a post-cut block index. Its batch
is a prefix component, not a set of independently supplied creator hits. -/
structure SelectedCreator (h : Branch.Interpreters) (p : Primitives)
    (parent : Branch.Path) (current : Inventory) (idx : Nat) (e : Branch.Edge) where
  family : BlockOpenings e Pallas.group p h.blake
  projection : MixedBlockProjection.Source h.sha h.blake ⟨e.source.raw, 0, e.source.raw.size⟩ e.result.commitments.projection
  installed : Installation e
  counts : ∀ pool : ShieldedPool, pool.leafCount e.before = (pool.commitments ((Branch.occurrences parent).take idx)).length
  creations : ∀ n ∈ (openedBatch e family.rows (fun _ _ => none)).creations, n ∈ current.creations

private theorem occurrences_next {parent : Branch.Path} {issued source result} :
    Branch.occurrences ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩ =
      Branch.occurrences parent ++ [Branch.occurrence ⟨issued, source, parent.state, result⟩] := by
  simp [Branch.occurrences]

theorem CreatorInventory.read (history : CreatorInventory h p base notes witnesses authority parent current)
    {i : Nat} {e : Branch.Edge} (postCut : base.records.length ≤ i)
    (found : parent.records.reverse[i]? = some e) :
    ∃ selected : SelectedCreator h p parent current i e, history.openingAt i = some ⟨e, selected.family⟩ := by
  induction history with
  | initial _ _ =>
    have bound := (List.getElem?_eq_some_iff.mp found).1
    rw [List.length_reverse] at bound
    omega
  | @next parent current issued source result origins _ family projection installed counts ih =>
    let last : Branch.Edge := ⟨issued, source, parent.state, result⟩
    have hit : (parent.records.reverse ++ [last])[i]? = some e := by simpa [last] using found
    by_cases earlier : i < parent.records.reverse.length
    · rw [List.getElem?_append_left earlier] at hit
      obtain ⟨old, once⟩ := ih hit
      refine ⟨⟨old.family, old.projection, old.installed, ?_, fun n mem => List.mem_append_left _ (old.creations n mem)⟩, ?_⟩
      · intro pool
        rw [occurrences_next, List.take_append_of_le_length (by simpa [Branch.occurrences] using Nat.le_of_lt earlier)]
        exact old.counts pool
      · have ne : i ≠ parent.records.length := by simpa using Nat.ne_of_lt earlier
        simpa [CreatorInventory.openingAt, ne] using once
    · have eq : i = parent.records.length := by
        have bound := (List.getElem?_eq_some_iff.mp hit).1
        simp only [List.length_append, List.length_reverse, List.length_singleton] at bound
        rw [List.length_reverse] at earlier
        omega
      subst i
      have same : last = e := by
        simpa [List.getElem?_append_right, last] using hit
      subst e
      refine ⟨⟨family, projection, installed, ?_, fun n mem => List.mem_append_right _ mem⟩, ?_⟩
      · intro pool
        have len : (Branch.occurrences parent).length = parent.records.length := by simp [Branch.occurrences]
        rw [occurrences_next, ← len, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact counts pool
      · simp [CreatorInventory.openingAt, last]

theorem CreatorInventory.basePrefix (history : CreatorInventory h p base notes witnesses authority parent current) :
    Branch.occurrences base <+: Branch.occurrences parent := by
  induction history with
  | initial => exact List.prefix_rfl
  | next _ _ _ _ _ ih => rw [occurrences_next]; exact ih.trans (List.prefix_append _ _)

/-- Equal commitment encodings do not determine a creator. Position in a
single original stream does, regardless of the note's value. -/
theorem CreationAt.sameSite {blocks : List AcceptedOccurrence} {a b : Note}
    (first : CreationAt blocks a) (second : CreationAt blocks b)
    (pool : a.occurrence.pool = b.occurrence.pool) (pos : a.occurrence.position = b.occurrence.position) :
    a.occurrence = b.occurrence ∧ a.commitment = b.commitment := by
  have wire : a.commitment = b.commitment := by
    have hit := first.atCommitment
    rw [pool, pos, second.atCommitment] at hit
    exact (Option.some.inj hit).symm
  obtain ⟨early, block, late, i, hs, creator, atPos, item⟩ := first
  obtain ⟨prior, other, rest, j, hs', creator', atPos', item'⟩ := second
  have len : early.length = prior.length := by
    have ahead {early prior : List AcceptedOccurrence} {block other : AcceptedOccurrence} {late rest : List AcceptedOccurrence}
        {pool : ShieldedPool} (split : early ++ block :: late = prior ++ other :: rest)
        (small : early.length < prior.length) :
        (pool.commitments early).length + (pool.commitments [block]).length ≤ (pool.commitments prior).length := by
      have left : (early ++ block :: late).take (early.length + 1) = early ++ [block] := by
        rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        rfl
      have right : (prior ++ other :: rest).take (early.length + 1) = prior.take (early.length + 1) :=
        List.take_append_of_le_length (Nat.succ_le_of_lt small)
      have take := (congrArg (List.take (early.length + 1)) split)
      rw [left, right] at take
      have length := congrArg (fun xs => (pool.commitments xs).length) take
      rw [ShieldedPool.commitments_append, List.length_append] at length
      have splitPrior := List.take_append_drop (early.length + 1) prior
      have size := congrArg (fun xs => (pool.commitments xs).length) splitPrior
      rw [ShieldedPool.commitments_append, List.length_append] at size
      omega
    have smallI := (List.getElem?_eq_some_iff.mp item).1
    have smallJ := (List.getElem?_eq_some_iff.mp item').1
    rw [pool] at atPos smallI
    rcases Nat.lt_trichotomy early.length prior.length with ha | ha | ha
    · have bound := ahead (hs.symm.trans hs') ha (pool := b.occurrence.pool)
      omega
    · exact ha
    · have bound := ahead (hs'.symm.trans hs) ha (pool := b.occurrence.pool)
      omega
  have sameBlock : block = other := by
    have eq := congrArg (fun xs : List AcceptedOccurrence => xs[early.length]?) (hs.symm.trans hs')
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, len,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at eq
    exact Option.some.inj eq
  refine ⟨?_, wire⟩
  have sameCreator := creator.trans ((congrArg (·.block.hash) sameBlock).trans creator'.symm)
  rcases a with ⟨⟨pa, ba, ia⟩, _, _⟩
  rcases b with ⟨⟨pb, bb, ib⟩, _, _⟩
  cases pool; cases pos; cases sameCreator
  rfl

end Zcash.Chain.Historical.Monetary
