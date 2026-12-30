module

public import Zcash.Experimental.NU8.Acceptance.Ancestry
public import Zcash.Experimental.NU8.Selection.Work
public import Zcash.Experimental.NU8.Acceptance.ConstructionProgress
public import Zcash.Chain.Historical.Ironwood.LocalOrigin

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Lifecycle

open Zcash.Types Zcash.Pools.Orchard Zcash.Chain.Historical Zcash.Validation.Historical UtxoProvenance
open ShieldedState (Bundle Events Site)
open ActionAuthorization (Pool)
open ShieldedHistory (poolState)
open Statement (encodeBase)

/-- The two Action trees are independent namespaces. Sapling is not an Action pool. -/
def statePool : Pool → ShieldedState.Pool
  | .orchard => .orchard
  | .ironwood => .ironwood

def notePool (pool : Pool) (s : Acceptance.State) : NotePoolState := (statePool pool).parent s.asState

@[simp] theorem notePool_embed (pool : Pool) (s : Zcash.Validation.Historical.State) :
    notePool pool (embed s) = poolState pool s := by cases pool <;> rfl

abbrev oldKeys (pool : Pool) (past : List CheckedHistory.AcceptedOccurrence) : List Hash32 :=
  (ShieldedHistory.events pool past).map (·.action.nullifier)

abbrev newKeys (pool : Pool) (e : Acceptance.Occurrence) := ShieldedState.Inventory.keys (statePool pool) e.events

def newCommitments (pool : Pool) (e : Acceptance.Occurrence) : List Hash32 :=
  (ShieldedState.commitments (statePool pool) e.events).map (·.field.value)

def commitmentSite (ordinal j : Nat) (effect : WireV5.Action.View) : Site :=
  ⟨ordinal, ShieldedState.fieldAt j effect.span.start 96 effect.cmx⟩

/-- Modern records are retained newest-first; the two tree/insertion streams
remain chronological across activation and MMR epoch changes. -/
def extend (read : Acceptance.Occurrence → List α) (old : List α) : List Acceptance.Occurrence → List α
  | [] => old
  | e :: xs => extend read old xs ++ read e

theorem extend_append (read : Acceptance.Occurrence → List α) (old : List α) (later earlier : List Acceptance.Occurrence) :
    extend read old (later ++ earlier) = extend read (extend read old earlier) later := by
  induction later with
  | nil => rfl
  | cons e tail ih => simp only [List.cons_append, extend, ih]

def keys (pool : Pool) (past : List CheckedHistory.AcceptedOccurrence) := extend (newKeys pool) (oldKeys pool past)

def commitments (pool : Pool) (past : List CheckedHistory.AcceptedOccurrence) :=
  extend (newCommitments pool) (ShieldedHistory.commitments pool past)

/-- All fresh entries are tied to the installed output, including the empty
case. This projection does not need the proof or signature witnesses. -/
theorem fresh_of_step {m q out build c w r a trees mmr}
    (step : Transition m q out build c w r a trees mmr) (pool : Pool) :
    SourceFreshEntries (notePool pool q.before).nullifiers (ShieldedState.Inventory.keys (statePool pool) w.effects.rows)
      (w.effects.fresh.get (statePool pool)) := by
  have inv := step.contextual.inventory
  cases pool with
  | orchard => exact inv.2.2.2.2.1
  | ironwood => exact inv.2.2.2.2.2

theorem installed_fresh {m q out build c w r a trees mmr}
    (step : Transition m q out build c w r a trees mmr) (pool : Pool) (key value : Hash32) :
    (notePool pool out).nullifiers[key]? = some value ↔
      (w.effects.fresh.get (statePool pool))[key]? = some value := by
  have writes := step.writes.pools.nullifiers (statePool pool) key value
  have fresh := ShieldedState.Inventory.fresh_lookup (fresh_of_step step pool) key value
  cases pool <;> exact writes.trans fresh.symm

/-- Exact, duplicate-free same-pool inventory of the actual connected trace. -/
theorem inventory {m past xs s} (pool : Pool) (h : Chain m (embed past.state) xs s)
    (base : ShieldedHistory.Inventory pool (Branch.occurrences past) past.state) :
    ShieldedInventory.Exact (notePool pool s).nullifiers (keys pool (Branch.occurrences past) xs) ∧
      (keys pool (Branch.occurrences past) xs).Nodup := by
  induction h with
  | origin =>
    change ShieldedInventory.Exact (notePool pool (embed past.state)).nullifiers (oldKeys pool (Branch.occurrences past)) ∧ _
    rw [notePool_embed]
    exact ⟨base.nullifiers, base.unique⟩
  | next _ step ih =>
    obtain ⟨after, distinct⟩ := ShieldedInventory.fresh_exact_nodup (fresh_of_step step pool) ih.1 ih.2
    exact ⟨fun key value => (installed_fresh step pool key value).trans (after key value), distinct⟩

def actionLeaves (l : Leaves) : Pool → List NoteTree.Node
  | .orchard => l.orchard
  | .ironwood => l.ironwood

private theorem represented_action {m s l} (h : Acceptance.Represents m s l) (pool : Pool) :
    NoteTreeValidation.TreeRepresents m.sinsemilla (actionLeaves l pool) (notePool pool s).current := by
  cases pool with
  | orchard => exact h.orchard
  | ironwood => exact h.ironwood

/-- The retained historical tree witnesses can be extended in-place in the
same representation. Missing historical leaves cannot be supplied by a modern frontier. -/
theorem represented {m past xs s l} (h : Chain m (embed past.state) xs s)
    (base : Acceptance.Represents m (embed past.state) l)
    (source : ∀ pool, (actionLeaves l pool).map encodeBase = ShieldedHistory.commitments pool (Branch.occurrences past)) :
    ∃ ys, Acceptance.Represents m s ys ∧
      ∀ pool, (actionLeaves ys pool).map encodeBase = commitments pool (Branch.occurrences past) xs := by
  induction h with
  | origin => exact ⟨l, base, source⟩
  | next _ step ih =>
    obtain ⟨ys, prior, encoded⟩ := ih
    refine ⟨_, step.extendsTrees ys prior, ?_⟩
    intro pool
    cases pool with
    | orchard =>
      change (ys.orchard ++ _).map encodeBase = commitments .orchard _ _ ++ newCommitments .orchard _
      exact List.map_append.trans (congrArg₂ List.append (encoded .orchard) step.contextual.orchardLeaves)
    | ironwood =>
      change (ys.ironwood ++ _).map encodeBase = commitments .ironwood _ _ ++ newCommitments .ironwood _
      exact List.map_append.trans (congrArg₂ List.append (encoded .ironwood) step.contextual.ironwood)

/-- Parent roots and complete ordered leaves use exactly the same tree. -/
theorem tree {m past xs s} (h : Chain m (embed past.state) xs s)
    (base : Fidelity m (embed past.state))
    (old : ∀ pool, CheckedTree m.sinsemilla pool (Branch.occurrences past) past.state) (pool : Pool) :
    ∃ leaves, leaves.map encodeBase = commitments pool (Branch.occurrences past) xs ∧
      NoteTreeValidation.TreeRepresents m.sinsemilla leaves (notePool pool s).current := by
  obtain ⟨l, rep⟩ := base
  obtain ⟨o, oSource, oRep⟩ := old .orchard
  obtain ⟨i, iSource, iRep⟩ := old .ironwood
  let init : Leaves := ⟨l.sapling,o,i⟩
  have exactInit : Acceptance.Represents m (embed past.state) init := ⟨rep.sapling,oRep,iRep,rep.mmr⟩
  obtain ⟨ys, all, encoded⟩ := represented h exactInit (by
    intro p
    cases p
    · exact oSource
    · exact iSource)
  exact ⟨_, encoded pool, represented_action all pool⟩

/-- The activation bridge is rooted in an accepted historical prefix, not
solely a well-formed cache. `recent` is the actual connected parent suffix. -/
structure Parent (m : Meaning) (past : Branch.Path) (recent : List Acceptance.Occurrence)
    (s : Acceptance.State) : Prop where
  fixed : FixedNoteHistory m.sha Zcash.Primitives.Blake2b256.Model.hash m.sinsemilla
    (Branch.occurrences past) past.state
  initial : NoteTreeValidation.InitialRootAgreement m.sinsemilla
  start : Fidelity m (embed past.state)
  chain : Chain m (embed past.state) recent s

theorem Parent.inventory {m past recent s} (parent : Parent m past recent s) (pool : Pool) :
    ShieldedInventory.Exact (notePool pool s).nullifiers (keys pool (Branch.occurrences past) recent) ∧
      (keys pool (Branch.occurrences past) recent).Nodup :=
  Lifecycle.inventory pool parent.chain (parent.fixed.mixed.shieldedInventories pool)

theorem Parent.tree {m past recent s} (parent : Parent m past recent s) (pool : Pool) :
    ∃ leaves, leaves.map encodeBase = commitments pool (Branch.occurrences past) recent ∧
      NoteTreeValidation.TreeRepresents m.sinsemilla leaves (notePool pool s).current :=
  Lifecycle.tree parent.chain parent.start (parent.fixed.checkedTrees parent.initial) pool

/-- A selected eligible *parent* cut. The modern list is newest-first;
historical selections carry the exact registration and history at their cut. -/
inductive AnchorSource (m : Meaning) (past : Branch.Path) (pool : Pool) (anchor : Hash32) :
    List Acceptance.Occurrence → List CheckedHistory.AcceptedOccurrence → List Acceptance.Occurrence → Prop where
  | initial {recent} (key : anchor = emptyOrchardState.current.root) : AnchorSource m past pool anchor recent [] []
  | historical {recent earlier original later state}
      (records : Branch.occurrences past = earlier ++ [original] ++ later)
      (registered : ShieldedHistory.registration pool past.state.profile.consensus original = some anchor)
      (trace : FixedNoteHistory m.sha Zcash.Primitives.Blake2b256.Model.hash m.sinsemilla (earlier ++ [original]) state)
      (root : anchor = (poolState pool state).current.root) :
      AnchorSource m past pool anchor recent (earlier ++ [original]) []
  | modern {recent newer original earlier}
      (records : recent = newer ++ original :: earlier)
      (trace : Chain m (embed past.state) (original :: earlier) original.child)
      (root : anchor = (notePool pool original.child).current.root) :
      AnchorSource m past pool anchor recent (Branch.occurrences past) (original :: earlier)
  | retained {recent k check mode keys}
      (cut : Zcash.Chain.Historical.Lifecycle.RetainedCut (Selection.primitives m)
        check mode keys past pool anchor k) :
      AnchorSource m past pool anchor recent ((Branch.occurrences past).take k) []

theorem AnchorSource.extend {m past pool anchor recent old suffix e}
    (cut : AnchorSource m past pool anchor recent old suffix) : AnchorSource m past pool anchor (e :: recent) old suffix := by
  cases cut with
  | initial key => exact .initial key
  | historical records registered trace root => exact .historical records registered trace root
  | retained cut => exact .retained cut
  | @modern newer original earlier records trace root =>
    exact .modern (newer := e :: newer) (congrArg (e :: ·) records) trace root

structure AnchorCut (m : Meaning) (past : Branch.Path) (recent : List Acceptance.Occurrence)
    (pool : Pool) (anchor : Hash32) (old : List CheckedHistory.AcceptedOccurrence)
    (suffix : List Acceptance.Occurrence) : Prop where
  source : AnchorSource m past pool anchor recent old suffix
  tree : ∃ leaves : List NoteTree.Node, leaves.map encodeBase = commitments pool old suffix ∧
    leaves.length ≤ NoteTree.capacity NoteTree.depth ∧
    encodeBase (NoteTree.interval (NoteTree.referenceMerge m.sinsemilla) NoteTree.uncommitted NoteTree.depth leaves) = anchor

private theorem tree_bound {merge leaves tree} (rep : NoteTreeValidation.TreeRepresents merge leaves tree) :
    leaves.length ≤ NoteTree.capacity NoteTree.depth := by
  obtain ⟨f, _, _, represented, _⟩ := rep
  rw [represented.length]
  exact f.count_le

/-- The selected historical cut need not be backed by native Action
receipts. Both realizations supply the same exact tree and anchor stream. -/
structure Prefix (m : Meaning) (past : Branch.Path) : Prop where
  tree : ∀ pool, CheckedTree m.sinsemilla pool (Branch.occurrences past) past.state
  inventory : ∀ pool, ShieldedHistory.Inventory pool (Branch.occurrences past) past.state
  anchor : ∀ pool key value, (poolState pool past.state).anchors[key]? = some value →
    value = key ∧ ∃ old, AnchorCut m past [] pool key old []

theorem Prefix.ofFixed {m past}
    (fixed : FixedNoteHistory m.sha Zcash.Primitives.Blake2b256.Model.hash m.sinsemilla
      (Branch.occurrences past) past.state)
    (initial : NoteTreeValidation.InitialRootAgreement m.sinsemilla) : Prefix m past := by
  refine ⟨fixed.checkedTrees initial,fixed.mixed.shieldedInventories,?_⟩
  intro pool key value lookup
  have hist := fixed.anchorTree initial pool lookup
  refine ⟨hist.1, ?_⟩
  rcases hist.2 with first | ⟨e, _, reg, pre, tail, state, records, trace, ⟨leaves, enc, rep⟩, root⟩
  · exact ⟨[], .initial first, [], rfl, Nat.zero_le _, initial.trans first.symm⟩
  · exact ⟨_, .historical records reg trace root, leaves, enc, tree_bound rep, rep.choose_spec.2.2.2.symm.trans root.symm⟩

theorem Prefix.ofRetained {m past check mode keys}
    (retained : Branch.RetainedProofs (Selection.primitives m) check mode keys past)
    (initial : NoteTreeValidation.InitialRootAgreement m.sinsemilla) : Prefix m past := by
  have checked := retained.modernTrees initial
  refine ⟨fun pool => (checked pool).1,fun pool => (checked pool).2,?_⟩
  intro pool key value lookup
  have same := (((checked pool).2.anchors key value).mp lookup).1
  subst value
  obtain ⟨k,cut⟩ := Zcash.Chain.Historical.Lifecycle.retained_parent_cut retained initial lookup
  exact ⟨rfl,_,.retained cut,cut.tree⟩

/-- An installation's parent may include receipt-free historical edges.
The modern trace and historical cut remain independently indexed. -/
structure BranchParent (m : Meaning) (past : Branch.Path) (recent : List Acceptance.Occurrence)
    (s : Acceptance.State) : Prop where
  historical : Prefix m past
  start : Fidelity m (embed past.state)
  chain : Chain m (embed past.state) recent s

theorem Parent.branch {m past recent s} (parent : Parent m past recent s) :
    BranchParent m past recent s := ⟨.ofFixed parent.fixed parent.initial,parent.start,parent.chain⟩

theorem BranchParent.inventory {m past recent s} (parent : BranchParent m past recent s) (pool : Pool) :
    ShieldedInventory.Exact (notePool pool s).nullifiers (keys pool (Branch.occurrences past) recent) ∧
      (keys pool (Branch.occurrences past) recent).Nodup :=
  Lifecycle.inventory pool parent.chain (parent.historical.inventory pool)

private theorem anchor_of_registered {m past xs s pool key value}
    (historical : Prefix m past) (start : Fidelity m (embed past.state))
    (chain : Chain m (embed past.state) xs s)
    (raw : registered (statePool pool) (embed past.state) key xs = some value) :
    value = key ∧ ∃ old suffix, AnchorCut m past xs pool key old suffix := by
  induction chain with
  | origin =>
    have onOld : (poolState pool past.state).anchors[key]? = some value := by
      change (notePool pool (embed past.state)).anchors[key]? = some value at raw
      simpa only [notePool_embed] using raw
    obtain ⟨same, old, cut⟩ := historical.anchor pool key value onOld
    exact ⟨same, old, [], cut⟩
  | @next prior q out build c w r a trees mmr trace step ih =>
    let e : Acceptance.Occurrence := ⟨q,c.prepared.proposal.rows,w.effects.rows,c.prepared.block,out⟩
    change (if (notePool pool e.child).current.root = key then some (notePool pool e.child).current.root
      else registered (statePool pool) (embed past.state) key prior) = some value at raw
    by_cases same : (notePool pool e.child).current.root = key
    · have h : Chain m (embed past.state) (e :: prior) e.child := .next trace step
      obtain ⟨leaves, enc, rep⟩ := Lifecycle.tree h start historical.tree pool
      exact ⟨(Option.some.inj (by simpa only [ite_eq_left same] using raw)).symm.trans same,
        _, _, .modern (newer := []) rfl h same.symm, leaves, enc, tree_bound rep,
        rep.choose_spec.2.2.2.symm.trans same⟩
    · obtain ⟨v, old, suffix, eligible, represented⟩ := ih (by rwa [ite_eq_right same] at raw)
      exact ⟨v, old, suffix, eligible.extend, represented⟩

theorem BranchParent.anchor {m past xs s pool key value} (parent : BranchParent m past xs s)
    (lookup : (notePool pool s).anchors[key]? = some value) :
    value = key ∧ ∃ old suffix, AnchorCut m past xs pool key old suffix :=
  anchor_of_registered parent.historical parent.start parent.chain
    ((parent.chain.pool_lookup (statePool pool) key).1.symm.trans lookup)

theorem Parent.anchor {m past xs s pool key value} (parent : Parent m past xs s)
    (lookup : (notePool pool s).anchors[key]? = some value) :
    value = key ∧ ∃ old suffix, AnchorCut m past xs pool key old suffix :=
  parent.branch.anchor lookup

end Zcash.Experimental.NU8.Acceptance.Lifecycle
