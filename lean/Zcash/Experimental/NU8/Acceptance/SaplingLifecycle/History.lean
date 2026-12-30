module

public import Zcash.Experimental.NU8.Acceptance.ProtocolPedersenHistory
public import Zcash.Chain.Historical.SaplingLifecycle.Origin
public import Zcash.Chain.Historical.BranchHistoryProofs
public import Zcash.Chain.Historical.SaplingLocalHistory

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingLifecycle

open Zcash.Types Zcash.Chain.Historical Zcash.Validation.Historical UtxoProvenance
open Zcash.Pools.Sapling.Statement (encodeBase decodeBase decodeBase_encodeBase)
open Zcash.Pools.Sapling.NoteTree (Node referenceRoot depth)
open Zcash.Primitives.Pedersen.Protocol (tree)
open CheckedHistory (AcceptedOccurrence)

/-- The general ancestry record projects away the authorization transcript.
The lifecycle history retains it from the same accepted transition, so a
matching block and child cannot substitute another plan or receipt list. -/
structure SuffixOccurrence extends Occurrence where
  plan : MixedShielded.Plan
  shielded : List MixedShielded.Evidence

def SuffixOccurrence.ofTransition (q : Scope) (c : Economics.Candidate) (w : Work) (r : Answers)
    (out : State) : SuffixOccurrence :=
  ⟨⟨q,c.prepared.proposal.rows,w.effects.rows,c.prepared.block,out⟩,w.plan,r.shielded⟩

inductive SuffixChain (m : Meaning) (start : State) : List SuffixOccurrence → State → Prop where
  | origin : SuffixChain m start [] start
  | next {prior q out build c w r a trees mmr} : SuffixChain m start prior q.before →
      Transition m q out build c w r a trees mmr →
      SuffixChain m start (SuffixOccurrence.ofTransition q c w r out :: prior) out

theorem SuffixChain.project {m start xs s} (h : SuffixChain m start xs s) :
    Chain m start (xs.map SuffixOccurrence.toOccurrence) s := by
  induction h with
  | origin => exact .origin
  | next _ step ih => exact .next ih step

/-- Retention is newest-first; the two Sapling streams and root registrations
are oldest-first. In particular neither stream is cut by an MMR reset. -/
def chronological (read : α → List β) (recent : List α) : List β :=
  recent.reverse.flatMap read

@[simp] theorem chronological_nil (read : α → List β) : chronological read [] = [] := rfl

@[simp] theorem chronological_cons (read : α → List β) (e : α) (recent : List α) :
    chronological read (e :: recent) = chronological read recent ++ read e := by
  simp [chronological, List.reverse_cons]

theorem chronological_append (read : α → List β) (newer earlier : List α) :
    chronological read (newer ++ earlier) = chronological read earlier ++ chronological read newer := by
  simp [chronological, List.reverse_append]

def commitmentsOf (e : SuffixOccurrence) : List Hash32 :=
  (ShieldedState.commitments .sapling e.events).map (·.field.value)

def keysOf (e : SuffixOccurrence) : List Hash32 := ShieldedState.Inventory.keys .sapling e.events

def rootsOf (e : SuffixOccurrence) : List Hash32 := [e.child.sapling.current.root]

def commitments (old : List AcceptedOccurrence) (recent : List SuffixOccurrence) : List Hash32 :=
  SaplingHistory.commitments old ++ chronological commitmentsOf recent

def keys (old : List AcceptedOccurrence) (recent : List SuffixOccurrence) : List Hash32 :=
  SaplingHistory.nullifiers old ++ chronological keysOf recent

def roots (profile : Zcash.Network.Historical.Profile) (old : List AcceptedOccurrence)
    (recent : List SuffixOccurrence) : List Hash32 :=
  SaplingHistory.anchorValues profile old ++ chronological rootsOf recent

@[simp] theorem commitments_cons (old : List AcceptedOccurrence) (e : SuffixOccurrence) (recent : List SuffixOccurrence) :
    commitments old (e :: recent) = commitments old recent ++ commitmentsOf e := by
  simp [commitments, List.append_assoc]

@[simp] theorem keys_cons (old : List AcceptedOccurrence) (e : SuffixOccurrence) (recent : List SuffixOccurrence) :
    keys old (e :: recent) = keys old recent ++ keysOf e := by
  simp [keys, List.append_assoc]

@[simp] theorem roots_cons (profile : Zcash.Network.Historical.Profile) (old : List AcceptedOccurrence)
    (e : SuffixOccurrence) (recent : List SuffixOccurrence) :
    roots profile old (e :: recent) = roots profile old recent ++ rootsOf e := by
  simp [roots, List.append_assoc]

/-- Either historical checker can supply the original chronological records
of this same activation parent. No proof receipts are reconstructed. -/
inductive HistoricalPrefix (m : Meaning) (blocks : List AcceptedOccurrence)
    (state : Zcash.Validation.Historical.State) : Prop where
  | native : FixedSaplingHistory m.sha Zcash.Primitives.Blake2b256.Model.hash tree blocks state →
      HistoricalPrefix m blocks state
  | localOnly {localKeys} : SaplingGroth16.LocalHistory m.sha Zcash.Primitives.Blake2b256.Model.hash
      tree localKeys blocks state → HistoricalPrefix m blocks state

namespace HistoricalPrefix

variable {m blocks state}

theorem maps (h : HistoricalPrefix m blocks state) : SaplingHistory.MapInventory blocks state := by
  cases h with
  | native trace => exact SaplingHistory.map_inventory trace.mixed.sourceShieldedHistory
  | localOnly trace => exact trace.mapInventory

theorem treeAt (h : HistoricalPrefix m blocks state) (initial : SaplingTreeValidation.InitialRootAgreement tree state.profile) :
    SaplingTreeAt tree blocks state := by
  cases h with
  | native trace => exact trace.tree initial
  | localOnly trace => exact trace.treeAt initial

theorem byteOrigin (h : HistoricalPrefix m blocks state) {n : Nat} {leaf : Node}
    (found : (SaplingHistory.commitments blocks)[n]? = some (encodeBase leaf)) :
    SaplingByteOrigin m.sha Zcash.Primitives.Blake2b256.Model.hash blocks n leaf := by
  cases h with
  | native trace => exact trace.byteOrigin found
  | localOnly trace => exact saplingByteOrigin_of_lookup (fun atBlock => trace.originalAt atBlock) found

theorem recordedTree (h : HistoricalPrefix m blocks state)
    (initial : SaplingTreeValidation.InitialRootAgreement tree state.profile) {n anchor}
    (registered : (SaplingHistory.anchorValues state.profile blocks)[n]? = some anchor) :
    ∃ cut, HistoricalPrefix m (blocks.take n) cut ∧ cut.profile = state.profile ∧ cut.height = n ∧
      cut.sapling.current.root = anchor ∧ SaplingTreeAt tree (blocks.take n) cut := by
  cases h with
  | native trace =>
    obtain ⟨cut, prior, profile, height, root, _, atTree⟩ := trace.recordedTree initial registered
    exact ⟨cut, .native prior, profile, height, root, atTree⟩
  | localOnly trace =>
    obtain ⟨cut, prior, profile, height, root, _, atTree⟩ := trace.recordedTree initial registered
    exact ⟨cut, .localOnly prior, profile, height, root, atTree⟩

end HistoricalPrefix

/-- The state installed by the connected parent history, not a purported
snapshot at the selected Spend's (possibly much older) anchor. -/
structure Parent (m : Meaning) (past : Branch.Path) (recent : List SuffixOccurrence) (s : State) : Prop where
  history : HistoricalPrefix m (Branch.occurrences past) past.state
  initial : SaplingTreeValidation.InitialRootAgreement tree past.state.profile
  start : Fidelity (ProtocolPedersen.meaning m) (embed past.state)
  chain : SuffixChain (ProtocolPedersen.meaning m) (embed past.state) recent s

theorem Parent.next {m past recent q s build c w r a trees mmr}
    (parent : Parent m past recent q.before)
    (step : Transition (ProtocolPedersen.meaning m) q s build c w r a trees mmr) :
    Parent m past (SuffixOccurrence.ofTransition q c w r s :: recent) s :=
  ⟨parent.history,parent.initial,parent.start,.next parent.chain step⟩

theorem stepFresh {m q s build c w r a trees mmr}
    (step : Transition m q s build c w r a trees mmr) :
    SourceFreshEntries q.before.sapling.nullifiers (ShieldedState.Inventory.keys .sapling w.effects.rows)
      w.effects.fresh.sapling := step.contextual.inventory.2.2.2.1

theorem stepKeys {m q s build c w r a trees mmr}
    (step : Transition m q s build c w r a trees mmr) (k v : Hash32) :
    s.sapling.nullifiers[k]? = some v ↔ w.effects.fresh.sapling[k]? = some v :=
  (step.writes.pools.nullifiers .sapling k v).trans
    (ShieldedState.Inventory.fresh_lookup (stepFresh step) k v).symm

theorem Parent.inventory {m past recent s} (parent : Parent m past recent s) :
    ShieldedInventory.Exact s.sapling.nullifiers (keys (Branch.occurrences past) recent) ∧
      (keys (Branch.occurrences past) recent).Nodup := by
  have base := parent.history.maps
  have trace := parent.chain
  clear parent
  induction trace with
  | origin =>
    change ShieldedInventory.Exact past.state.sapling.nullifiers (keys (Branch.occurrences past) []) ∧ _
    simpa [keys] using And.intro base.nullifiers base.unique
  | next _ step ih =>
    obtain ⟨after, distinct⟩ := ShieldedInventory.fresh_exact_nodup (stepFresh step) ih.1 ih.2
    rw [keys_cons]
    exact ⟨fun k v => (stepKeys step k v).trans (after k v), distinct⟩

private theorem representChain {m past xs s old}
    (trace : SuffixChain (ProtocolPedersen.meaning m) (embed past.state) xs s)
    (base : Represents (ProtocolPedersen.meaning m) (embed past.state) old)
    (ordered : old.sapling.map encodeBase = SaplingHistory.commitments (Branch.occurrences past)) :
    ∃ ys, Represents (ProtocolPedersen.meaning m) s ys ∧
      ys.sapling.map encodeBase = commitments (Branch.occurrences past) xs := by
  induction trace with
  | origin => exact ⟨old,base,by simpa [commitments] using ordered⟩
  | next _ step ih =>
    obtain ⟨ys, prior, encoded⟩ := ih
    refine ⟨ys.extend _,step.extendsTrees ys prior,?_⟩
    rw [commitments_cons]
    exact List.map_append.trans (congrArg₂ List.append encoded
      (ShieldedState.Trees.prepare_sources step.contextual.trees).1)

/-- Retain all the hypotheses required by the actual transition's tree
extension, but choose the Sapling leaves from the checked original history. -/
theorem Parent.represented {m past recent s} (parent : Parent m past recent s) :
    ∃ ys, Represents (ProtocolPedersen.meaning m) s ys ∧
      ys.sapling.map encodeBase = commitments (Branch.occurrences past) recent := by
  obtain ⟨start, h⟩ := parent.start
  obtain ⟨old, encoded, rep⟩ := parent.history.treeAt parent.initial
  exact representChain parent.chain (old := ⟨old,start.orchard,start.ironwood⟩)
    ⟨rep,h.orchard,h.ironwood,h.mmr⟩ encoded

theorem Parent.tree {m past recent s} (parent : Parent m past recent s) :
    ∃ leaves, leaves.map encodeBase = commitments (Branch.occurrences past) recent ∧
      SaplingTreeValidation.TreeRepresents tree leaves s.sapling.current := by
  obtain ⟨ys, h, encoded⟩ := parent.represented
  exact ⟨ys.sapling,encoded,h.sapling⟩

/-- Registration indices are cuts rather than hashes. Index zero of the
historical source is the prescribed initial root. A modern registration owns
its exact accepted child and precedes every edge in `newer`. -/
inductive AnchorSource (m : Meaning) (past : Branch.Path) (anchor : Hash32) :
    List SuffixOccurrence → List AcceptedOccurrence → List SuffixOccurrence → Prop where
  | historical {recent n cut}
      (registered : (SaplingHistory.anchorValues past.state.profile (Branch.occurrences past))[n]? = some anchor)
      (trace : HistoricalPrefix m ((Branch.occurrences past).take n) cut)
      (profile : cut.profile = past.state.profile) (height : cut.height = n)
      (root : cut.sapling.current.root = anchor) :
      AnchorSource m past anchor recent ((Branch.occurrences past).take n) []
  | modern {recent newer original earlier}
      (records : recent = newer ++ original :: earlier)
      (trace : SuffixChain (ProtocolPedersen.meaning m) (embed past.state) (original :: earlier) original.child)
      (root : original.child.sapling.current.root = anchor) :
      AnchorSource m past anchor recent (Branch.occurrences past) (original :: earlier)

theorem AnchorSource.extend {m past anchor recent old suffix e}
    (cut : AnchorSource m past anchor recent old suffix) : AnchorSource m past anchor (e :: recent) old suffix := by
  cases cut with
  | historical registered trace profile height root => exact .historical registered trace profile height root
  | @modern newer original earlier records trace root =>
    exact .modern (newer := e :: newer) (congrArg (e :: ·) records) trace root

structure AnchorCut (m : Meaning) (past : Branch.Path) (recent : List SuffixOccurrence)
    (anchor : Hash32) (old : List AcceptedOccurrence) (suffix : List SuffixOccurrence) : Prop where
  source : AnchorSource m past anchor recent old suffix
  tree : ∃ leaves : List Node, leaves.map encodeBase = commitments old suffix ∧
    leaves.length ≤ Zcash.Pools.Orchard.NoteTree.capacity depth ∧ encodeBase (referenceRoot tree leaves) = anchor

private theorem tree_bound {leaves current} (rep : SaplingTreeValidation.TreeRepresents tree leaves current) :
    leaves.length ≤ Zcash.Pools.Orchard.NoteTree.capacity depth := by
  obtain ⟨f, _, _, represented, _⟩ := rep
  rw [represented.length]
  exact f.count_le

private theorem tree_root {leaves current} (rep : SaplingTreeValidation.TreeRepresents tree leaves current) :
    encodeBase (referenceRoot tree leaves) = current.root := by
  obtain ⟨_,_,_,_,root⟩ := rep
  exact root.symm

/-- Explicit historical choice: repeated registered values do not identify
the same cut. -/
theorem Parent.historicalCut {m past recent s n anchor} (parent : Parent m past recent s)
    (registered : (SaplingHistory.anchorValues past.state.profile (Branch.occurrences past))[n]? = some anchor) :
    AnchorCut m past recent anchor ((Branch.occurrences past).take n) [] := by
  obtain ⟨cut, trace, profile, height, root, leaves, encoded, rep⟩ := parent.history.recordedTree parent.initial registered
  exact ⟨.historical registered trace profile height root,leaves,by simpa [commitments] using encoded,
    tree_bound rep,(tree_root rep).trans root⟩

theorem SuffixChain.drop {m start xs s e earlier} (trace : SuffixChain m start xs s) (n : Nat)
    (hit : xs.drop n = e :: earlier) : SuffixChain m start (e :: earlier) e.child := by
  induction trace generalizing n with
  | origin => simp at hit
  | @next prior q out build c w r a trees mmr trace step ih =>
    cases n with
    | zero =>
      have eq := List.cons.inj (show _ :: prior = e :: earlier from hit)
      obtain ⟨rfl,rfl⟩ := eq
      exact .next trace step
    | succ n => exact ih n hit

/-- Explicit modern choice on the retained suffix, independent of how many
other accepted registrations share that root. -/
theorem Parent.modernCut {m past recent s newer e earlier} (parent : Parent m past recent s)
    (records : recent = newer ++ e :: earlier) :
    AnchorCut m past recent e.child.sapling.current.root (Branch.occurrences past) (e :: earlier) := by
  have trace := SuffixChain.drop (e := e) (earlier := earlier) parent.chain newer.length (by simp [records])
  obtain ⟨leaves, enc, rep⟩ := (show Parent m past (e :: earlier) e.child from
    ⟨parent.history,parent.initial,parent.start,trace⟩).tree
  exact ⟨.modern records trace rfl,leaves,enc,tree_bound rep,tree_root rep⟩

/-- Choose a particular registration in the parent, not a purported tree
snapshot or a root assumed to identify a unique history. -/
inductive AnchorRegistration (past : Branch.Path) (recent : List SuffixOccurrence) (anchor : Hash32) :
    List AcceptedOccurrence → List SuffixOccurrence → Prop where
  | historical {n}
      (registered : (SaplingHistory.anchorValues past.state.profile (Branch.occurrences past))[n]? = some anchor) :
      AnchorRegistration past recent anchor ((Branch.occurrences past).take n) []
  | modern {newer e earlier}
      (records : recent = newer ++ e :: earlier) (root : e.child.sapling.current.root = anchor) :
      AnchorRegistration past recent anchor (Branch.occurrences past) (e :: earlier)

theorem AnchorCut.registration {m past recent anchor old suffix} (cut : AnchorCut m past recent anchor old suffix) :
    AnchorRegistration past recent anchor old suffix := by
  cases cut.source with
  | historical registered => exact .historical registered
  | modern records _ root => exact .modern records root

theorem Parent.anchorCut {m past recent s anchor old suffix} (parent : Parent m past recent s)
    (choice : AnchorRegistration past recent anchor old suffix) : AnchorCut m past recent anchor old suffix := by
  cases choice with
  | historical registered => exact parent.historicalCut registered
  | modern records root => exact root ▸ parent.modernCut records

private theorem anchors_at {m past xs s key value}
    (history : HistoricalPrefix m (Branch.occurrences past) past.state)
    (initial : SaplingTreeValidation.InitialRootAgreement tree past.state.profile)
    (start : Fidelity (ProtocolPedersen.meaning m) (embed past.state))
    (chain : SuffixChain (ProtocolPedersen.meaning m) (embed past.state) xs s)
    (raw : registered .sapling (embed past.state) key (xs.map SuffixOccurrence.toOccurrence) = some value) :
    value = key ∧ key ∈ roots past.state.profile (Branch.occurrences past) xs ∧
      ∃ old suffix, AnchorCut m past xs key old suffix := by
  induction chain with
  | origin =>
    have atAnchor : past.state.sapling.anchors[key]? = some value := raw
    obtain ⟨same, member⟩ := (history.maps.anchors key value).mp atAnchor
    obtain ⟨n, reg⟩ := List.getElem?_of_mem member
    exact ⟨same,by simpa [roots] using member,_,_,
      (show Parent m past [] (embed past.state) from ⟨history,initial,start,.origin⟩).historicalCut reg⟩
  | @next prior q out build c w r a trees mmr trace step ih =>
    let e := SuffixOccurrence.ofTransition q c w r out
    change (if e.child.sapling.current.root = key then some e.child.sapling.current.root
      else registered .sapling (embed past.state) key (prior.map SuffixOccurrence.toOccurrence)) = some value at raw
    by_cases same : e.child.sapling.current.root = key
    · have h : Parent m past (e :: prior) e.child := ⟨history,initial,start,.next trace step⟩
      exact ⟨(Option.some.inj (by simpa only [ite_eq_left same] using raw)).symm.trans same,
        by rw [roots_cons]; exact List.mem_append_right _ (List.mem_singleton.mpr same.symm),
        _,_,same ▸ h.modernCut (newer := []) (e := e) rfl⟩
    · obtain ⟨v, member, old, suffix, cut⟩ := ih (by rwa [ite_eq_right same] at raw)
      exact ⟨v,by rw [roots_cons]; exact List.mem_append_left _ member,old,suffix,cut.source.extend,cut.tree⟩

theorem Parent.anchorsExact {m past xs s} (parent : Parent m past xs s) :
    ShieldedInventory.Exact s.sapling.anchors (roots past.state.profile (Branch.occurrences past) xs) := by
  intro key value
  change (ShieldedState.Pool.sapling.parent s.asState).anchors[key]? = some value ↔ _
  rw [(parent.chain.project.pool_lookup .sapling key).1]
  have base := parent.history.maps.anchors
  have trace := parent.chain
  clear parent
  induction trace with
  | origin =>
    change past.state.sapling.anchors[key]? = some value ↔ _
    simpa [roots] using base key value
  | @next prior q out build c w r a trees mmr trace step ih =>
    let e := SuffixOccurrence.ofTransition q c w r out
    change (if e.child.sapling.current.root = key then some e.child.sapling.current.root
      else registered .sapling (embed past.state) key (prior.map SuffixOccurrence.toOccurrence)) = some value ↔
      value = key ∧ key ∈ roots past.state.profile (Branch.occurrences past) (e :: prior)
    rw [roots_cons, List.mem_append]
    by_cases same : e.child.sapling.current.root = key
    · simp [rootsOf,same,eq_comm]
    · have absent : key ∉ rootsOf e := fun mem => same (List.mem_singleton.mp mem).symm
      simpa only [ite_eq_right same, absent, or_false] using ih

theorem Parent.anchor {m past xs s key value} (parent : Parent m past xs s)
    (lookup : s.sapling.anchors[key]? = some value) :
    value = key ∧ key ∈ roots past.state.profile (Branch.occurrences past) xs ∧
      ∃ old suffix, AnchorCut m past xs key old suffix :=
  anchors_at parent.history parent.initial parent.start parent.chain
    ((parent.chain.project.pool_lookup .sapling key).1.symm.trans lookup)

end Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
