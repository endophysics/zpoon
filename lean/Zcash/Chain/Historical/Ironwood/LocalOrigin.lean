module

public import Zcash.Chain.Historical.Ironwood.LocalTrees
public import Zcash.Chain.Historical.Lifecycle.Origin
import all Zcash.Chain.Historical.Lifecycle.Structural

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood

private theorem suffix_records {base fresh tip} (suffix : Suffix base fresh tip) :
    tip.records = fresh.reverse ++ base.records := by
  induction suffix with
  | here => rfl
  | next _ ih => simp [ih]

theorem Suffix.prefix {base fresh tip} (suffix : Suffix base fresh tip) :
    (occurrences tip).take base.records.length = occurrences base := by
  rw [occurrences, suffix_records suffix, List.reverse_append, List.reverse_reverse, List.map_append]
  exact List.take_left' (by simp)

private theorem nativePrefix {h : Interpreters} {path k} (history : Certified h path)
    (within : k ≤ path.records.length) :
    ∃ base edges, Suffix base edges path ∧ Certified h base ∧ base.records.length = k ∧
      base.state.profile = path.state.profile := by
  induction history with
  | genesis initialized =>
    exact ⟨_, [], .here, .genesis initialized, (Nat.eq_zero_of_le_zero within).symm, rfl⟩
  | @step parent issued src result prior seen ih =>
    by_cases same : k = (⟨issued, src, parent.state, result⟩ :: parent.records).length
    · exact ⟨_, [], .here, .step prior seen, same.symm, rfl⟩
    · have lt : k ≤ parent.records.length := by simp only [List.length_cons] at within same; omega
      obtain ⟨base, edges, suffix, accepted, count, profile⟩ := ih lt
      exact ⟨base, _, suffix.next, accepted, count, profile.trans (journal_of_source seen.source).profile_preserved.symm⟩

/-- The selected cut is a real prefix of the active records, retaining its
own accepted state and deployment even when the cut falls in the local suffix. -/
theorem RetainedProofs.prefix {h check mode keys path k} (history : RetainedProofs h check mode keys path)
    (within : k ≤ path.records.length) :
    ∃ base edges, Suffix base edges path ∧ RetainedProofs h check mode keys base ∧ base.records.length = k ∧
      base.state.profile = path.state.profile := by
  induction history with
  | common native =>
    obtain ⟨base, edges, suffix, accepted, count, profile⟩ := nativePrefix native within
    exact ⟨base, edges, suffix, .common accepted, count, profile⟩
  | @step parent issued src result prior seen ih =>
    by_cases same : k = (⟨issued, src, parent.state, result⟩ :: parent.records).length
    · exact ⟨_, [], .here, .step prior seen, same.symm, rfl⟩
    · have lt : k ≤ parent.records.length := by simp only [List.length_cons] at within same; omega
      obtain ⟨base, edges, suffix, accepted, count, profile⟩ := ih lt
      obtain ⟨out, eq, done⟩ := seen
      cases eq
      obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := done.source.transition
      have next := effects.1.trans (congrArg State.profile done.source.preparation.binding.1)
      exact ⟨base, _, suffix.next, accepted, count, profile.trans next.symm⟩

/-- An edge is owned by a particular retained predecessor, with the original
completion evidence: native only in the common prefix, or selected local. -/
def RetainedOwner (h : Interpreters) (check : Zcash.Primitives.Ironwood.Input → LocalAuthorization.Verdict)
    (mode : ProofMode) (keys : Option SaplingGroth16.Keys) (path : Path) (edge : Edge) : Prop :=
  ∃ prior suffix, prior.state = edge.before ∧
    Suffix ⟨edge.after, edge :: prior.records⟩ suffix path ∧
    ((Certified h prior ∧ Observed h.sha h.blake h.sinsemilla h.pedersen edge) ∨
      (RetainedProofs h check mode keys prior ∧ LocalProofObserved h check mode keys edge))

private theorem nativeOwner {h : Interpreters} {check mode keys path edge} (history : Certified h path)
    (member : edge ∈ path.records) : RetainedOwner h check mode keys path edge := by
  induction history with
  | genesis _ => contradiction
  | step prior seen ih =>
    rcases List.mem_cons.mp member with rfl | earlier
    · exact ⟨_, [], rfl, .here, .inl ⟨prior, seen⟩⟩
    · obtain ⟨base, _, before, later, origin⟩ := ih earlier
      exact ⟨base, _, before, later.next, origin⟩

theorem RetainedProofs.owner {h check mode keys path edge} (history : RetainedProofs h check mode keys path)
    (member : edge ∈ path.records) : RetainedOwner h check mode keys path edge := by
  induction history with
  | common native => exact nativeOwner native member
  | step prior seen ih =>
    rcases List.mem_cons.mp member with rfl | earlier
    · exact ⟨_, [], rfl, .here, .inr ⟨prior, seen⟩⟩
    · obtain ⟨base, _, before, later, origin⟩ := ih earlier
      exact ⟨base, _, before, later.next, origin⟩

end Zcash.Chain.Historical.Branch

namespace Zcash.Chain.Historical.Lifecycle

open Zcash.Types Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood Zcash.Validation.Historical.UtxoProvenance
open Zcash.Validation.Historical.ShieldedInventory
open Zcash.Pools.Orchard.NoteTree
open Zcash.Pools.Orchard.Statement
open ShieldedHistory Branch
open ActionAuthorization (Pool)

variable {h : Interpreters} {check : Zcash.Primitives.Ironwood.Input → LocalAuthorization.Verdict}
  {mode : ProofMode} {keys : Option SaplingGroth16.Keys} {parent : Path} {pool : Pool} {anchor : Hash32} {k : Nat}

private theorem retained_root (history : RetainedProofs h check mode keys parent) :
    (poolState pool parent.state).current.root = ((occurrences parent).getLast?.map
      (fun occurrence => poolRoot pool occurrence.roots)).getD emptyOrchardState.current.root := by
  cases history with
  | common native => exact cut_root native.note pool
  | step _ _ => cases pool <;> simp [occurrences, occurrence, Edge.after, poolState, poolRoot, CheckedHistory.PoolRoots.ofState]

/-- A root served from the exact selected prefix. Both the accepted history
and the checked tree describe the cut's real installed state. -/
structure RetainedCut (h : Interpreters) (check : Zcash.Primitives.Ironwood.Input → LocalAuthorization.Verdict)
    (mode : ProofMode) (keys : Option SaplingGroth16.Keys) (parent : Path) (pool : Pool) (anchor : Hash32) (k : Nat) : Prop where
  eligible : AnchorPolicy parent pool anchor k
  accepted : ∃ base edges, Suffix base edges parent ∧ base.records.length = k ∧
    base.state.profile = parent.state.profile ∧ RetainedProofs h check mode keys base ∧
    CheckedTree h.sinsemilla pool ((occurrences parent).take k) base.state ∧
    (poolState pool base.state).current.root = anchor

theorem RetainedCut.tree (cut : RetainedCut h check mode keys parent pool anchor k) :
    ∃ leaves : List Node, leaves.map encodeBase = commitments pool ((occurrences parent).take k) ∧
      leaves.length ≤ capacity depth ∧ encodeBase (interval (referenceMerge h.sinsemilla) uncommitted depth leaves) = anchor := by
  obtain ⟨_, _, _, _, _, _, ⟨leaves, encoded, frontier, _, _, represented, root⟩, installed⟩ := cut.accepted
  exact ⟨leaves, encoded, represented.length ▸ frontier.count_le, root.symm.trans installed⟩

/-- Read the installed checked tree at an eligible ordinal in the retained
parent, without substituting a distinct cut with an equal root. -/
theorem select_retained_cut (history : RetainedProofs h check mode keys parent)
    (initial : NoteTreeValidation.InitialRootAgreement h.sinsemilla)
    (within : k ≤ parent.records.length) (policy : AnchorPolicy parent pool anchor k) :
    RetainedCut h check mode keys parent pool anchor k := by
  obtain ⟨base, edges, suffix, accepted, count, profile⟩ := history.prefix within
  have originals := suffix.prefix
  rw [count] at originals
  refine ⟨policy, base, edges, suffix, count, profile, accepted, ?_, ?_⟩
  · rw [originals]; exact (accepted.modernTrees initial pool).1
  · have root := retained_root (pool := pool) accepted
    rwa [← originals, policy.lookupRoot within] at root

/-- Resolve an anchor actually present in the owning parent's pool. -/
theorem retained_parent_cut (history : RetainedProofs h check mode keys parent)
    (initial : NoteTreeValidation.InitialRootAgreement h.sinsemilla)
    (lookup : (poolState pool parent.state).anchors[anchor]? = some anchor) :
    ∃ k, RetainedCut h check mode keys parent pool anchor k := by
  have known := ((history.modernTrees initial pool).2.anchors.contains_iff anchor).mp lookup
  let controller : Controller := ⟨parent, 0⟩
  obtain ⟨k, within, policy⟩ := policy_of_origin (c := controller) (by
    simpa [anchorValues, List.mem_filterMap] using known)
  exact ⟨k, select_retained_cut history initial within policy⟩

/-- The physical creator in the cut and its genuine retained predecessor and
completion. A local creator need not admit a second, native completion. -/
structure RetainedEarlier (h : Interpreters) (check : Zcash.Primitives.Ironwood.Input → LocalAuthorization.Verdict)
    (mode : ProofMode) (keys : Option SaplingGroth16.Keys) (parent : Path) (pool : Pool) (k : Nat)
    (w : AuxiliaryInputs) (creator : Creator pool) : Prop where
  location : Located h parent pool k w creator
  owner : RetainedOwner h check mode keys parent creator.edge

theorem retained_origin_or_failure {p : Primitives} {g : GroupOps} {revision} {inputs : PublicInputs} {w : AuxiliaryInputs}
    (history : RetainedProofs h check mode keys parent) (cut : RetainedCut h check mode keys parent pool anchor k)
    (decoded : decodeBase anchor = some inputs.anchor) (compatible : CompressionAgreement h.sinsemilla p)
    (relation : ActionRelation g p revision inputs w) (positive : w.oldValue ≠ 0) :
    (∃ creator, RetainedEarlier h check mode keys parent pool k w creator) ∨ OriginFailure h p parent pool k w := by
  rcases locate_or_failure cut.tree decoded compatible relation positive with ⟨creator, found⟩ | failure
  · exact .inl ⟨creator, found, history.owner (List.mem_reverse.mp (List.mem_of_getElem? found.owned))⟩
  · exact .inr failure

end Zcash.Chain.Historical.Lifecycle
