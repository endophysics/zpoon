module

public import Zcash.Experimental.NU8.Acceptance.Proofs
public import Zcash.Experimental.NU8.Acceptance.Retained
public import Zcash.Experimental.NU8.Acceptance.RetainedProofs
public import Zcash.Chain.Historical.BranchLedgerProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Chain.Historical Zcash.Validation.Historical.UtxoProvenance
open Zcash.Validation.Historical.CheckedHistory (sourceWindowAt HistoryOf)

namespace Retained

/-- Detaching the activation transition restores the original historical
object, not a reconstruction from the experimental embedding. -/
theorem activation_undo (session generation : Nat) (old : Zcash.Validation.Historical.State)
    (source : Input) (ok : Ready (scope (embed old) generation source)) :
    let c : Controller := ⟨⟨.historical old, []⟩, generation, session⟩
    let next := RetainedCore.install (c := c) (x := source) ok
    let edge : Edge := ⟨generation, source, .historical old, ok⟩
    RetainedCore.undo next.session next.generation next.active (handle next edge) = .ok c.active :=
  RetainedCore.undo_install (c := ⟨⟨.historical old, []⟩, generation, session⟩) (x := source) ok

end Retained

/-- The selected original-byte branch, with execution and independent native
authorization kept distinct. No post-activation import rule. -/
structure Origin (m : Meaning) (pr : HistoricalPrimitives) (path : Branch.Path) : Prop where
  execution : Branch.BranchHistory m.sha Blake2b256.Model.hash m.sinsemilla m.pedersen path
  authorized : Branch.FullSource pr path
  cut : ActivationCut (embed path.state)
  configuration : Configured (embed path.state)
  initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen path.state.profile
  initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla

theorem embedding_fidelity {m path}
    (execution : Branch.BranchHistory m.sha Blake2b256.Model.hash m.sinsemilla m.pedersen path)
    (cut : ActivationCut (embed path.state)) (configuration : Configured (embed path.state))
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen path.state.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla) : Fidelity m (embed path.state) := by
  obtain ⟨⟨sapling,_,hs⟩,modern⟩ := execution.checkedTrees initialS initialM
  obtain ⟨orchard,_,ho⟩ := modern .orchard
  obtain ⟨ironwood,_,hi⟩ := modern .ironwood
  refine ⟨⟨sapling,orchard,ironwood⟩,hs,ho,hi,?_⟩
  have recorded := execution.ledgerEpoch.2.1
  obtain ⟨_,window⟩ := cut.historicalWindow configuration
  exact History.historical_prefix_represented (s := embed path.state) (blocks := Branch.occurrences path)
    cut (Nat.succ_pos _) (Nat.lt_succ_self _) (Nat.le_refl _) window recorded

theorem Origin.fidelity {m pr path} (o : Origin m pr path) : Fidelity m (embed path.state) :=
  embedding_fidelity o.execution o.cut o.configuration o.initialS o.initialM

theorem Origin.lift {m pr path} (o : Origin m pr path) :
    Embedding path.state (embed path.state) ∧
    (embed path.state).reserve = path.state.nsmValueBalance ∧ Fidelity m (embed path.state) :=
  ⟨embed_exact _,o.cut.no_reseed o.configuration,o.fidelity⟩

/-- Every lifted output comes from a recorded creator in the actual active
prefix, with original value, script, version, physical ordinal and height. -/
theorem Origin.creators {m pr path} (o : Origin m pr path) {k coin}
    (hit : (k,coin) ∈ (embed path.state).entries) :
    ∃ origin, origin.coin.point = k ∧ Coins.embedLegacy origin.coin = coin ∧
      OriginalRecordedCreator m.sha Blake2b256.Model.hash ((Branch.occurrences path).map recordedBlock)
        path.state origin := by
  obtain ⟨utxo,stored,rfl⟩ := ((embed_exact path.state).entries k coin).mp hit
  obtain ⟨_,_,_,all⟩ := o.execution.transparentInventory
  obtain ⟨creator,_,key,rfl,original⟩ := (all _ _).mp stored
  exact ⟨creator,key,rfl,original⟩

/-- Chronology is stored newest first, like the actual retained stack. The
step witness includes original input bytes and resolved rows, not a balance
or an outpoint hash standing in for its origin. -/
structure Occurrence where
  request : Scope
  rows : List Coins.Resolved
  events : List ShieldedState.Events
  block : Block.Result
  child : State

inductive Chain (m : Meaning) (start : State) : List Occurrence → State → Prop where
  | origin : Chain m start [] start
  | next {prior q out build c w r a trees mmr} : Chain m start prior q.before →
      Transition m q out build c w r a trees mmr →
      Chain m start (⟨q,c.prepared.proposal.rows,w.effects.rows,c.prepared.block,out⟩ :: prior) out

/-- Exact last-creator/consumption recurrence over a retained suffix. -/
def LiveAt (start : State) (k : OutPoint) (coin : Coins.Coin) : List Occurrence → Prop
  | [] => (k,coin) ∈ start.entries
  | e :: tail => k ∉ Coins.consumed e.rows ∧ (LiveAt start k coin tail ∨
      ∃ made, Coins.Born (e.request.before.height + 1) e.rows k made ∧ retainCoin made = coin)

theorem Chain.live {m start xs s} (h : Chain m start xs s) (k coin) :
    (k,coin) ∈ s.entries ↔ LiveAt start k coin xs := by
  induction h with
  | origin => rfl
  | next _ step ih => rw [step.inventory,ih]; rfl

theorem Chain.pq_creator {m old xs s}
    (h : Chain m (embed old) xs s) {k coin} (hit : (k,coin) ∈ s.entries)
    (pq : coin.payload.kind = .pq) :
    ∃ e ∈ xs, ∃ made, Coins.Born (e.request.before.height + 1) e.rows k made ∧ retainCoin made = coin := by
  have live := (h.live k coin).mp hit
  clear h hit
  induction xs with
  | nil =>
    have legacy := (embed_exact old).noPQ (k,coin) live
    change coin.payload.kind = .legacy at legacy
    simp [legacy] at pq
  | cons head tail ih =>
    rcases live.2 with earlier | created
    · obtain ⟨e,member,made⟩ := ih earlier
      exact ⟨e,List.mem_cons_of_mem _ member,made⟩
    · exact ⟨head,List.mem_cons_self,created⟩

def registered (pool : ShieldedState.Pool) (start : State) (key : Hash32) : List Occurrence → Option Hash32
  | [] => (pool.parent start.asState).anchors[key]?
  | e :: xs =>
    let root := (pool.parent e.child.asState).current.root
    if root = key then some root else registered pool start key xs

def nullifierAt (pool : ShieldedState.Pool) (start : State) (key : Hash32) : List Occurrence → Option Hash32
  | [] => (pool.parent start.asState).nullifiers[key]?
  | e :: xs => if key ∈ ShieldedState.Inventory.keys pool e.events then some key else nullifierAt pool start key xs

private theorem parent_pool (s : State) (pool : ShieldedState.Pool) :
    pool.parent s.asState = s.pools.get pool := by cases pool <;> rfl

theorem Chain.pool_lookup {m start xs s} (h : Chain m start xs s) (pool : ShieldedState.Pool) (key : Hash32) :
    (pool.parent s.asState).anchors[key]? = registered pool start key xs ∧
    (pool.parent s.asState).nullifiers[key]? = nullifierAt pool start key xs := by
  induction h with
  | origin => exact ⟨rfl,rfl⟩
  | next _ step ih =>
    have writes := step.writes.pools
    constructor
    · simp only [registered, parent_pool, writes.treesAt,writes.anchors, ← ih.1]
    · rw [parent_pool]
      apply Option.ext
      intro value
      rw [writes.nullifiers, nullifierAt, ← ih.2]
      split <;> simp_all only [Option.some.injEq, eq_comm, not_true_eq_false, false_and,
        or_false, true_and, false_or, not_false_eq_true]

def credits : List Occurrence → Int
  | [] => 0
  | e :: tail =>
    let s := e.request.before
    credits tail + Economics.sourceFuture s.profile.consensus (s.height + 1)
      (sourceTotalBlockSubsidy s.profile.consensus (s.height + 1) s.reserve)

theorem Chain.money {m start xs s} (h : Chain m start xs s) :
    Economics.History m.sha m.recovery start (xs.map Occurrence.request) s ∧
    s.fdldf = start.fdldf + credits xs := by
  induction h with
  | origin => exact ⟨.nil,by simp [credits]⟩
  | next _ step ih =>
    refine ⟨.step ih.1 step.economic step.writes.ledger step.writes.profile step.writes.height,?_⟩
    rw [step.economic.fdldf step.writes.ledger,ih.2,credits]; exact Int.add_assoc ..

theorem Chain.fidelity {m start xs s} (h : Chain m start xs s) (initial : Fidelity m start) :
    Fidelity m s := by
  induction h with
  | origin => exact initial
  | next _ step ih =>
    obtain ⟨l,rep⟩ := ih
    exact ⟨_,step.extendsTrees l rep⟩

def Root (path : Branch.Path) (phase : Retained.Phase) := phase = .historical path.state

/-- Retention only requires soundness on reachable parents. The premise is
propagated through the induction, never imported as a fresh snapshot. -/
def Preserves (m : Meaning) (q : Scope) (s : State) := Fidelity m q.before → Source m q s

def Active (m : Meaning) (path : Branch.Path) (tip : Retained.Path) : Prop :=
  RetainedCore.History (Root path) (Preserves m) tip

theorem accept_history_of_fidelity {m path tip} (start : Fidelity m (embed path.state)) (h : Active m path tip) :
    ∃ xs, Chain m (embed path.state) xs tip.state.view ∧
      xs.map Occurrence.request = tip.records.map (fun edge => scope edge.before.view edge.issued edge.source) := by
  induction h with
  | root atStart =>
    unfold Root at atStart
    subst_vars
    exact ⟨[],.origin,rfl⟩
  | next prior ok sound ih =>
    obtain ⟨xs,chain,order⟩ := ih
    obtain ⟨_,_,_,_,_,_,_,step⟩ := sound (chain.fidelity start)
    exact ⟨_ , .next chain step,by simp only [List.map_cons,order]⟩

theorem accept_history {m pr path tip} (o : Origin m pr path) (h : Active m path tip) :
    ∃ xs, Chain m (embed path.state) xs tip.state.view ∧
      xs.map Occurrence.request = tip.records.map (fun edge => scope edge.before.view edge.issued edge.source) :=
  accept_history_of_fidelity o.fidelity h

theorem switch_active {m path c keys blocks} {b : Scope → Backend Id}
    (truth : ∀ q, Faithful m q (b q)) (active : Active m path c.active) :
    Active m path (Retained.switchM (m := Id) (fun q => validateM (b q) q) c keys blocks).published.active := by
  apply RetainedCore.switch_history (check := fun q => validateM (b q) q) _ active
  exact fun q _ ok prior => validateM_sound prior (truth q) ok

theorem failure_retains {c : Retained.Controller} {keys blocks} {b : Scope → Backend Id}
    (failed : (Retained.switchM (m := Id) (fun q => validateM (b q) q) c keys blocks).failure ≠ none) :
    (Retained.switchM (m := Id) (fun q => validateM (b q) q) c keys blocks).published.active = c.active :=
  RetainedCore.atomic_failure (check := fun q => validateM (b q) q) failed

end Zcash.Experimental.NU8.Acceptance
