module

public import Zcash.Experimental.NU8.Acceptance.ConstructionProgress
public import Zcash.Experimental.NU8.Acceptance.LateEffects
public import Zcash.Experimental.NU8.Acceptance.Ready
import all Zcash.Experimental.NU8.Acceptance.Ready

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.LateState

open Zcash.Commitments.History Zcash.Validation.Historical.CheckedHistory
open Zcash.Primitives.Blake2b256 Zcash.Validation.Historical ShieldedState

/-- The selected worker reaches the refusal before any collector is entered. -/
theorem EffectsRefusal.beginWith {q c f} (h : EffectsRefusal q c f) (header : HeaderRecord) :
    beginWithHeader q c (.ok header) = .error f := by
  simp [beginWithHeader, h.check, bind, Except.bind]

/-- Field encoding and physical capacity are checked *before* authorization.
On a represented parent, a functioning compressor with adequate job width
cannot turn successfully prepared leaves into another late invalidity. -/
theorem postauth_trees {m : Meaning} {q : Scope} {c : Economics.Candidate} {w : Work} {fresh}
    (admit : EffectsAdmission q.before c.prepared fresh) (prior : Fidelity m q.before)
    (prepared : effects q.before c.prepared = .ok w.effects)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (job : Nat) (width : job < 2 ^ 64) :
    ∃ trees leaves, Represents m q.before leaves ∧ TreePost m leaves w.effects.inputs trees ∧
      Trees.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen)
        (NoteTreeStaged.idealExchange m.sinsemilla) (saplingContext q job c) (actionContext q job c)
          w.effects.inputs = .ok trees := by
  obtain ⟨e, trees, leaves, eq, _, ran, represented, _, post⟩ :=
    effects_tree_progress admit prior initialS initialM (saplingContext q job c) (actionContext q job c) width width
  rw [effects_unique prepared eq]
  exact ⟨trees, leaves, represented, post, ran⟩

/-- The commitment uses the predecessor root, even on a reset. No checked
header or full candidate validity is required to state a mismatch. -/
inductive Mismatch (ctx : Block.Context) (b : Block.Result) : Block.HeaderError → Prop where
  | parent (wrong : b.view.header.parentHash.toWireBytes ≠ ctx.cut.parentId) : Mismatch ctx b .parent
  | epoch (parent : b.view.header.parentHash.toWireBytes = ctx.cut.parentId)
      (wrong : ctx.epoch = 0 ∨ ∃ t ∈ b.view.transactions, Block.matchesEpoch ctx.epoch t = false) :
      Mismatch ctx b .branch
  | merkle (parent : b.view.header.parentHash.toWireBytes = ctx.cut.parentId)
      (epoch : ctx.epoch ≠ 0) (branches : ∀ t ∈ b.view.transactions, Block.matchesEpoch ctx.epoch t = true)
      (wrong : b.view.header.merkleRoot ≠ b.transactionTree.root) : Mismatch ctx b .merkle
  | commitment (parent : b.view.header.parentHash.toWireBytes = ctx.cut.parentId)
      (epoch : ctx.epoch ≠ 0) (branches : ∀ t ∈ b.view.transactions, Block.matchesEpoch ctx.epoch t = true)
      (merkle : b.view.header.merkleRoot = b.transactionTree.root)
      (wrong : b.view.header.commitment ≠ Zcash.Commitments.HistoryAuthorization.combine Model.hash
        ctx.history b.authorizationRoot) : Mismatch ctx b .commitment

theorem Mismatch.check {ctx b cause} (h : Mismatch ctx b cause) (mode : ctx.mode = .historyAuthorization) :
    Block.check Model.hash ctx b = .error cause := by
  cases h with
  | parent wrong => simp [Block.check, Block.compareHeader, mode, wrong]
  | epoch parent wrong =>
    have bad : ¬ (ctx.epoch ≠ 0 ∧ b.view.transactions.all (Block.matchesEpoch ctx.epoch) = true) := by
      rintro ⟨epoch, all⟩
      rcases wrong with zero | ⟨tx, mem, no⟩
      · exact epoch zero
      · have := List.all_eq_true.mp all tx mem
        rw [no] at this
        contradiction
    simp only [Block.check, Block.compareHeader, mode, parent, bad, ↓reduceIte]
  | merkle parent epoch branches wrong =>
    simp [Block.check, Block.compareHeader, mode, parent, epoch, List.all_eq_true.mpr branches, wrong]
  | commitment parent epoch branches merkle wrong =>
    simp [Block.check, Block.compareHeader, mode, parent, epoch, List.all_eq_true.mpr branches, merkle, wrong]

abbrev headerContext (s : State) (b : Block.Result) (parent : MMR) :=
  (Policy.selectedContext (s.deployment none) b.view.cursor b.view.header parent.root).block

abbrev historyRoots (q : Scope) (w : Work) (trees : TreesAt) :=
  (assemble q.before.asState w.effects trees).historyRoots

/-- A stopped cache program follows only the selected per-node hash
interpretation. Cache construction and transport failures are *operating*
outcomes, not defects of the original transaction or proof. -/
inductive CacheStop {α : Type} : Plan α → Zcash.Commitments.History.Error → Prop where
  | fail {e} : CacheStop (.fail e) e
  | hash {call resume e}
      (rest : CacheStop (resume (Model.hash call.epoch.personalization call.message)) e) :
      CacheStop (.hash call resume) e

theorem CacheStop.check {α} {p : Plan α} {e} (h : CacheStop p e) : Plan.eval Model.hash p = .error e := by
  induction h with
  | fail => rfl
  | hash _ ih => exact ih

structure WindowAt (s : State) (start : Nat) (old : Window) (parent : MMR) : Prop where
  activation : s.profile.consensus.activations.nu8 = some start
  positive : 0 < start
  order : start ≤ s.height + 1
  window : History.parentWindow s start = some old
  present : s.history = some parent

/-- A late header or leaf defect is a representation-level reason. The
separate cache branches describe the precise per-hash prefix that stopped.
`w` and `trees` are the reached work and tree result, not a second candidate. -/
inductive HistoryRefusal (q : Scope) (c : Economics.Candidate) (w : Work) (trees : TreesAt) : Failure → Prop where
  | header {start old parent cause} (atWindow : WindowAt q.before start old parent)
      (mode : (headerContext q.before c.prepared.block parent).mode = .historyAuthorization)
      (invalid : Mismatch (headerContext q.before c.prepared.block parent) c.prepared.block cause) :
      HistoryRefusal q c w trees (.rejected (.history (.commitment cause)))
  | leaf {start old parent checked} (atWindow : WindowAt q.before start old parent)
      (prior : Block.HeaderMatch Model.hash (headerContext q.before c.prepared.block parent) c.prepared.block checked)
      (events : History.associated c.prepared.block.rows w.effects.rows = true)
      (capacity : cacheCapacity (q.before.height + 1 - start + 1) = true)
      (invalid : ¬ ∃ node, SourceLeaf .v3 (History.fields q.before c.prepared.block w.effects.rows
        (historyRoots q w trees)) node) : HistoryRefusal q c w trees (.rejected (.history (.leaf .outOfRange)))
  | parentCache {p cause}
      (prior : History.prepare q.before c.prepared.block w.effects.rows (historyRoots q w trees) = .ok p)
      (stopped : CacheStop (History.parentPlan q.before p) cause) :
      HistoryRefusal q c w trees (.operation .association ("parent history cache: " ++ reprStr cause))
  | childCache {p retained cause}
      (prior : History.prepare q.before c.prepared.block w.effects.rows (historyRoots q w trees) = .ok p)
      (old : Plan.eval Model.hash (History.parentPlan q.before p) = .ok retained)
      (stopped : CacheStop (History.childPlan q.before p retained) cause) :
      HistoryRefusal q c w trees (.operation .association ("child history construction: " ++ reprStr cause))

private theorem leaf_failure {input} (bad : ¬ ∃ n, SourceLeaf .v3 input n) :
    makeLeaf .v3 input = .error .outOfRange := by
  cases eq : makeLeaf .v3 input with
  | ok n => exact (bad ⟨n, makeLeaf_eq_ok_iff.mp eq⟩).elim
  | error e =>
    unfold makeLeaf at eq
    split at eq
    · dsimp only at eq
      split at eq <;> cases eq
      rfl
    · cases eq
      rfl

private theorem header_ok {ctx b checked} (h : Block.HeaderMatch Model.hash ctx b checked) :
    Block.check Model.hash ctx b = .ok checked := by
  have combined := h.history.combine_eq
  have branches : b.view.transactions.all (Block.matchesEpoch ctx.epoch) = true := List.all_eq_true.mpr h.branches
  cases checked
  simp_all [Block.check, Block.compareHeader, h.mode, h.parent, h.epoch, h.merkle, h.claimed]

theorem HistoryRefusal.check {q c w trees f} (h : HistoryRefusal q c w trees f) :
    historyFor q c w trees = .error f := by
  change History.construct q.before c.prepared.block w.effects.rows (historyRoots q w trees) = _
  cases h with
  | @header start old parent cause win mode invalid =>
    have valid : ¬ (start = 0 ∨ q.before.height + 1 < start) :=
      not_or.mpr ⟨Nat.ne_of_gt win.positive, Nat.not_lt_of_ge win.order⟩
    have failed := invalid.check mode
    unfold headerContext at failed
    simp [History.construct, History.prepare, win.activation, valid, win.window, win.present, failed,
      bind, Except.bind, Except.mapError]
  | @leaf start old parent checked win prior events capacity invalid =>
    have valid : ¬ (start = 0 ∨ q.before.height + 1 < start) :=
      not_or.mpr ⟨Nat.ne_of_gt win.positive, Nat.not_lt_of_ge win.order⟩
    have passed := header_ok prior
    unfold headerContext at passed
    simp [History.construct, History.prepare, win.activation, valid, win.window, win.present, passed,
      events, capacity, leaf_failure invalid, bind, Except.bind, Except.mapError]
  | parentCache prior stopped =>
    simp [History.construct, prior, stopped.check, bind, Except.bind, Except.mapError]
  | childCache prior old stopped =>
    simp [History.construct, prior, old, stopped.check, bind, Except.bind, Except.mapError]

/-- Final ledger association is not a verdict about the supplied proof. -/
private theorem issue_disagreement {q : Scope} {a : Authorized}
    (different : q.before.sprout.valueBalance ≠ a.ledger.balances.physical.sprout)
    (c : Economics.Candidate) (w : Work) (trees : TreesAt) (mmr : MMR) (assurance : Assurance) :
    issue q c w a trees mmr assurance = .error (.provider "Sprout ledger disagreement") := by
  simp [issue, different]

end Zcash.Experimental.NU8.Acceptance.LateState
