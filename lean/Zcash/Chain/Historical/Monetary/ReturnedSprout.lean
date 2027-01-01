module

public import Zcash.Chain.Historical.Monetary.ActivePublication

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Branch Selection
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Sprout.Statement

/-- The selected return, conditional on the original local equation. This is
strictly more specific than knowledge stated as existence of some satisfying
assignment: the assignment recorded here is the one the consumer must use. -/
structure SproutExtractionReturn (circuit : JoinSplitPlan.CircuitModel) (row : JoinSplitPlan.ProofCall) where
  assignment : circuit.Assignment
  satisfies : row.LocalGroth16 → circuit.Satisfies row.input assignment
  correspondence : row.CircuitCorrespondence circuit

/-- Choose at the extraction boundary (where satisfaction constrains the
choice), not at the later existential about which proof call was opened. -/
noncomputable def SproutExtractionReturn.ofKnowledge {circuit row}
    (accepted : row.LocalGroth16) (extract : row.LocalExtracts circuit)
    (correspondence : row.CircuitCorrespondence circuit) : SproutExtractionReturn circuit row :=
  ⟨(extract accepted).choose, fun _ => (extract accepted).choose_spec, correspondence⟩

/-- The data-valued return function is indexed by the exact published path and
both original ordinals. Replay membership is only a proof, never a choice key.
The two observations are supplied by the verifier and signature authorizer,
not by the code that designates a circuit assignment. -/
structure ReturnedSproutReplay (p : Interpreters) (script : ScriptLocal.Profile)
    (circuit : JoinSplitPlan.CircuitModel) (sha512 : Ed25519.Sha512)
    (book : Book) (key : Ticket) (result : Result) where
  seen : ∀ e, ReplayScope book key result e → SproutReplaySource p script e
  proof : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
    ReplayScope book key result call.edge → call.row.LocalGroth16
  signature : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
    ReplayScope book key result call.edge →
    ∃ adapter : JoinSplitPlan.Ed25519Adapter, adapter.Valid sha512 call.tx.authorization.input
  extract : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
    ReplayScope book key result call.edge → SproutExtractionReturn circuit call.row

namespace ReturnedSproutReplay

/-- Circuit correspondence projects the *designated* return. The signature
belongs to the call's transaction, independently of its proof-row index. -/
noncomputable def select {p script native circuit sha512 book key result i j}
    (route : ReturnedSproutReplay p script circuit sha512 book key result)
    (call : SproutProofAt p.blake result.book.current.active i j) (member : ReplayScope book key result call.edge) :
    SproutAssignment native circuit sha512 p.blake result.book.current.active i j :=
  let returned := route.extract call member
  let valid := route.proof call member
  let sat := returned.satisfies valid
  let meaning := returned.correspondence returned.assignment sat
  let signed := route.signature call member
  ⟨call, .inr valid, returned.assignment, sat, meaning.choose, meaning.choose_spec.1,
    meaning.choose_spec.2, signed.choose, signed.choose_spec⟩

@[simp] theorem select_call {p script native circuit sha512 book key result i j}
    (route : ReturnedSproutReplay p script circuit sha512 book key result)
    (call : SproutProofAt p.blake result.book.current.active i j) (member : ReplayScope book key result call.edge) :
    (route.select (native := native) call member).call = call := rfl

@[simp] theorem select_assignment {p script native circuit sha512 book key result i j}
    (route : ReturnedSproutReplay p script circuit sha512 book key result)
    (call : SproutProofAt p.blake result.book.current.active i j) (member : ReplayScope book key result call.edge) :
    (route.select (native := native) call member).assignment = (route.extract call member).assignment := rfl

/-- The selected proof job owns the original JoinSplit ordinal. The signing
job is separate and belongs to the same transaction, not to another row
whose signature bytes happen to match. -/
theorem select_jobs {p script native circuit sha512 book key result i j}
    (route : ReturnedSproutReplay p script circuit sha512 book key result)
    (call : SproutProofAt p.blake result.book.current.active i j) (member : ReplayScope book key result call.edge) :
    let paired := route.select (native := native) call member
    paired.call.row.job.kind = .sproutGroth16 ∧
      paired.call.row.job.txIndex = paired.call.row.site.txIndex ∧
      paired.call.row.job.joinSplitIndex = paired.call.row.site.joinSplitIndex ∧
      paired.call.row.job.txIndex = paired.call.tx.authorization.job.txIndex ∧
      paired.call.tx.authorization.job.kind = .joinSplitSignature := by
  obtain ⟨_, _, kind, txIndex, rowIndex, owner⟩ := call.checked.source
  obtain ⟨inventory, checked, present⟩ := call.checked.inventory
  obtain ⟨_, _, _, _, auth, _⟩ := JoinSplitPlan.transaction_source (JoinSplitPlan.check_success checked).1 present
  have signatureKind : call.tx.authorization.job.kind = .joinSplitSignature := by rw [auth]; rfl
  exact ⟨kind.trans (congrArg JoinSplitPlan.proofKind (route.proof call member).revision), txIndex, rowIndex,
    owner, signatureKind⟩

end ReturnedSproutReplay

namespace SproutReplayCut

variable {p script native circuit sha512 book key result common discarded fresh}

/-- Only indices at or beyond this actual rewind are sent to the extractor. -/
noncomputable def returnedLifecycle
    (cut : SproutReplayCut book key result common discarded fresh)
    (incumbent : SproutInventoryContext p script native circuit sha512 book.current.active)
    (route : ReturnedSproutReplay p script circuit sha512 book key result) :
    SproutInventoryContext p script native circuit sha512 result.book.current.active :=
  let history := sproutHistory_of_suffix (cut.history incumbent.history) cut.new
    fun e member => route.seen e (cut.scope member)
  let chooseFresh := fun i j (later : common.records.reverse.length ≤ i) (original : SproutOriginalAt _ i j) =>
    let call := Classical.choice (history.proofAt original)
    route.select call (cut.scope (SproutProofAt.fresh cut.new call later))
  ⟨incumbent.start, history, (incumbent.assignments.restrict cut.old).extend cut.new chooseFresh⟩

/-- Old rows, raw assignments, and projected private witnesses are unchanged,
even if a sibling's replacement contains an identical proof payload. -/
theorem returnedLifecycle_keeps
    (cut : SproutReplayCut book key result common discarded fresh)
    (incumbent : SproutInventoryContext p script native circuit sha512 book.current.active)
    (route : ReturnedSproutReplay p script circuit sha512 book key result) :
    KeepsSproutAssignments incumbent (cut.returnedLifecycle incumbent route) cut.old cut.new :=
  ⟨rfl, fun _ _ inScope original =>
    (incumbent.assignments.restrict cut.old).extend_retained cut.new _ inScope original⟩

/-- Read the actual call and the exact designated raw return at every fresh
proof ordinal. `select` also projects this assignment once for all effects. -/
theorem returnedLifecycle_fresh
    (cut : SproutReplayCut book key result common discarded fresh)
    (incumbent : SproutInventoryContext p script native circuit sha512 book.current.active)
    (route : ReturnedSproutReplay p script circuit sha512 book key result)
    {i j} (later : common.records.reverse.length ≤ i) (inScope : incumbent.start ≤ i)
    (original : SproutOriginalAt result.book.current.active i j) :
    let ctx := cut.returnedLifecycle incumbent route
    let call := Classical.choice (ctx.history.proofAt original)
    let member := cut.scope (SproutProofAt.fresh cut.new call later)
    ctx.assignments i j inScope original = route.select call member := by
  simp only [returnedLifecycle, SproutAssignmentsFrom.extend, dite_eq_right (Nat.not_lt_of_ge later)]

end SproutReplayCut

/-- Only the private exclusions and cut-specific openings for the designated
replay context remain. As in `ReplaySproutSecurity`, no completed history
or post-cut inventory is a hypothesis. -/
def ReturnedSproutSecurity {p script native circuit sha512 book key result}
    (old : SproutInventoryContext p script native circuit sha512 book.current.active)
    (route : ReturnedSproutReplay p script circuit sha512 book key result)
    (base : Path) (initial : SproutInventory) (cutOpenings : SproutInventory.CutOpenings) : Prop :=
  ∀ {common discarded fresh} (replay : SproutReplayCut book key result common discarded fresh)
    {parent before issued source accepted rest}
    (prior : SproutInventory.History (replay.returnedLifecycle old route) base initial cutOpenings parent before)
    (remaining : Suffix ⟨accepted.after, ⟨issued, source, parent.state, accepted⟩ :: parent.records⟩
      rest result.book.current.active),
    (⟨issued, source, parent.state, accepted⟩ : Edge) ∈ fresh →
    (⟨issued, source, parent.state, accepted⟩ : Edge).sproutSites ≠ [] →
    SproutInventory.EdgeSecurity (replay.returnedLifecycle old route)
      ⟨remaining.sproutLastAt, prior.inScope⟩ base cutOpenings

/-- The non-Sprout trace, including creator lookups, and the full Sprout
context are bound to one actual retained cut and one fresh suffix. The
conservation and absolute-bound theorems apply directly to `history`. -/
def PublishedOpenedFromReturns {p primitives base notes witnesses subsequent script native circuit sha512}
    {book : Book} {priorEdges priorInventory} {initialSprout : SproutInventory}
    {cutOpenings : SproutInventory.CutOpenings}
    (key : Ticket) (result : Result)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory)
    (ctx : SproutInventoryContext p script native circuit sha512 book.current.active)
    (route : ReturnedSproutReplay p script circuit sha512 book key result)
    (authorized : ∀ {e}, SelectedFamily p primitives e → Prop) : Prop :=
  ∃ tip common prior removed fresh atCut live atCutSprout liveSprout,
    ∃ (kept : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
          base (Inventory.initial notes) common prior atCut)
      (next : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
          base (Inventory.initial notes) result.book.current.active (prior ++ fresh) live)
      (replay : SproutReplayCut book key result common removed fresh),
    let installed := replay.returnedLifecycle ctx route
    key = ticket book tip ∧ Greatest book.tips book.limits book.current.active tip ∧
    Matches result.book.current.active tip.path ∧
    priorEdges = prior ++ removed ∧ fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
    kept.trace = incumbent.trace.take prior.length ∧ next.trace.take prior.length = kept.trace ∧
    (∀ block ∈ next.trace.drop prior.length, authorized block.selected) ∧
    KeepsSproutAssignments ctx installed replay.old replay.new ∧
    SproutInventory.History ctx base initialSprout cutOpenings common atCutSprout ∧
    SproutInventory.History installed base initialSprout cutOpenings common atCutSprout ∧
    OpenedHistory installed base (Inventory.initial notes) initialSprout cutOpenings (prior ++ fresh) live liveSprout

/-- Add the Sprout returns to a monetary publication without an existential
re-choice of the raw circuit assignment. Fresh calls are the ones on the
actual publication, not equivalent proof bytes on a discarded branch. -/
theorem Published.openedFromReturns
    {p primitives base notes witnesses subsequent script native circuit sha512}
    {book : Book} {key result priorEdges priorInventory initialSprout cutOpenings incumbentSprout}
    {incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory}
    {ctx : SproutInventoryContext p script native circuit sha512 book.current.active}
    {priorAuthorized authorized : ∀ {e}, SelectedFamily p primitives e → Prop}
    (published : Published key result incumbent priorAuthorized authorized)
    (old : SproutInventory.History ctx base initialSprout cutOpenings book.current.active incumbentSprout)
    (route : ReturnedSproutReplay p script circuit sha512 book key result)
    (security : ReturnedSproutSecurity ctx route base initialSprout cutOpenings) :
    PublishedOpenedFromReturns (initialSprout := initialSprout) (cutOpenings := cutOpenings)
      key result incumbent ctx route authorized := by
  obtain ⟨tip, common, prior, atCut, removed, fresh, live, kept, next, owned, best, compared, rewound,
    discarded, order, _, suffix, sources, fixed, retained, opens, _, _, _⟩ := published
  let replay : SproutReplayCut book key result common removed fresh := ⟨⟨tip, owned, rewound⟩, discarded, suffix⟩
  let installed := replay.returnedLifecycle ctx route
  have keeps := replay.returnedLifecycle_keeps ctx route
  have inDomain : base.records.reverse.length ≤ common.records.reverse.length := by
    have length := kept.history.suffix.sproutLength
    omega
  obtain ⟨atCutSprout, oldPrefix⟩ := old.at_prefix discarded inDomain
  have newPrefix : SproutInventory.History installed base initialSprout cutOpenings common atCutSprout :=
    oldPrefix.onPrefix installed discarded suffix keeps.start (fun {i j} inScope original =>
      let kept := keeps.same i j inScope original
      ⟨kept.1.symm, kept.2.2.symm⟩)
  obtain ⟨liveSprout, nextSprout⟩ := newPrefix.extend suffix .here (by
    intro parent current issued source accepted rest previous remaining member
    by_cases empty : (⟨issued, source, parent.state, accepted⟩ : Edge).sproutSites = []
    · exact SproutInventory.EdgeSecurity.empty empty
    · exact security replay previous remaining member empty)
  exact ⟨tip, common, prior, removed, fresh, atCut, live, atCutSprout, liveSprout, kept, next, replay,
    owned, best, compared, order, sources, fixed, retained, opens, keeps, oldPrefix, newPrefix,
    next.history, nextSprout⟩

end Zcash.Chain.Historical.Monetary
