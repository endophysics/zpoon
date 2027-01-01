module

public import Zcash.Runtime.NU8SelectedTariff
public import Zcash.Runtime.NU8HistoricalAttemptCapacity
public import Zcash.Runtime.NU8RecordedHistorical
public import Zcash.Runtime.NU8HistoricalWork

public section
namespace Zcash.Runtime.NU8Capacity.Selection
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Experimental.NU8.Selection Zcash.Runtime.Historical ReportRefinement
open Zcash.Chain.Historical

def Endpoint.localSprout (e : Endpoint) : Bool := e.historical.execution.isSome

def Endpoint.receiptMode (e : Endpoint) :=
  historicalReceiptMode (if e.localSprout then e.historical else
    {e.historical with localSapling := e.providers.localSapling})
    (e.action.map NU8Acceptance.historicalAction)

/-- Dispatch, selected in-process work, and spool are independent resources.
Only the legacy dispatch tariff is projected into the replacement meter. -/
def historicalEdgeNeed (x : Request) (cut : AttemptCut) (width : Nat) (work : Vector) : Vector :=
  serial (spoolRowNeed cut width) (serial (historicalTariff x) work)

theorem historicalEdgeNeed_work (x : Request) (cut : AttemptCut) (width : Nat) (work : Vector)
    (axis : Resources.Attempt.UnitOfWork) :
    historicalEdgeNeed x cut width work (.work axis) = historicalTariff x (.work axis) + work (.work axis) :=
  Nat.zero_add _

/-- Only the result of the exact source plan must fit. This does not demand
a successful validator call or a budget for an arbitrary substitute packet. -/
def reservedEdge (m : Meaning) (config : ExecutionConfig) (work : Vector)
    (after : Branch.Path → Prop) (path : Branch.Path) : Prop :=
  after path ∧ ∀ edge, path.records.head? = some edge →
    ∀ tag, Covers work (HistoricalWork.edge m.sha config tag edge)

theorem historicalEdgeNeed_covers {x : Request} {cut width work m config after c} {ok : Branch.Checked c x.block}
    (priced : reservedEdge m config work after (Branch.install ok).active) (job : Nat) :
    Covers (historicalEdgeNeed x cut width work) (HistoricalWork.edge m.sha config job (Branch.recorded ok)) :=
  (right _ _).trans ((right _ _).trans (priced.2 _ rfl job))

/-- Both historical producers share the mandatory spool. Only the
compatibility branch has native deadline and tree-capture obligations. -/
def HistoricalEdges (e : Endpoint) (budget : Nat) (m : Meaning) (live : World → Prop)
    (diskBytes : Nat) : HistoricalEdgeSupply := fun c x s price after =>
  ∃ cut width work,
    price = historicalEdgeNeed x cut width work ∧ SpoolSupply live e.attempts
      (historicalPreparation e.historical e.providers e.action e.memo budget c.session
        (historicalParent c) x.block) s cut width diskBytes ∧
    match e.historical.execution with
    | none => ∃ supervisor, e.historical.sapling.supervision = some supervisor ∧
        HistoricalConfirmation live s supervisor ∧
        ∀ a b u, HistoricalStart s e.memo.isSome e.providers.localPedersen a b u → live u →
          HistoricalAttemptService m {e.historical with localSapling := e.providers.localSapling}
            (NU8LocalAction.historicalTrees e.memo e.providers.localPedersen a b)
            (e.action.map NU8Acceptance.historicalAction) (historicalParent c) x.block u live after
    | some config => ∃ check, e.action = some check ∧
        ∀ u, (∃ rows, (IO.mkRef (#[] : Array Lean.Json) : IO (IO.Ref (Array Lean.Json))) s = .ok rows u) →
          live u → HistoricalLocalAttemptService m e.historical config (NU8Acceptance.historicalAction check)
            (historicalParent c) x.block u live (reservedEdge m config work after)

/-- Compose a historical occurrence at the actual attempt generation through
its configured validator, deadline confirmation and priced spool commit. -/
theorem historical_delivery (m : Meaning) (e : Endpoint) (budget : Nat) {live : World → Prop}
    {host : Vector} (refs : NU8AttemptCapacity.References live) :
    HistoricalDelivery e.receiptMode m (e.validators budget) budget
      (HistoricalEdges e budget m live (host .attemptSpoolBytes)) live host e.localSprout := by
  intro c x s price after services initial room funded
  obtain ⟨cut,width,work,rfl,spool,turns⟩ := services
  let valid := fun r : Except Branch.Failure (Branch.Checked (historicalParent c) x.block) =>
    ∃ ok, r = .ok ok ∧ after (Branch.install ok).active ∧
      HistoricalSource e.receiptMode m (Branch.recorded ok) e.localSprout
  apply reached_historical (post := valid) (spool := spool.modern (funded.trans (left _ _)))
  cases selection : e.historical.execution with
  | none =>
    rw [selection] at turns
    obtain ⟨supervisor,ready,confirm,native⟩ := turns
    refine prepared_historical selection ready refs confirm ?_ initial
    intro a b u start active
    refine (historical_attempt_model_complete (native a b u start active) room active).weaken ?_
    rintro r t ⟨ht,ok,eq,desired,source,job,noteJob,computed⟩
    exact ⟨ht,ok,eq,desired,by
      simp only [Endpoint.receiptMode, Endpoint.localSprout, selection, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte]
      exact .selected (job := job) (noteJob := noteJob) source rfl computed⟩
  | some config =>
    rw [selection] at turns
    obtain ⟨check,action,service⟩ := turns
    refine prepared_local_historical selection refs ?_ initial
    intro u trace active
    rw [action]
    refine (historical_local_attempt_complete (service u trace active) room active).weaken ?_
    rintro r t ⟨ht,ok,eq,priced,source,_,job,noteJob,sprout,picked,computed⟩
    exact ⟨ht,ok,eq,priced.1,by
      simp only [Endpoint.receiptMode, Endpoint.localSprout, selection, action, Option.isSome_some,
        Option.map_some, ↓reduceIte]
      exact .selected (job := job) (noteJob := noteJob) source picked computed⟩

/-- Only the historical dispatch coordinates are projected, not the physical
storage for the attempt row. The projection needs no successful call. -/
theorem historical_edges_allowance {e budget m live disk c x s price after}
    (lane : route c.active.image = .ok .historical)
    (edge : HistoricalEdges e budget m live disk c x s price after) :
    EdgeAllowance m c x price := by
  obtain ⟨_,_,_,rfl,_,_⟩ := edge
  exact .historical lane ((right _ _).trans (left _ _))

end Zcash.Runtime.NU8Capacity.Selection
