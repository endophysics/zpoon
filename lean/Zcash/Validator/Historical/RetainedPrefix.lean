import Zcash.Validator.Historical.Proofs

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe.WorkerReplay
open Zcash.Validation.Historical (State)

/-- Reacquire the parent from the actual checked collection, then register
and validate the original bytes with the capabilities returned by the API. -/
def checkRetained (h : Handle) (rank : Nat) (input : Input) : IO (Except Error Retained) := do
  match ← retained h rank with
  | .error e => return .error e
  | .ok parent =>
    match ← receive h parent input with
    | .error e => return .error e
    | .ok x => validate h x

structure StepSupply (memory : Memory) (sdk : Deployment) (root : State) (h : Handle)
    (i : Index) (rank : Nat) (input : Input) (path : Path) (child : State) : Prop where
  known : Selection.findTip i.book rank = some ⟨rank,path⟩
  source : Valid sdk path.state input child
  clock : input.receivedAt < 2 ^ 64
  fresh : i.fresh rank input
  reception : ∀ u, LiveAt memory sdk root h i u → DecisionStorage memory u h i (.receive ⟨rank,input⟩ wireRefusal) (receiveDecision i rank input)
  sealReception : ∀ u, LiveAt memory sdk root h i u → Finalize memory u h i (.receive ⟨rank,input⟩ wireRefusal)
  checking : ∀ x j u, x.source = input → LiveAt memory sdk root h j u → ReceivedAt h j x path →
    ∀ source : Valid sdk path.state x.source child,
      CheckHost memory u sdk h j x path child source ∧ Finalize memory u h j (checkCommand x)

/-- Every checked step preserves the incumbent and previously retained
ranks while recording the newly checked original occurrence. -/
def AcceptedStep (memory : Memory) (sdk : Deployment) (root : State) (h : Handle)
    (i j : Index) (rank : Nat) (input : Input) (r : Retained) (t : World) : Prop :=
  ∃ path child x accepted,
    Selection.findTip i.book rank = some ⟨rank,path⟩ ∧ x.parent = rank ∧ x.source = input ∧
    j.book.current.active = i.book.current.active ∧ (∀ tip ∈ i.book.tips, tip ∈ j.book.tips) ∧
    ValidatedAt memory sdk root h accepted j x path child r t

theorem AcceptedStep.live {memory sdk root h i j rank input r t}
    (ok : AcceptedStep memory sdk root h i j rank input r t) : LiveAt memory sdk root h j t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live,_⟩ := ok
  exact live

theorem checkRetained_complete {memory sdk root h i s rank input path child}
    (current : LiveAt memory sdk root h i s) (supply : StepSupply memory sdk root h i rank input path child) :
    At (checkRetained h rank input) s (fun out t => ∃ r j,
      out = .ok r ∧ AcceptedStep memory sdk root h i j rank input r t) := by
  unfold checkRetained
  apply (retained_complete current supply.known).bind
  rintro _ u ⟨parent,rfl,parentRank,parentAt,ready⟩
  apply (receive_framed ready parentAt (frameOfSource supply.source) supply.clock
    (parentRank.symm ▸ supply.fresh) (parentRank.symm ▸ supply.reception u ready)
    (parentRank.symm ▸ supply.sealReception u ready)).bind
  rintro _ v ⟨x,accepted,rfl,original,fromParent,_,receivedLive,received,_,tips,incumbent⟩
  have source : Valid sdk path.state x.source child := original.symm ▸ supply.source
  obtain ⟨work,cleanup⟩ := supply.checking x accepted v original receivedLive received source
  refine (validate_complete receivedLive received source work cleanup).weaken ?_
  rintro _ w ⟨r,j,out,valid⟩
  have details := valid
  obtain ⟨_,next,_,_,_,_,_,_,_,_,_,_,_,_,_,active,newTips,_⟩ := details
  refine ⟨r,j,out,path,child,x,accepted,supply.known,fromParent.trans parentRank,original,
    active.trans (congrArg Branch.Controller.active incumbent),?_,valid⟩
  intro tip member
  rw [newTips,tips]
  exact List.mem_cons_of_mem _ member

/-- Source data and reached service conditions for a finite sequence of
checks. Every step may name a different parent in the retained book. The
recursive premise is supplied at the real previous result and world. -/
def PrefixSupply (memory : Memory) (sdk : Deployment) (root : State) (h : Handle) :
    List (Nat × Input) → Index → World → Prop
  | [], _, _ => True
  | (rank,input) :: tail, i, _ =>
    ∃ path child, StepSupply memory sdk root h i rank input path child ∧
      ∀ j r t, AcceptedStep memory sdk root h i j rank input r t → PrefixSupply memory sdk root h tail j t

def checkPrefix (h : Handle) : List (Nat × Input) → IO (Except Error (List Retained))
  | [] => pure (.ok [])
  | (rank,input) :: rest => do
    match ← checkRetained h rank input with
    | .error e => return .error e
    | .ok r => return (← checkPrefix h rest).map (r :: ·)

inductive CheckedPrefix (memory : Memory) (sdk : Deployment) (root : State) (h : Handle) :
    Index → List (Nat × Input) → List Retained → Index → Prop
  | empty (i) : CheckedPrefix memory sdk root h i [] [] i
  | next {i j k rank input rest r rs t} :
      AcceptedStep memory sdk root h i j rank input r t →
      CheckedPrefix memory sdk root h j rest rs k →
      CheckedPrefix memory sdk root h i ((rank,input) :: rest) (r :: rs) k

theorem CheckedPrefix.kept {memory sdk root h i plan rs j}
    (checked : CheckedPrefix memory sdk root h i plan rs j) :
    j.book.current.active = i.book.current.active ∧ ∀ tip ∈ i.book.tips, tip ∈ j.book.tips := by
  induction checked with
  | empty => exact ⟨rfl,fun _ member => member⟩
  | next head _ tail =>
    obtain ⟨_,_,_,_,_,_,_,active,retained,_⟩ := head
    exact ⟨tail.1.trans active,fun tip member => tail.2 tip (retained tip member)⟩

theorem checkPrefix_complete {memory sdk root h i s plan}
    (current : LiveAt memory sdk root h i s) (supply : PrefixSupply memory sdk root h plan i s) :
    At (checkPrefix h plan) s (fun out t => ∃ rs j,
      out = .ok rs ∧ LiveAt memory sdk root h j t ∧ CheckedPrefix memory sdk root h i plan rs j) := by
  induction plan generalizing i s with
  | nil => exact At.pure ⟨[],i,rfl,current,.empty i⟩
  | cons head tail ih =>
    obtain ⟨rank,input⟩ := head
    obtain ⟨_,_,step,later⟩ := supply
    simp only [checkPrefix]
    apply (checkRetained_complete current step).bind
    rintro _ t ⟨r,j,rfl,accepted⟩
    apply (ih accepted.live (later j r t accepted)).bind
    rintro _ _ ⟨rs,k,rfl,live,checked⟩
    exact At.pure ⟨r :: rs,k,rfl,live,.next accepted checked⟩

end Zcash.Validator.Historical.Proofs
