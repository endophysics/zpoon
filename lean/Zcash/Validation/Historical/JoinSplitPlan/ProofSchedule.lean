module

public import Zcash.Validation.Historical.JoinSplitPlan.PhgrMode
public import Zcash.Validation.Historical.JoinSplitPlan.LocalGroth16
public import Zcash.Validation.Historical.JoinSplitPlan.LocalPhgr
public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Primitives.Sha256.Exec
public import Zcash.Validation.Historical.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Primitives.Groth16 (SelectedSproutKey)

inductive Groth16Route where
  | native
  | standalone (key : SelectedSproutKey)
  | compare (key : SelectedSproutKey)

def Groth16Route.mode : Groth16Route → Groth16Mode
  | .native => .native
  | .standalone _ => .standalone
  | .compare _ => .compare

inductive PhgrRoute where
  | native
  | standalone (key : PHGR.SelectedKey)
  | compare (key : PHGR.SelectedKey)

def PhgrRoute.mode : PhgrRoute → PhgrMode
  | .native => .native
  | .standalone _ => .standalone
  | .compare _ => .compare

structure ProofRoute where
  groth16 : Groth16Route := .native
  phgr : PhgrRoute := .native

def ProofRoute.enabled (route : ProofRoute) : Bool :=
  decide (route.groth16.mode ≠ .native) || decide (route.phgr.mode ≠ .native)

theorem ProofRoute.enabled_of_phgr (route : ProofRoute) (selected : route.phgr.mode ≠ .native) :
    route.enabled = true := by simp [enabled, selected]

theorem ProofRoute.enabled_of_groth16 (route : ProofRoute) (selected : route.groth16.mode ≠ .native) :
    route.enabled = true := by simp [enabled, selected]

def ProofRoute.owner (route : ProofRoute) : JobKind → Groth16Mode
  | .sproutGroth16 => route.groth16.mode
  | .phgr => route.phgr.mode
  | _ => .native

def ProofRoute.external (route : ProofRoute) (job : Job) : Bool :=
  decide (route.owner job.kind ≠ .standalone)

/-- Preserve the whole inventory in native and comparison configurations.
When local ownership exists, remove only the standalone proof kinds. -/
def ProofRoute.filtersWire (route : ProofRoute) : Bool :=
  decide (route.groth16.mode = .standalone) || decide (route.phgr.mode = .standalone)

def ProofRoute.wireJobs (route : ProofRoute) (jobs : List Job) : List Job :=
  if route.filtersWire then jobs.filter route.external else jobs

def ProofRoute.wireReceipts (route : ProofRoute) (rows : List Receipt) : List Receipt :=
  if route.filtersWire then rows.filter (fun row => route.external row.job) else rows

theorem ProofRoute.wireJobs_sublist (route : ProofRoute) (jobs : List Job) :
    (route.wireJobs jobs).Sublist jobs := by
  unfold wireJobs
  split <;> simp [List.filter_sublist]

theorem ProofRoute.wireReceipts_jobs (route : ProofRoute) (rows : List Receipt) :
    (route.wireReceipts rows).map Receipt.job = route.wireJobs (rows.map Receipt.job) := by
  unfold wireReceipts wireJobs
  split <;> simp [List.filter_map, Function.comp_def]

theorem ProofRoute.external_iff (route : ProofRoute) (job : Job) :
    route.external job = true ↔ route.owner job.kind ≠ .standalone := by
  simp [external]

theorem ProofRoute.wireJobs_exact (route : ProofRoute) (jobs : List Job) :
    route.wireJobs jobs = jobs.filter route.external := by
  unfold wireJobs
  split
  · rfl
  · rename_i unfiltered
    symm
    apply List.filter_eq_self.mpr
    intro j _
    apply (route.external_iff j).2
    intro stand
    cases kind : j.kind <;> simp [owner, kind] at stand
    · simp [filtersWire, stand] at unfiltered
    · simp [filtersWire, stand] at unfiltered

theorem ProofRoute.wireReceipts_exact (route : ProofRoute) (rows : List Receipt) :
    route.wireReceipts rows = rows.filter (fun row => route.external row.job) := by
  unfold wireReceipts
  split
  · rfl
  · rename_i unfiltered
    symm
    apply List.filter_eq_self.mpr
    intro row _
    have projected := route.wireJobs_exact [row.job]
    unfold wireJobs at projected
    rw [if_neg unfiltered] at projected
    by_contra h
    simp [show route.external row.job = false by simpa using h] at projected

theorem ProofRoute.wire_no_phgr {route : ProofRoute} {jobs : List Job} {job : Job}
    (selected : route.phgr.mode = .standalone) (listed : job ∈ route.wireJobs jobs) : job.kind ≠ .phgr := by
  rw [route.wireJobs_exact] at listed
  intro phgr
  have keep := (route.external_iff job).1 (List.mem_filter.mp listed).2
  exact keep (by simp [owner, phgr, selected])

theorem ProofRoute.wireJobs_eq_nil_iff {route : ProofRoute} {jobs : List Job} :
    route.wireJobs jobs = [] ↔ ∀ job ∈ jobs, route.owner job.kind = .standalone := by
  rw [route.wireJobs_exact]
  constructor
  · intro empty job member
    by_contra keep
    have := List.mem_filter.mpr ⟨member, (route.external_iff job).2 keep⟩
    rw [empty] at this
    exact List.not_mem_nil this
  · intro covered
    cases h : jobs.filter route.external with
    | nil => rfl
    | cons job rest =>
      have mem : job ∈ jobs.filter route.external := h.symm ▸ List.mem_cons_self
      obtain ⟨listed, external⟩ := List.mem_filter.mp mem
      exact False.elim ((route.external_iff job).1 external (covered job listed))

theorem ProofRoute.wireJobs_hybrid {route : ProofRoute} {jobs : List Job}
    (groth : route.groth16.mode = .standalone) (phgr : route.phgr.mode ≠ .standalone)
    (covered : ∀ job ∈ jobs, job.kind = .phgr ∨ job.kind = .sproutGroth16) :
    route.wireJobs jobs = jobs.filter (fun job => job.kind == .phgr) := by
  rw [route.wireJobs_exact]
  apply List.filter_congr
  intro job member
  rcases covered job member with kind | kind
  · rw [(route.external_iff job).2 (by simpa [owner, kind]), kind]
    rfl
  · have off : route.external job = false := by simp [external, owner, kind, groth]
    rw [off, kind]
    rfl

/-- This compatibility row is built only after local verification. In
comparison the positive native row must be equal to it, including the
original observation and all occurrence coordinates. -/
def ProofCall.localReceipt (call : ProofCall) : Receipt :=
  { job := call.job, ok := true, code := .ok, sigops := 0, merkleRoot := none,
    mutated := false, sproutRoot := none, sproutFrontier := none, saplingRoot := none,
    saplingFrontier := none, anchorTrace := [], history := none, recoveredOutputs := [],
    proofs := 1, spendSignatures := 0, bindingSignatures := 0, sproutProof := some call.observation }

private def ProofCall.nativeRefusal (call : ProofCall) : Receipt :=
  let code := if call.job.kind = .phgr then NativeCode.phgr else .sproutGroth16
  { call.localReceipt with ok := false, code := code, sproutProof := none }

/-- Do not coalesce occurrences even when proof bytes are identical. -/
def Inventory.selectedProofCalls (inventory : Inventory) (route : ProofRoute) : List ProofCall :=
  inventory.flatMap fun tx => tx.proofs.filter (fun call => decide (route.owner call.job.kind ≠ .native))

def Inventory.phgrCalls (inventory : Inventory) : List ProofCall :=
  inventory.flatMap fun tx => tx.proofs.filter (fun call => decide (call.input.revision = .phgr))

def Inventory.groth16Calls (inventory : Inventory) : List ProofCall :=
  inventory.flatMap fun tx => tx.proofs.filter (fun call => decide (call.input.revision = .groth16))

private inductive ProofStep where
  | external (receipt : Receipt)
  | local (call : ProofCall) (native : Option Bool)

private def finishProof (call : ProofCall) (native : Option Bool) (checked : Except ε Unit)
    (invalid : ε → Error) (disagreement : Error) : Except Error Receipt :=
  match checked with
  | .ok () => if native = some false then .error disagreement else .ok call.localReceipt
  | .error reason => if native = some true then .error disagreement else .error (invalid reason)

private def ProofRoute.check (route : ProofRoute) (call : ProofCall) (native : Option Bool) : Except Error Receipt :=
  let tx := call.job.txIndex
  let js := call.job.joinSplitIndex
  match call.job.kind with
  | .phgr =>
    match route.phgr with
    | .native => .error .receipt
    | .standalone key | .compare key => finishProof call native (call.checkPhgr key)
        (fun reason => .localPhgrInvalid tx js (reprStr reason)) (.localPhgrDisagreement tx js)
  | .sproutGroth16 =>
    match route.groth16 with
    | .native => .error .receipt
    | .standalone key | .compare key => finishProof call native (call.checkGroth16 key)
        (fun reason => .localGroth16Invalid tx js (reprStr reason)) (.localGroth16Disagreement tx js)
  | _ => .error .receipt

private def ProofStep.check (route : ProofRoute) : ProofStep → Except Error Receipt
  | .external row => .ok row
  | .local call native => route.check call native

private def ProofStep.continues : ProofStep → Bool
  | .external row => row.ok
  | .local _ native => decide (native ≠ some false)

/-- Bind precisely the reached prefix before evaluating any local verdict.
A terminal external refusal cannot be followed by extra receipts or by an
evaluation of later proof calls. A comparison refusal is evaluated locally
only after the exact native refusal at that slot was bound. -/
private def bindProofs (prepared : Prepared) (route : ProofRoute) :
    List Job → List ProofCall → List Receipt → Except Error (List ProofStep)
  | [], [], [] => .ok []
  | [], _, _ => .error .receipt
  | job :: jobs, calls, supplied =>
    if route.owner job.kind = .native then
      match supplied with
      | [] => .error .receipt
      | row :: rest =>
        if successfulReceiptFor prepared job row then
          (bindProofs prepared route jobs calls rest).map (.external row :: ·)
        else if rest = [] ∧ failedReceiptFor job row = true then .ok [.external row]
        else .error .receipt
    else
      match calls with
      | [] => .error .receipt
      | call :: tail =>
        if call.job ≠ job then .error .receipt
        else if route.owner job.kind = .compare then
          match supplied with
          | [] => .error .receipt
          | row :: rest =>
            if row = call.localReceipt then
              (bindProofs prepared route jobs tail rest).map (.local call (some true) :: ·)
            else if row = call.nativeRefusal ∧ rest = [] then .ok [.local call (some false)]
            else .error (.proof job.txIndex job.joinSplitIndex)
        else
          (bindProofs prepared route jobs tail supplied).map (.local call none :: ·)

@[no_expose] def ProofRoute.normalizeCalls (route : ProofRoute) (prepared : Prepared)
    (jobs : List Job) (calls : List ProofCall) (supplied : List Receipt) : Except Error (List Receipt) := do
  let steps ← bindProofs prepared route jobs calls supplied
  steps.mapM (ProofStep.check route)

/-- Jobs after state and signature filtering, but before filtering either
Sprout proof kind. Restore the original interleaving in a single pass;
normalizing one proof kind after another can misorder refusals. -/
@[no_expose] def ProofRoute.normalize (route : ProofRoute) (scope : MixedBlockValidation.Prepared)
    (jobs : List Job) (supplied : List Receipt) : Except Error (List Receipt) :=
  if route.enabled then do
    let inventory ← plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection
    route.normalizeCalls scope.prepared jobs (inventory.selectedProofCalls route) supplied
  else .ok supplied

/-- Original local membership and independently checked equations, before
any provider effects or received rows are assumed. -/
def ProofCall.SelectedEquation (call : ProofCall) : Prop :=
  (call.job.kind = .phgr → call.LocalPhgr) ∧ (call.job.kind = .sproutGroth16 → call.LocalGroth16)

structure ProofRoute.Rows (route : ProofRoute) (prepared : Prepared) (jobs : List Job)
    (calls : List ProofCall) (rows : List Receipt) : Prop where
  shapes : ExactNativeReceiptShapes prepared jobs rows
  slots : rows.filter (fun row => decide (route.owner row.job.kind ≠ .native)) = calls.map ProofCall.localReceipt
  equations : ∀ call ∈ calls, call.SelectedEquation

/-- Independent source obligations for a fully positive normalization. -/
inductive ProofRoute.Source (scope : MixedBlockValidation.Prepared) (jobs : List Job) :
    ProofRoute → List Receipt → List Receipt → Prop where
  | native {route} (disabled : route.enabled = false) (rows) : Source scope jobs route rows rows
  | selected {route inventory rows} (enabled : route.enabled = true)
      (planned : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory)
      (source : route.Rows scope.prepared jobs (inventory.selectedProofCalls route) rows) :
      Source scope jobs route (route.wireReceipts rows) rows

/-- Verification of every covered original plan row of this prepared block. -/
def PhgrVerified (scope : MixedBlockValidation.Prepared) : Prop :=
  ∃ inventory, plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory ∧
    ∀ row ∈ inventory.phgrCalls, row.LocalPhgr

def Groth16Verified (scope : MixedBlockValidation.Prepared) : Prop :=
  ∃ inventory, plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory ∧
    ∀ row ∈ inventory.groth16Calls, row.LocalGroth16

private theorem finishProof_success {call : ProofCall} {native checked invalid disagreement row}
    (done : finishProof (ε := ε) call native checked invalid disagreement = .ok row) :
    checked = .ok () ∧ native ≠ some false ∧ row = call.localReceipt := by
  cases checked with
  | error err => simp only [finishProof] at done; split at done <;> cases done
  | ok checked =>
    cases checked
    by_cases refused : native = some false
    · simp [finishProof, refused] at done
    · have eq : call.localReceipt = row := by simpa [finishProof, refused] using done
      exact ⟨rfl, refused, eq.symm⟩

private theorem ProofRoute.check_success (route : ProofRoute) {call native row}
    (done : route.check call native = .ok row) :
    native ≠ some false ∧ row = call.localReceipt ∧ call.SelectedEquation := by
  cases kind : call.job.kind <;> simp only [ProofRoute.check, kind] at done <;> try cases done
  · cases h : route.phgr <;> simp only [h] at done
    · cases done
    all_goals
      obtain ⟨checked, positive, exactRow⟩ := finishProof_success done
      exact ⟨positive, exactRow, fun _ => ProofCall.checkPhgr_iff.mp checked, by simp [kind]⟩
  · cases h : route.groth16 <;> simp only [h] at done
    · cases done
    all_goals
      obtain ⟨checked, positive, exactRow⟩ := finishProof_success done
      exact ⟨positive, exactRow, by simp [kind], fun _ => ProofCall.checkGroth16_iff.mp checked⟩

private theorem ProofRoute.check_complete (route : ProofRoute) {call native}
    (owner : route.owner call.job.kind ≠ .native) (valid : call.SelectedEquation)
    (positive : native ≠ some false) : route.check call native = .ok call.localReceipt := by
  cases kind : call.job.kind <;> simp only [ProofRoute.owner, kind] at owner <;> try contradiction
  · have eq := valid.1 kind
    cases h : route.phgr with
    | native => exact False.elim (owner (by rw [h]; rfl))
    | standalone key | compare key =>
      simp [ProofRoute.check, kind, h, finishProof, (ProofCall.checkPhgr_iff (key := key)).mpr eq, positive]
  · have eq := valid.2 kind
    cases h : route.groth16 with
    | native => exact False.elim (owner (by rw [h]; rfl))
    | standalone key | compare key =>
      simp [ProofRoute.check, kind, h, finishProof, (ProofCall.checkGroth16_iff (key := key)).mpr eq, positive]

private theorem mapped_cons {x : Except Error (List ProofStep)} {head bound}
    (success : x.map (head :: ·) = .ok bound) :
    ∃ tail, x = .ok tail ∧ bound = head :: tail := by
  cases x with
  | error err => cases success
  | ok tail => exact ⟨tail, rfl, (Except.ok.inj success).symm⟩

private def ProofStep.wire : ProofStep → Option Receipt
  | .external row => some row
  | .local call (some true) => some call.localReceipt
  | .local call (some false) => some call.nativeRefusal
  | .local _ none => none

private theorem ProofStep.wire_positive {s : ProofStep} {r : Receipt}
    (positive : s.continues = true) (wire : s.wire = some r) : r.ok = true := by
  cases s with
  | external row => exact (Option.some.inj wire) ▸ positive
  | «local» call result =>
    cases result with
    | none => cases wire
    | some result =>
      cases result with
      | false => cases positive
      | true => cases Option.some.inj wire; rfl

private def ProofStep.keepsWire (route : ProofRoute) : ProofStep → Prop
  | .external row => route.external row.job = true
  | .local call native => route.external call.job = native.isSome

private structure BoundFacts (route : ProofRoute) (calls : List ProofCall)
    (supplied : List Receipt) (steps : List ProofStep) : Prop where
  wire : steps.filterMap ProofStep.wire = supplied
  ownership : ∀ step ∈ steps, step.keepsWire route
  allReached : (∀ s ∈ steps, s.continues = true) →
    ∀ call ∈ calls, ∃ decision, ProofStep.local call decision ∈ steps
  terminal : ∀ r, ProofStep.external r ∈ steps → r.ok = false →
    supplied.getLast? = some r ∧ steps.getLast? = some (.external r)

private theorem BoundFacts.consLocal {route calls supplied steps call native}
    (last : BoundFacts route calls supplied steps) (keep : route.external call.job = native.isSome) :
    BoundFacts route (call :: calls) ((ProofStep.local call native).wire.toList ++ supplied) (.local call native :: steps) := by
  have reached {call' : ProofCall} (member : call' ∈ call :: calls)
      (positive : ∀ s ∈ .local call native :: steps, ProofStep.continues s = true) :
      ∃ decision, ProofStep.local call' decision ∈ .local call native :: steps := by
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨native, List.mem_cons_self⟩
    · obtain ⟨decision, found⟩ := last.allReached (fun s mem => positive s (List.mem_cons_of_mem _ mem)) call' later
      exact ⟨decision, List.mem_cons_of_mem _ found⟩
  refine ⟨?_, ?_, fun p _ mem => reached mem p, ?_⟩
  · cases w : (ProofStep.local call native).wire <;> simp [w, last.wire]
  · intro s mem
    exact (List.mem_cons.mp mem).elim (fun h => h.symm ▸ keep) (last.ownership s)
  · intro r member refused
    have later : ProofStep.external r ∈ steps := by simpa using member
    obtain ⟨original, final⟩ := last.terminal r later refused
    cases w : (ProofStep.local call native).wire <;> simp [w, original, List.getLast?_cons, final]

private theorem BoundFacts.consExternal {route calls supplied steps row}
    (last : BoundFacts route calls supplied steps) (ok : row.ok = true)
    (keep : route.external row.job = true) :
    BoundFacts route calls (row :: supplied) (.external row :: steps) := by
  refine ⟨by simp [ProofStep.wire, last.wire], ?_, ?_, ?_⟩
  · intro s mem
    exact (List.mem_cons.mp mem).elim (fun h => h.symm ▸ keep) (last.ownership s)
  · intro positive call member
    obtain ⟨decision, later⟩ := last.allReached (fun s mem => positive s (List.mem_cons_of_mem _ mem)) call member
    exact ⟨decision, List.mem_cons_of_mem _ later⟩
  · intro r member refused
    rcases List.mem_cons.mp member with same | later
    · cases ProofStep.external.inj same
      simp [ok] at refused
    · obtain ⟨original, final⟩ := last.terminal r later refused
      exact ⟨by simp [List.getLast?_cons, original], by simp [List.getLast?_cons, final]⟩

private theorem bindFacts {prepared route jobs calls supplied steps}
    (bound : bindProofs prepared route jobs calls supplied = .ok steps) : BoundFacts route calls supplied steps := by
  induction jobs generalizing calls supplied steps with
  | nil =>
    cases calls <;> cases supplied <;> cases bound
    exact ⟨rfl, by simp, by simp, by simp⟩
  | cons job jobs ih =>
    by_cases native : route.owner job.kind = .native
    · cases supplied with
      | nil => simp [bindProofs, native] at bound
      | cons row rest =>
        simp only [bindProofs, native, ↓reduceIte] at bound
        split at bound
        · rename_i good
          obtain ⟨tail, done, rfl⟩ := mapped_cons bound
          simp only [successfulReceiptFor, Bool.and_eq_true] at good
          have same : row.job = job := by
            simpa only [decide_eq_true_eq] using good.1.1.1.1
          have keep : route.external row.job = true := by simp [ProofRoute.external, same, native]
          exact (ih done).consExternal good.1.1.1.2 keep
        · split at bound
          · rename_i terminal
            obtain ⟨rfl, failure⟩ := terminal
            cases Except.ok.inj bound
            have bad : row.ok = false := by
              cases ok : row.ok
              · rfl
              · simp [failedReceiptFor, ok] at failure
            have same : row.job = job := by
              simp only [failedReceiptFor, Bool.and_eq_true] at failure
              simpa only [decide_eq_true_eq] using failure.1.1
            refine ⟨rfl, ?_, ?_, ?_⟩
            · intro s mem
              have isRow : s = .external row := by simpa using mem
              subst s
              simp [ProofStep.keepsWire, ProofRoute.external, same, native]
            · intro positive
              have impossible := positive (.external row) List.mem_cons_self
              simp [ProofStep.continues, bad] at impossible
            · intro r member _
              have same : r = row := ProofStep.external.inj (by simpa using member)
              subst r
              exact ⟨rfl, rfl⟩
          · cases bound
    · cases calls with
      | nil => simp [bindProofs, native] at bound
      | cons call calls =>
        by_cases same : call.job = job
        · by_cases compare : route.owner job.kind = .compare
          · have keep : route.external call.job = true := by simp [ProofRoute.external, same, compare]
            cases supplied with
            | nil => simp [bindProofs, native, same, compare] at bound
            | cons row rest =>
              simp only [bindProofs] at bound
              rw [if_neg native, if_neg (not_not_intro same), if_pos compare] at bound
              split at bound
              · rename_i attached
                obtain ⟨tail, done, rfl⟩ := mapped_cons bound
                subst row
                exact (ih done).consLocal (native := some true) keep
              · split at bound
                · rename_i stop
                  obtain ⟨rfl, rfl⟩ := stop
                  cases Except.ok.inj bound
                  exact ⟨rfl, by simpa [ProofStep.keepsWire], by simp [ProofStep.continues], by simp⟩
                · cases bound
          · simp only [bindProofs] at bound
            rw [ite_eq_right native, ite_eq_right (not_not_intro same), ite_eq_right compare] at bound
            obtain ⟨tail, done, rfl⟩ := mapped_cons bound
            have off : route.external call.job = false := by
              unfold ProofRoute.external
              rw [same]
              cases h : route.owner job.kind <;> simp_all
            exact (ih done).consLocal (native := none) off
        · simp [bindProofs, native, same] at bound

private theorem checkFacts {route : ProofRoute} {steps : List ProofStep} {rows : List Receipt}
    (done : steps.mapM (ProofStep.check route) = .ok rows) :
    (rows.all Receipt.ok = true → (∀ step ∈ steps, ProofStep.continues step = true) ∧
      (∀ call native, .local call native ∈ steps → call.SelectedEquation)) ∧
    ∀ r ∈ rows, r.ok = false → .external r ∈ steps := by
  induction steps generalizing rows with
  | nil =>
    have same : [] = rows := by simpa [List.mapM_nil, pure, Except.pure] using done
    subst rows
    simp
  | cons step tail ih =>
    cases head : step.check route with
    | error err => simp [List.mapM_cons, head, bind, Except.bind] at done
    | ok row =>
      cases next : tail.mapM (ProofStep.check route) with
      | error err => simp [List.mapM_cons, head, next, bind, Except.bind] at done
      | ok rest =>
        have same : row :: rest = rows := by
          simpa [List.mapM_cons, head, next, bind, Except.bind, pure, Except.pure] using done
        subst rows
        obtain ⟨posTail, refusedTail⟩ := ih next
        cases step with
        | external r =>
          cases Except.ok.inj head
          refine ⟨?_, ?_⟩
          · simp only [List.all_cons, Bool.and_eq_true]
            rintro ⟨ok, allOk⟩
            obtain ⟨cont, eqs⟩ := posTail allOk
            exact ⟨fun s mem => (List.mem_cons.mp mem).elim (fun h => h.symm ▸ ok) (cont s),
              fun c n mem => eqs c n (by simpa using mem)⟩
          · intro refused member bad
            exact (List.mem_cons.mp member).elim (fun h => h.symm ▸ List.mem_cons_self)
              (fun h => List.mem_cons_of_mem _ (refusedTail refused h bad))
        | «local» call native =>
          obtain ⟨good, rfl, equation⟩ := route.check_success head
          refine ⟨?_, ?_⟩
          · simp only [List.all_cons, Bool.and_eq_true]
            rintro ⟨_, positive⟩
            obtain ⟨cont, eqs⟩ := posTail positive
            constructor
            · intro s mem
              rcases List.mem_cons.mp mem with rfl | later
              · simpa [ProofStep.continues] using good
              · exact cont s later
            · intro c n mem
              rcases List.mem_cons.mp mem with same | later
              · cases (ProofStep.local.inj same).1
                exact equation
              · exact eqs c n later
          · intro refused member bad
            rcases List.mem_cons.mp member with rfl | later
            · cases bad
            · exact List.mem_cons_of_mem _ (refusedTail refused later bad)

private theorem checkWire {route : ProofRoute} {steps : List ProofStep} {rows : List Receipt}
    (done : steps.mapM (ProofStep.check route) = .ok rows)
    (aligned : ∀ s ∈ steps, s.keepsWire route) :
    steps.filterMap ProofStep.wire = rows.filter (fun row => route.external row.job) := by
  induction steps generalizing rows with
  | nil => cases Except.ok.inj done; rfl
  | cons step steps ih =>
    cases head : step.check route with
    | error err => simp [List.mapM_cons, head, bind, Except.bind] at done
    | ok row =>
      cases tail : steps.mapM (ProofStep.check route) with
      | error err => simp [List.mapM_cons, head, tail, bind, Except.bind] at done
      | ok rest =>
        have same : row :: rest = rows := by
          simpa [List.mapM_cons, head, tail, bind, Except.bind, pure, Except.pure] using done
        subst rows
        have keeps := aligned step List.mem_cons_self
        have later := ih tail (fun s mem => aligned s (List.mem_cons_of_mem _ mem))
        cases step with
        | external got =>
          cases Except.ok.inj head
          exact by simp [ProofStep.wire, ProofStep.keepsWire] at keeps
                   simp [ProofStep.wire, later, keeps]
        | «local» call native =>
          obtain ⟨positive, rfl, _⟩ := route.check_success head
          cases native with
          | none => simpa [ProofStep.wire, later, show route.external call.job = false from keeps, ProofCall.localReceipt]
          | some native =>
            cases native
            · exact False.elim (positive rfl)
            · have keep : route.external call.job = true := keeps
              simpa [ProofStep.wire, later, keep, ProofCall.localReceipt]

theorem ProofRoute.normalizeCalls_wire {route : ProofRoute} {prepared jobs calls supplied rows}
    (done : route.normalizeCalls prepared jobs calls supplied = .ok rows) :
    supplied = route.wireReceipts rows := by
  cases bound : bindProofs prepared route jobs calls supplied with
  | error err => simp [normalizeCalls, bound, bind, Except.bind] at done
  | ok steps =>
    have checks : steps.mapM (ProofStep.check route) = .ok rows := by
      simpa [normalizeCalls, bound, bind, Except.bind] using done
    have facts := bindFacts bound
    rw [← facts.wire, route.wireReceipts_exact, checkWire checks facts.ownership]

/-- Every successful normalization retains the exact external rows, including
comparison observations and the external terminal refusal if present. -/
theorem ProofRoute.normalize_wire {route : ProofRoute} {scope jobs supplied rows}
    (done : route.normalize scope jobs supplied = .ok rows) : supplied = route.wireReceipts rows := by
  by_cases enabled : route.enabled = true
  · cases made : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection with
    | error err => simp [normalize, enabled, made, bind, Except.bind] at done
    | ok inventory =>
      simp only [normalize, enabled, ↓reduceIte, made, bind, Except.bind] at done
      exact normalizeCalls_wire done
  · have off : route.filtersWire = false := by
      unfold filtersWire
      unfold ProofRoute.enabled at enabled
      cases g : route.groth16.mode <;> cases p : route.phgr.mode <;> simp_all
    simpa [normalize, enabled, wireReceipts, off] using done

private theorem normalizedFacts {route : ProofRoute} {prepared jobs calls supplied rows}
    (done : route.normalizeCalls prepared jobs calls supplied = .ok rows) :
    (rows.all Receipt.ok = true → supplied.all Receipt.ok = true ∧ ∀ call ∈ calls, call.SelectedEquation) ∧
    ∀ row ∈ rows, row.ok = false → supplied.getLast? = some row ∧ rows.getLast? = some row := by
  cases bound : bindProofs prepared route jobs calls supplied with
  | error err => simp [ProofRoute.normalizeCalls, bound, bind, Except.bind] at done
  | ok steps =>
    have checks : steps.mapM (ProofStep.check route) = .ok rows := by
      simpa [ProofRoute.normalizeCalls, bound, bind, Except.bind] using done
    have facts := bindFacts bound
    obtain ⟨positive, external⟩ := checkFacts checks
    refine ⟨?_, ?_⟩
    · intro full
      obtain ⟨keepsGoing, verified⟩ := positive full
      constructor
      · rw [← facts.wire, List.all_eq_true]
        intro row member
        obtain ⟨step, reached, wire⟩ := List.mem_filterMap.mp member
        exact ProofStep.wire_positive (keepsGoing step reached) wire
      · intro call member
        obtain ⟨native, reached⟩ := facts.allReached keepsGoing call member
        exact verified call native reached
    · intro r member refused
      obtain ⟨original, last⟩ := facts.terminal r (external r member refused) refused
      refine ⟨original, ?_⟩
      obtain ⟨earlier, rfl⟩ := List.getLast?_eq_some_iff.mp last
      cases before : earlier.mapM (ProofStep.check route) with
      | error err => simp [List.mapM_append, before, bind, Except.bind] at checks
      | ok head =>
        have same : head ++ [r] = rows := by
          simpa [List.mapM_append, before, ProofStep.check, bind, Except.bind, pure, Except.pure] using checks
        exact List.getLast?_eq_some_iff.mpr ⟨head, same.symm⟩

theorem ProofRoute.normalize_positive {route : ProofRoute} {scope jobs supplied rows}
    (done : route.normalize scope jobs supplied = .ok rows) (positive : rows.all Receipt.ok = true) :
    supplied.all Receipt.ok = true := by
  unfold normalize at done
  split at done
  · cases made : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection with
    | error err => simp [made, bind, Except.bind] at done
    | ok inventory =>
      simp only [made, bind, Except.bind] at done
      exact ((normalizedFacts done).1 positive).1
  · exact (Except.ok.inj done).symm ▸ positive

/-- A passed-through refusal is the original terminal external row. Comparison
negatives become a local candidate rejection or a provider disagreement, not
an invented positive in a continued schedule. -/
theorem ProofRoute.normalize_terminal {route : ProofRoute} {scope jobs supplied rows r}
    (enabled : route.enabled = true) (done : route.normalize scope jobs supplied = .ok rows)
    (member : r ∈ rows) (refused : r.ok = false) :
    supplied.getLast? = some r ∧ rows.getLast? = some r := by
  cases made : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection with
  | error err => simp [normalize, enabled, made, bind, Except.bind] at done
  | ok inventory =>
    simp only [normalize, enabled, ↓reduceIte, made, bind, Except.bind] at done
    exact (normalizedFacts done).2 r member refused

private theorem ProofRoute.normalize_selected (route : ProofRoute) {scope jobs supplied rows}
    (enabled : route.enabled = true) (done : route.normalize scope jobs supplied = .ok rows)
    (positive : rows.all Receipt.ok = true) :
    ∃ inventory, plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory ∧
      ∀ call ∈ inventory.selectedProofCalls route, call.SelectedEquation := by
  cases made : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection with
  | error err => simp [normalize, enabled, made, bind, Except.bind] at done
  | ok inventory =>
    simp only [normalize, enabled, ↓reduceIte, made, bind, Except.bind] at done
    exact ⟨inventory, rfl, ((normalizedFacts done).1 positive).2⟩

theorem ProofRoute.normalize_phgrVerified (route : ProofRoute) {scope jobs supplied rows}
    (selected : route.phgr.mode ≠ .native) (done : route.normalize scope jobs supplied = .ok rows)
    (positive : rows.all Receipt.ok = true) : PhgrVerified scope := by
  obtain ⟨inventory, made, eqs⟩ := route.normalize_selected (route.enabled_of_phgr selected) done positive
  refine ⟨inventory, made, ?_⟩
  intro call listed
  obtain ⟨tx, member, proof⟩ := List.mem_flatMap.mp listed
  obtain ⟨inTx, revision⟩ := List.mem_filter.mp proof
  have revision : call.input.revision = .phgr := of_decide_eq_true revision
  have kind : call.job.kind = .phgr := by rw [(proof_source made member inTx).2.2.1, revision]; rfl
  exact (eqs call (List.mem_flatMap.mpr ⟨tx, member, List.mem_filter.mpr
    ⟨inTx, by simp [ProofRoute.owner, kind, selected]⟩⟩)).1 kind

theorem ProofRoute.normalize_groth16Verified (route : ProofRoute) {scope jobs supplied rows}
    (selected : route.groth16.mode ≠ .native) (done : route.normalize scope jobs supplied = .ok rows)
    (positive : rows.all Receipt.ok = true) : Groth16Verified scope := by
  obtain ⟨inventory, made, eqs⟩ := route.normalize_selected (route.enabled_of_groth16 selected) done positive
  refine ⟨inventory, made, ?_⟩
  intro call listed
  obtain ⟨tx, member, proof⟩ := List.mem_flatMap.mp listed
  obtain ⟨inTx, revision⟩ := List.mem_filter.mp proof
  have revision : call.input.revision = .groth16 := of_decide_eq_true revision
  have kind : call.job.kind = .sproutGroth16 := by rw [(proof_source made member inTx).2.2.1, revision]; rfl
  exact (eqs call (List.mem_flatMap.mpr ⟨tx, member, List.mem_filter.mpr
    ⟨inTx, by simp [ProofRoute.owner, kind, selected]⟩⟩)).2 kind

theorem PhgrVerified.proof {scope : MixedBlockValidation.Prepared} {inventory tx row}
    (verified : PhgrVerified scope)
    (planned : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory)
    (selected : tx ∈ inventory) (member : row ∈ tx.proofs) (covered : row.input.revision = .phgr) :
    row.LocalPhgr := by
  obtain ⟨_, found, checked⟩ := verified
  cases Except.ok.inj (found.symm.trans planned)
  exact checked row (List.mem_flatMap.mpr ⟨tx, selected, List.mem_filter.mpr ⟨member, by rw [covered]; rfl⟩⟩)

theorem PhgrVerified.atOccurrence {scope : MixedBlockValidation.Prepared} {sha blake cursor site}
    (verified : PhgrVerified scope)
    (source : MixedBlockProjection.Source sha blake cursor scope.commitments.projection)
    (member : site ∈ SproutSource.fromOriginal scope.commitments.projection)
    (covered : Description.revision site.description = .phgr) :
    ∃ (tx : TransactionCalls) (row : ProofCall), row.site = site ∧
      row.OriginalPhgr tx.authorization scope.prepared.era scope.commitments.projection cursor.bytes := by
  obtain ⟨inventory, planned, equations⟩ := verified
  obtain ⟨tx, selected, row, inTx, same⟩ := select_source source planned member
  obtain ⟨_, _, _, _, _, _, revision, _⟩ := proof_bytes_source source planned selected inTx
  have revision := revision.trans (same.symm ▸ covered)
  exact ⟨tx, row, same, originalPhgr_of_plan source planned selected inTx
    (PhgrVerified.proof ⟨inventory, planned, equations⟩ planned selected inTx revision)⟩

theorem Groth16Verified.proof {scope : MixedBlockValidation.Prepared} {inventory tx row}
    (verified : Groth16Verified scope)
    (planned : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory)
    (selected : tx ∈ inventory) (member : row ∈ tx.proofs) (covered : row.input.revision = .groth16) :
    row.LocalGroth16 := by
  obtain ⟨_, found, checked⟩ := verified
  cases Except.ok.inj (found.symm.trans planned)
  exact checked row (List.mem_flatMap.mpr ⟨tx, selected, List.mem_filter.mpr ⟨member, by rw [covered]; rfl⟩⟩)

private theorem ProofRoute.Rows.check {route : ProofRoute} {prepared jobs calls rows}
    (source : route.Rows prepared jobs calls rows) :
    ∃ steps, bindProofs prepared route jobs calls (route.wireReceipts rows) = .ok steps ∧
      steps.mapM (ProofStep.check route) = .ok rows := by
  induction jobs generalizing calls rows with
  | nil =>
    cases rows with
    | cons => exact False.elim source.shapes
    | nil =>
      cases calls with
      | cons =>
        have slots := source.slots
        simp at slots
      | nil => exact ⟨[], by simp [wireReceipts_exact, bindProofs], rfl⟩
  | cons job jobs ih =>
    cases rows with
    | nil => exact False.elim source.shapes
    | cons row rest =>
      obtain ⟨⟨shape, tailShapes⟩, slots, eqs⟩ := source
      have atJob : row.job = job := shape.1.1
      by_cases native : route.owner job.kind = .native
      · have keep : route.external job = true := (route.external_iff job).2 (by rw [native]; decide)
        have tail : route.Rows prepared jobs calls rest := by
          refine ⟨tailShapes, ?_, eqs⟩
          simpa [List.filter_cons, atJob, native] using slots
        obtain ⟨steps, bound, checks⟩ := ih tail
        refine ⟨.external row :: steps, ?_, by
          simp [List.mapM_cons, ProofStep.check, checks, bind, Except.bind, pure, Except.pure]⟩
        simp [wireReceipts_exact route (row :: rest), ← wireReceipts_exact route rest, atJob, keep,
          bindProofs, native, shape.successful, bound, Except.map]
      · cases calls with
        | nil => simp [List.filter_cons, atJob, native] at slots
        | cons call calls =>
          have aligned :
              row :: rest.filter (fun r => decide (route.owner r.job.kind ≠ .native)) =
                call.localReceipt :: calls.map ProofCall.localReceipt := by
            simpa [List.filter_cons, atJob, native] using slots
          have selected := List.cons.inj aligned
          have localJob : call.job = job := (congrArg Receipt.job selected.1).symm.trans atJob
          have localOk := eqs call List.mem_cons_self
          have active : route.owner call.job.kind ≠ .native := by simpa only [localJob] using native
          obtain ⟨steps, bound, checks⟩ := ih
            ⟨tailShapes, selected.2, fun c mem => eqs c (List.mem_cons_of_mem _ mem)⟩
          by_cases compare : route.owner job.kind = .compare
          · have keep : route.external job = true := (route.external_iff job).2 (by rw [compare]; decide)
            refine ⟨.local call (some true) :: steps, ?_, ?_⟩
            · rw [wireReceipts_exact route (row :: rest), List.filter_cons, atJob, if_pos keep,
                ← wireReceipts_exact route rest]
              simp [bindProofs, native, localJob, compare, selected.1, bound, Except.map]
            · simp [List.mapM_cons, ProofStep.check, route.check_complete active localOk (by simp : some true ≠ some false),
                checks, bind, Except.bind, pure, Except.pure, selected.1]
          · have off : route.external job = false := by
              unfold ProofRoute.external
              cases h : route.owner job.kind <;> simp_all
            refine ⟨.local call none :: steps, ?_, ?_⟩
            · rw [wireReceipts_exact route (row :: rest), List.filter_cons, atJob, off, if_neg Bool.false_ne_true,
                ← wireReceipts_exact route rest]
              simp [bindProofs, native, localJob, compare, bound, Except.map]
            · simp [List.mapM_cons, ProofStep.check, route.check_complete active localOk (by simp : (none : Option Bool) ≠ some false),
                checks, bind, Except.bind, pure, Except.pure, selected.1]

theorem ProofRoute.Source.complete {scope jobs route supplied rows} (source : Source scope jobs route supplied rows) :
    route.normalize scope jobs supplied = .ok rows := by
  cases source with
  | native disabled _ => simp [normalize, disabled]
  | selected enabled planned source =>
    obtain ⟨steps, bound, checked⟩ := source.check
    simpa [normalize, normalizeCalls, enabled, planned, bound, bind, Except.bind] using checked

theorem ProofRoute.Source.wire {scope jobs route supplied rows} (source : Source scope jobs route supplied rows) :
    supplied = route.wireReceipts rows := by
  cases source with
  | native disabled _ =>
    have h : route.filtersWire = false := by
      unfold filtersWire
      unfold enabled at disabled
      cases g : route.groth16.mode <;> cases p : route.phgr.mode <;> simp_all
    simp [wireReceipts, h]
  | selected => rfl

end Zcash.Validation.Historical.JoinSplitPlan
