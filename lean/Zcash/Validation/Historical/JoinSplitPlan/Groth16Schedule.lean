module

public import Zcash.Validation.Historical.JoinSplitPlan.Groth16Mode
public import Zcash.Validation.Historical.JoinSplitPlan.LocalGroth16
public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Primitives.Blake2b256.Exec
public import Zcash.Primitives.Sha256.Exec

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Primitives.Groth16 (SelectedSproutKey)

/-- The selected cache is required precisely for the two local routes. -/
inductive Groth16Route where
  | native
  | standalone (key : SelectedSproutKey)
  | compare (key : SelectedSproutKey)

def Groth16Route.mode : Groth16Route → Groth16Mode
  | .native => .native
  | .standalone _ => .standalone
  | .compare _ => .compare

def Groth16Route.key : Groth16Route → Option SelectedSproutKey
  | .native => none
  | .standalone key | .compare key => some key

/-- An internal compatibility row, not a native-verifier verdict. Its only
producer in the local schedule is `ProofCall.verifyForSchedule`. -/
def ProofCall.localReceipt (call : ProofCall) : Receipt :=
  { job := call.job, ok := true, code := .ok, sigops := 0, merkleRoot := none,
    mutated := false, sproutRoot := none, sproutFrontier := none, saplingRoot := none,
    saplingFrontier := none, anchorTrace := [], history := none, recoveredOutputs := [],
    proofs := 1, spendSignatures := 0, bindingSignatures := 0, sproutProof := some call.observation }

/-- Both pinned writers report one attempted proof and no observation on
refusal. The full job still binds it to the original candidate and slot. -/
private def ProofCall.nativeRefusal (call : ProofCall) : Receipt :=
  { call.localReceipt with ok := false, code := .sproutGroth16, sproutProof := none }

private def ProofCall.verifyForSchedule (key : SelectedSproutKey) (call : ProofCall)
    (native : Option Bool) : Except Error Receipt :=
  match call.checkGroth16 key with
  | .ok () =>
      if native = some false then .error (.localGroth16Disagreement call.job.txIndex call.job.joinSplitIndex)
      else .ok call.localReceipt
  | .error reason =>
      if native = some true then .error (.localGroth16Disagreement call.job.txIndex call.job.joinSplitIndex)
      else .error (.localGroth16Invalid call.job.txIndex call.job.joinSplitIndex (reprStr reason))

/-- Ordered across transactions and within each transaction, with every
occurrence present, even when two occurrences have identical proof bytes. -/
def Inventory.groth16Calls (inventory : Inventory) : List ProofCall :=
  inventory.flatMap fun tx => tx.proofs.filter (fun call => call.input.revision == .groth16)

private inductive Groth16Step where
  | external (receipt : Receipt)
  | local (call : ProofCall) (native : Option Bool)

private def Groth16Step.check (key : SelectedSproutKey) : Groth16Step → Except Error Receipt
  | .external receipt => .ok receipt
  | .local call native => call.verifyForSchedule key native

private def Groth16Step.continues : Groth16Step → Bool
  | .external receipt => receipt.ok
  | .local _ native => native != some false

/-- Bind the reached prefix before evaluating any local verdict. In
comparison both positive and negative envelopes must match their exact job;
an unrelated terminal refusal ends the prefix before any later proof check. -/
private def bindGroth16 (prepared : Prepared) (compare : Bool) :
    List Job → List ProofCall → List Receipt → Except Error (List Groth16Step)
  | [], [], [] => .ok []
  | [], _, _ => .error .receipt
  | job :: jobs, calls, supplied =>
    if job.kind = .sproutGroth16 then
      match calls with
      | [] => .error .receipt
      | call :: tail =>
        if call.job ≠ job then .error .receipt
        else if compare then
          match supplied with
          | [] => .error .receipt
          | row :: rest =>
            if row = call.localReceipt then
              (bindGroth16 prepared compare jobs tail rest).map (.local call (some true) :: ·)
            else if row = call.nativeRefusal ∧ rest = [] then .ok [.local call (some false)]
            else .error (.proof job.txIndex job.joinSplitIndex)
        else
          (bindGroth16 prepared compare jobs tail supplied).map (.local call none :: ·)
    else
      match supplied with
      | [] => .error .receipt
      | row :: rest =>
        if successfulReceiptFor prepared job row then
          (bindGroth16 prepared compare jobs calls rest).map (.external row :: ·)
        else if rest = [] ∧ failedReceiptFor job row = true then .ok [.external row]
        else .error .receipt

/-- Normalize the already built plan's selected calls. Only reached local
slots run. Matching negatives are candidate failures; disagreements are
provider failures; malformed or missing data are not either verdict. -/
@[no_expose] def normalizeGroth16Calls (prepared : Prepared) (compare : Bool) (key : SelectedSproutKey)
    (jobs : List Job) (calls : List ProofCall) (supplied : List Receipt) : Except Error (List Receipt) := do
  let bound ← bindGroth16 prepared compare jobs calls supplied
  bound.mapM (Groth16Step.check key)

/-- Called once on this invocation's original preparation. `jobs` is after
other owners' slot filtering, but before Groth16 filtering. The ordinary
Script and mixed finisher consume the restored schedule. -/
@[no_expose] def Groth16Route.normalize (route : Groth16Route) (scope : MixedBlockValidation.Prepared)
    (jobs : List Job) (supplied : List Receipt) : Except Error (List Receipt) := do
  let some key := route.key | return supplied
  let inventory ← plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection
  normalizeGroth16Calls scope.prepared (route.mode == .compare) key jobs inventory.groth16Calls supplied

/-- The executable schedule was computed over the same original projected
transactions, with locally verified equations for all Groth16 occurrences.
This says nothing about native PHGR or signature meaning. -/
def Groth16Verified (scope : MixedBlockValidation.Prepared) : Prop :=
  ∃ inventory, plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory ∧
    ∀ row ∈ inventory.groth16Calls, row.LocalGroth16

private theorem check_success {step : Groth16Step} {key : SelectedSproutKey} {r : Receipt}
    (checked : step.check key = .ok r) :
    match step with
    | .external receipt => r = receipt
    | .local call native => native ≠ some false ∧ r = call.localReceipt ∧ call.LocalGroth16 := by
  cases step with
  | external receipt => exact (Except.ok.inj checked).symm
  | «local» call native =>
    cases good : call.checkGroth16 key with
    | error err =>
      simp only [Groth16Step.check, ProofCall.verifyForSchedule, good] at checked
      split at checked <;> cases checked
    | ok u =>
      by_cases comparison : native = some false
      · simp [Groth16Step.check, ProofCall.verifyForSchedule, good, comparison] at checked
      · have row : call.localReceipt = r := by
          simpa [Groth16Step.check, ProofCall.verifyForSchedule, good, comparison] using checked
        exact ⟨comparison, row.symm, ProofCall.localGroth16_of_check (by cases u; exact good)⟩

private theorem checkRows {key : SelectedSproutKey} {bound : List Groth16Step} {rows : List Receipt}
    (checked : bound.mapM (Groth16Step.check key) = .ok rows) :
    (rows.all Receipt.ok = true → (∀ step ∈ bound, step.continues = true) ∧
      (∀ call native, Groth16Step.local call native ∈ bound → call.LocalGroth16)) ∧
    ∀ r ∈ rows, r.ok = false → Groth16Step.external r ∈ bound := by
  induction bound generalizing rows with
  | nil =>
    have same : [] = rows := by simpa [List.mapM_nil, pure, Except.pure] using checked
    subst rows
    simp
  | cons step tail ih =>
    cases h : step.check key with
    | error err => simp [List.mapM_cons, h, bind, Except.bind] at checked
    | ok first =>
      cases next : tail.mapM (Groth16Step.check key) with
      | error err => simp [List.mapM_cons, h, next, bind, Except.bind] at checked
      | ok rest =>
        have same : first :: rest = rows := by
          simpa [List.mapM_cons, h, next, bind, Except.bind, pure, Except.pure] using checked
        subst rows
        obtain ⟨positiveTail, refusedTail⟩ := ih next
        have good := check_success h
        constructor
        · simp only [List.all_cons, Bool.and_eq_true]
          rintro ⟨ok, allOk⟩
          obtain ⟨keepGoing, verified⟩ := positiveTail allOk
          constructor
          · intro s mem
            rcases List.mem_cons.mp mem with rfl | later
            · cases s with
              | external r => simpa [Groth16Step.continues, ← good] using ok
              | «local» call native => simpa [Groth16Step.continues] using good.1
            · exact keepGoing s later
          · intro call native mem
            rcases List.mem_cons.mp mem with rfl | later
            · exact good.2.2
            · exact verified call native later
        · intro refused member bad
          rcases List.mem_cons.mp member with rfl | later
          · cases step with
            | external receipt => exact List.mem_cons.mpr (.inl (congrArg Groth16Step.external good))
            | «local» call native => simp [good.2.1, ProofCall.localReceipt] at bad
          · exact List.mem_cons_of_mem _ (refusedTail refused later bad)

private def PrefixFacts (calls : List ProofCall) (supplied : List Receipt) (bound : List Groth16Step) : Prop :=
  ((∀ step ∈ bound, step.continues = true) →
    ∀ call ∈ calls, ∃ native, Groth16Step.local call native ∈ bound) ∧
  ∀ r, Groth16Step.external r ∈ bound → r.ok = false →
    supplied.getLast? = some r ∧ bound.getLast? = some (.external r)

private theorem PrefixFacts.consLocal {calls supplied bound} {call native}
    (tail : PrefixFacts calls supplied bound) :
    PrefixFacts (call :: calls) supplied (.local call native :: bound) := by
  refine ⟨?_, ?_⟩
  · intro positive current member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨native, List.mem_cons_self⟩
    · obtain ⟨decision, reached⟩ := tail.1 (fun s mem => positive s (List.mem_cons_of_mem _ mem)) current later
      exact ⟨decision, List.mem_cons_of_mem _ reached⟩
  · intro r member refused
    have later : Groth16Step.external r ∈ bound := by simpa using member
    obtain ⟨original, final⟩ := tail.2 r later refused
    exact ⟨original, by simp [List.getLast?_cons, final]⟩

private theorem PrefixFacts.prependSupplied {calls supplied bound} {receipt : Receipt}
    (facts : PrefixFacts calls supplied bound) : PrefixFacts calls (receipt :: supplied) bound := by
  refine ⟨facts.1, fun r member refused => ?_⟩
  obtain ⟨original, final⟩ := facts.2 r member refused
  exact ⟨by simp [List.getLast?_cons, original], final⟩

private theorem PrefixFacts.consExternal {calls supplied bound} {receipt : Receipt}
    (tail : PrefixFacts calls supplied bound) (ok : receipt.ok = true) :
    PrefixFacts calls (receipt :: supplied) (.external receipt :: bound) := by
  refine ⟨?_, ?_⟩
  · intro positive call member
    obtain ⟨native, reached⟩ := tail.1 (fun s mem => positive s (List.mem_cons_of_mem _ mem)) call member
    exact ⟨native, List.mem_cons_of_mem _ reached⟩
  · intro r member refused
    rcases List.mem_cons.mp member with eq | later
    · cases Groth16Step.external.inj eq
      simp [ok] at refused
    · obtain ⟨original, final⟩ := tail.2 r later refused
      exact ⟨by simp [List.getLast?_cons, original], by simp [List.getLast?_cons, final]⟩

private theorem mapped_cons {x : Except Error (List Groth16Step)} {head bound}
    (success : x.map (head :: ·) = .ok bound) :
    ∃ tail, x = .ok tail ∧ bound = head :: tail := by
  cases x with
  | error err => cases success
  | ok tail => exact ⟨tail, rfl, (Except.ok.inj success).symm⟩

private theorem bind_facts {prepared compare jobs calls supplied bound}
    (boundOk : bindGroth16 prepared compare jobs calls supplied = .ok bound) :
    PrefixFacts calls supplied bound := by
  induction jobs generalizing calls supplied bound with
  | nil =>
    cases calls <;> cases supplied <;> simp [bindGroth16] at boundOk
    subst bound
    simp [PrefixFacts]
  | cons job jobs ih =>
    by_cases covered : job.kind = .sproutGroth16
    · cases calls with
      | nil => simp [bindGroth16, covered] at boundOk
      | cons current calls =>
        by_cases same : current.job = job
        · cases compare with
          | false =>
            simp only [bindGroth16, ite_eq_left covered, ite_eq_right (not_not_intro same),
              ite_eq_right Bool.false_ne_true] at boundOk
            obtain ⟨tail, done, rfl⟩ := mapped_cons boundOk
            exact (ih done).consLocal
          | true =>
            cases supplied with
            | nil => simp [bindGroth16, covered, same] at boundOk
            | cons receipt rest =>
              simp only [bindGroth16, ite_eq_left covered, ite_eq_right (not_not_intro same), ite_true] at boundOk
              split at boundOk
              · obtain ⟨tail, done, rfl⟩ := mapped_cons boundOk
                exact (ih done).consLocal.prependSupplied
              · split at boundOk
                · cases Except.ok.inj boundOk
                  simp [PrefixFacts, Groth16Step.continues]
                · cases boundOk
        · simp [bindGroth16, covered, same] at boundOk
    · cases supplied with
      | nil => simp [bindGroth16, covered] at boundOk
      | cons receipt rest =>
        simp only [bindGroth16, ite_eq_right covered] at boundOk
        split at boundOk
        · rename_i good
          obtain ⟨tail, done, rfl⟩ := mapped_cons boundOk
          have ok : receipt.ok = true := by
            simp only [successfulReceiptFor, Bool.and_eq_true] at good
            exact good.1.1.1.2
          exact (ih done).consExternal ok
        · split at boundOk
          · rename_i terminal
            obtain ⟨rfl, failure⟩ := terminal
            cases Except.ok.inj boundOk
            have refused : receipt.ok = false := by
              cases ok : receipt.ok
              · rfl
              · simp [failedReceiptFor, ok] at failure
            simp [PrefixFacts, Groth16Step.continues, refused]
          · cases boundOk

private theorem normalizedFacts {prepared compare key jobs calls supplied rows}
    (done : normalizeGroth16Calls prepared compare key jobs calls supplied = .ok rows) :
    (rows.all Receipt.ok = true → ∀ call ∈ calls, call.LocalGroth16) ∧
    ∀ r ∈ rows, r.ok = false → supplied.getLast? = some r ∧ rows.getLast? = some r := by
  cases boundOk : bindGroth16 prepared compare jobs calls supplied with
  | error err => simp [normalizeGroth16Calls, boundOk, bind, Except.bind] at done
  | ok bound =>
    have checks : bound.mapM (Groth16Step.check key) = .ok rows := by
      simpa [normalizeGroth16Calls, boundOk, bind, Except.bind] using done
    have facts := bind_facts boundOk
    obtain ⟨positive, external⟩ := checkRows checks
    refine ⟨?_, ?_⟩
    · intro full call member
      obtain ⟨keepsGoing, verified⟩ := positive full
      obtain ⟨native, reached⟩ := facts.1 keepsGoing call member
      exact verified call native reached
    · intro r member refused
      obtain ⟨original, last⟩ := facts.2 r (external r member refused) refused
      refine ⟨original, ?_⟩
      obtain ⟨earlier, rfl⟩ := List.getLast?_eq_some_iff.mp last
      cases before : earlier.mapM (Groth16Step.check key) with
      | error err => simp [List.mapM_append, before, bind, Except.bind] at checks
      | ok head =>
        have same : head ++ [r] = rows := by
          simpa [List.mapM_append, before, Groth16Step.check, bind, Except.bind, pure, Except.pure] using checks
        exact List.getLast?_eq_some_iff.mpr ⟨head, same.symm⟩

theorem Groth16Route.normalize_verified {route : Groth16Route} {scope jobs supplied rows}
    (selected : route.mode ≠ .native) (done : route.normalize scope jobs supplied = .ok rows)
    (positive : rows.all Receipt.ok = true) : Groth16Verified scope := by
  cases route with
  | native => exact False.elim (selected rfl)
  | standalone key | compare key =>
    cases made : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection with
    | error err => simp [Groth16Route.normalize, Groth16Route.key, made, bind, Except.bind] at done
    | ok inventory =>
      simp only [Groth16Route.normalize, Groth16Route.key, made, bind, Except.bind] at done
      exact ⟨inventory, made, (normalizedFacts done).1 positive⟩

/-- A returned refusal came from the external owner's terminal receipt. No
local positive normalization invents, moves past, or erases this refusal. -/
theorem Groth16Route.normalize_terminal {route : Groth16Route} {scope jobs supplied rows r}
    (selected : route.mode ≠ .native) (done : route.normalize scope jobs supplied = .ok rows)
    (member : r ∈ rows) (refused : r.ok = false) :
    supplied.getLast? = some r ∧ rows.getLast? = some r := by
  cases route with
  | native => exact False.elim (selected rfl)
  | standalone key | compare key =>
    cases made : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection with
    | error err => simp [Groth16Route.normalize, Groth16Route.key, made, bind, Except.bind] at done
    | ok inventory =>
      simp only [Groth16Route.normalize, Groth16Route.key, made, bind, Except.bind] at done
      exact (normalizedFacts done).2 r member refused

theorem Groth16Verified.proof {scope : MixedBlockValidation.Prepared} {inventory tx row}
    (verified : Groth16Verified scope)
    (planned : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory)
    (selected : tx ∈ inventory) (member : row ∈ tx.proofs) (covered : row.input.revision = .groth16) :
    row.LocalGroth16 := by
  obtain ⟨_, found, checked⟩ := verified
  cases Except.ok.inj (found.symm.trans planned)
  apply checked
  exact List.mem_flatMap.mpr ⟨tx, selected, List.mem_filter.mpr ⟨member, by rw [covered]; rfl⟩⟩

end Zcash.Validation.Historical.JoinSplitPlan
