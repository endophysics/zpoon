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

private def ProofCall.verifyForSchedule (key : SelectedSproutKey) (call : ProofCall) : Except Error Receipt :=
  match call.checkGroth16 key with
  | .ok () => .ok call.localReceipt
  | .error reason => .error (.localGroth16Invalid call.job.txIndex call.job.joinSplitIndex (reprStr reason))

/-- Ordered across transactions and within each transaction, with every
occurrence present, even when two occurrences have identical proof bytes. -/
def Inventory.groth16Calls (inventory : Inventory) : List ProofCall :=
  inventory.flatMap fun tx => tx.proofs.filter (fun call => call.input.revision == .groth16)

/-- Restores locally produced slots at their full original jobs. A native
row cannot occupy one of these slots in standalone mode. In comparison the
entire positive receipt must match, not just its ordinal or proof bytes.
Ordinary negative prefixes are preserved for the actual finisher. -/
private def weaveGroth16 (prepared : Prepared) (compare : Bool) :
    List Job → List Receipt → List Receipt → Except Error (List Receipt)
  | [], [], [] => .ok []
  | [], _, _ => .error .receipt
  | job :: jobs, localRows, supplied => do
    if job.kind = .sproutGroth16 then
      let row :: localTail := localRows | throw .receipt
      unless row.job = job do throw .receipt
      let rest ← if compare then do
        let native :: nativeTail := supplied | throw .receipt
        if native = row then pure nativeTail
        else if nativeTail.isEmpty && failedReceiptFor job native then
          throw (.localGroth16Disagreement job.txIndex job.joinSplitIndex)
        else throw (.proof job.txIndex job.joinSplitIndex)
      else pure supplied
      (weaveGroth16 prepared compare jobs localTail rest).map (row :: ·)
    else
      let row :: rest := supplied | throw .receipt
      if successfulReceiptFor prepared job row then
        (weaveGroth16 prepared compare jobs localRows rest).map (row :: ·)
      else if rest.isEmpty && failedReceiptFor job row then pure [row]
      else throw .receipt

/-- Called once on this invocation's original preparation. `jobs` is after
other owners' slot filtering, but before Groth16 filtering. The ordinary
Script and mixed finisher consume the restored schedule. -/
@[no_expose] def Groth16Route.normalize (route : Groth16Route) (scope : MixedBlockValidation.Prepared)
    (jobs : List Job) (supplied : List Receipt) : Except Error (List Receipt) := do
  let some key := route.key | return supplied
  let inventory ← plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection
  let checked ← inventory.groth16Calls.mapM (ProofCall.verifyForSchedule key)
  weaveGroth16 scope.prepared (route.mode == .compare) jobs checked supplied

/-- The executable schedule was computed over the same original projected
transactions, with locally verified equations for all Groth16 occurrences.
This says nothing about native PHGR or signature meaning. -/
def Groth16Verified (scope : MixedBlockValidation.Prepared) : Prop :=
  ∃ inventory, plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory ∧
    ∀ row ∈ inventory.groth16Calls, row.LocalGroth16

private theorem scheduleChecks {key : SelectedSproutKey} {calls : List ProofCall} {rows : List Receipt}
    (checked : calls.mapM (ProofCall.verifyForSchedule key) = .ok rows) :
    ∀ call ∈ calls, call.LocalGroth16 := by
  induction calls generalizing rows with
  | nil => simp
  | cons head tail ih =>
    cases good : head.checkGroth16 key with
    | error err => simp [List.mapM_cons, ProofCall.verifyForSchedule, good, bind, Except.bind] at checked
    | ok u =>
      cases u
      cases continuing : tail.mapM (ProofCall.verifyForSchedule key) with
      | error err => simp [List.mapM_cons, ProofCall.verifyForSchedule, good, continuing, bind, Except.bind] at checked
      | ok rest =>
        intro call member
        rcases List.mem_cons.mp member with rfl | old
        · exact ProofCall.localGroth16_of_check good
        · exact ih continuing call old

theorem Groth16Route.normalize_verified {route : Groth16Route} {scope jobs supplied rows}
    (selected : route.mode ≠ .native) (done : route.normalize scope jobs supplied = .ok rows) :
    Groth16Verified scope := by
  cases route with
  | native => exact False.elim (selected rfl)
  | standalone key | compare key =>
    cases made : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection with
    | error err => simp [Groth16Route.normalize, Groth16Route.key, made, bind, Except.bind] at done
    | ok inventory =>
      cases checked : inventory.groth16Calls.mapM (ProofCall.verifyForSchedule key) with
      | error err => simp [Groth16Route.normalize, Groth16Route.key, made, checked, bind, Except.bind] at done
      | ok checkedRows => exact ⟨inventory, made, scheduleChecks checked⟩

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
