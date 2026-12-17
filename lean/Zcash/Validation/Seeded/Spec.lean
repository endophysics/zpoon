module

public import Zcash.Pools.Transparent.Spec
public import Zcash.Upgrades.Seeded
public import Zcash.Primitives.Transparent

@[expose] public section

namespace Zcash.Validation.Seeded

open Zcash.Types Zcash.Pools.Transparent Zcash.Primitives.Transparent

private def appendNatLE (out : ByteArray) (width value : Nat) : ByteArray :=
  go width value out
where
  go : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | count + 1, remaining, acc =>
        go count (remaining / 256) (acc.push (UInt8.ofNat (remaining % 256)))

private def appendUInt32LE (out : ByteArray) (value : UInt32) : ByteArray :=
  appendNatLE out 4 value.toNat

private def appendUInt64LE (out : ByteArray) (value : UInt64) : ByteArray :=
  appendNatLE out 8 value.toNat

private def int64Bits (value : Int) : Nat :=
  (value % 18446744073709551616).toNat

private def appendInt64LE (out : ByteArray) (value : Int) : ByteArray :=
  appendNatLE out 8 (int64Bits value)

private def appendBytes (out : ByteArray) (value : ByteArray) : ByteArray :=
  ByteArray.fastAppend (appendUInt32LE out (UInt32.ofNat value.size)) value

private def appendBool (out : ByteArray) (value : Bool) : ByteArray :=
  out.push (if value then 1 else 0)

private def appendOutPoint (out : ByteArray) (point : OutPoint) : ByteArray :=
  appendUInt32LE (Hash32.appendWireBytes out point.hash) point.index

private def appendOutput (out : ByteArray) (output : Output) : ByteArray :=
  appendBytes (appendInt64LE out output.value) output.script

private def appendUtxo (out : ByteArray) (utxo : Utxo) : ByteArray :=
  appendBool (appendUInt32LE (appendOutput out utxo.output) utxo.height) utxo.coinbase

private def appendOptionalUtxo (out : ByteArray) (value : Option Utxo) : ByteArray :=
  match value with
  | none => out.push 0
  | some utxo => appendUtxo (out.push 1) utxo

private def appendParentId (out : ByteArray) (parent : ParentId) : ByteArray :=
  appendUInt64LE
    (Hash32.appendWireBytes
      (appendUInt32LE
        (Hash32.appendWireBytes (out.push parent.network) parent.blockHash)
        parent.height)
      parent.commitment)
    parent.generation

private def appendBinding (out : ByteArray) (binding : Binding) : ByteArray :=
  (Hash32.appendWireBytes
    (Hash32.appendWireBytes
      (Hash32.appendWireBytes
        (Hash32.appendWireBytes (appendParentId out binding.parent) binding.profileId)
        binding.packageId)
      binding.inputId)
    binding.blockId).push binding.package

private def appendChange (out : ByteArray) (change : Change) : ByteArray :=
  appendOptionalUtxo
    (appendOptionalUtxo (appendOutPoint out change.point) change.before)
    change.after

private def stateCommitmentDomain : ByteArray :=
  "zpoon:seed:root:2".toUTF8.push 0

/--
The state-root primitive hashes an 18-byte `"zpoon:seed:root:2\0"` domain
prefix, the declaration-order `Binding`, a u32 change count, and each
declaration-order `Change`. The prefix width preserves the available payload
space for commit and undo. Integers are little endian; `Int` is its low
64 two's-complement bits; scripts carry a u32 length.
-/
@[no_expose]
def stateCommitmentPreimage (binding : Binding) (changes : List Change) : ByteArray :=
  changes.foldl appendChange (appendUInt32LE (appendBinding stateCommitmentDomain binding)
    (UInt32.ofNat changes.length))

def rootJob (binding : Binding) (changes : List Change) : Job :=
  { binding := binding
    id := 0
    kind := 0
    txIndex := 0xffffffff
    inputIndex := 0xffffffff
    input := stateCommitmentPreimage binding changes }

def scriptSuccess : ByteArray :=
  ByteArray.empty.push 0

def scriptFailure : ByteArray :=
  ByteArray.empty.push 1

private def appendContextCoordinatesRev (txIndex : UInt32) : Nat → List (UInt32 × Nat) →
    List (UInt32 × Nat)
  | 0, acc => acc
  | inputIndex + 1, acc =>
      (txIndex, inputIndex) :: appendContextCoordinatesRev txIndex inputIndex acc

private def scriptCoordinatesAux : List SpendContext → List (UInt32 × Nat) → List (UInt32 × Nat)
  | [], acc => acc.reverse
  | context :: remaining, acc =>
      scriptCoordinatesAux remaining
        (appendContextCoordinatesRev context.txIndex context.previousOutputs.length acc)

/-- The transaction/input ordering induced by state preparation, independent of job construction. -/
@[no_expose]
def scriptCoordinates (contexts : List SpendContext) : List (UInt32 × Nat) :=
  scriptCoordinatesAux contexts []

def scriptJobIdLimit : Nat := 4294967296

def buildScriptJobs (binding : Binding) : Nat → List (UInt32 × Nat) →
    Except KernelError (List Job)
  | _, [] => .ok []
  | nextId, (txIndex, inputIndex) :: remaining =>
      if nextId < scriptJobIdLimit then
        if inputIndex < scriptJobIdLimit then
          let job : Job :=
            { binding := binding
              id := UInt32.ofNat nextId
              kind := 1
              txIndex := txIndex
              inputIndex := UInt32.ofNat inputIndex
              input := ByteArray.empty }
          do
            let later ← buildScriptJobs binding (nextId + 1) remaining
            pure (job :: later)
        else
          .error .invalidLayout
      else
        .error .invalidLayout

/-- Canonical script requests, rejecting inputs that cannot name every request with a `UInt32`. -/
def canonicalScriptJobs (binding : Binding) (contexts : List SpendContext) :
    Except KernelError (List Job) :=
  buildScriptJobs binding 1 (scriptCoordinates contexts)

def canonicalJobs (binding : Binding) (changes : List Change) (contexts : List SpendContext) :
    Except KernelError (List Job) := do
  let scripts ← canonicalScriptJobs binding contexts
  pure (rootJob binding changes :: scripts)

def canonicalPlan (input : PreparationInput) (prepared : StatePrepared) : Except KernelError Plan := do
  let binding := bindingOf input
  let jobs ← canonicalJobs binding prepared.changes prepared.contexts
  pure
    { binding := binding
      height := prepared.height
      fees := prepared.fees
      subsidy := prepared.subsidy
      changes := prepared.changes
      contexts := prepared.contexts
      jobs := jobs }

/-- Logical, ordered coverage of each script request. -/
def ScriptJobSequence (binding : Binding) : Nat → List (UInt32 × Nat) → List Job → Prop
  | _, [], [] => True
  | nextId, (txIndex, inputIndex) :: coordinates, job :: jobs =>
      nextId < scriptJobIdLimit ∧ inputIndex < scriptJobIdLimit ∧
        job =
          { binding := binding
            id := UInt32.ofNat nextId
            kind := 1
            txIndex := txIndex
            inputIndex := UInt32.ofNat inputIndex
            input := ByteArray.empty } ∧
          ScriptJobSequence binding (nextId + 1) coordinates jobs
  | _, _, _ => False

/-- Exact root request plus one fixed NU5 script request for every prepared transparent input. -/
def PlanCoverage (binding : Binding) (changes : List Change) (contexts : List SpendContext)
    (jobs : List Job) : Prop :=
  ∃ scriptJobs, jobs = rootJob binding changes :: scriptJobs ∧
    ScriptJobSequence binding 1 (scriptCoordinates contexts) scriptJobs

/-- The semantic shape of a plan derived from a prepared state, separate from `prepare` control flow. -/
def PlanFromPrepared (input : PreparationInput) (prepared : StatePrepared) (plan : Plan) : Prop :=
  plan.binding = bindingOf input ∧ plan.height = prepared.height ∧ plan.fees = prepared.fees ∧
    plan.subsidy = prepared.subsidy ∧ plan.changes = prepared.changes ∧
      plan.contexts = prepared.contexts ∧
        PlanCoverage plan.binding plan.changes plan.contexts plan.jobs

/-- The planning relation is parameterized by the resolved transparent policy
and chosen state-preparation meaning.  It has no executable import. Acceptance
theorems separately identify a witness from the actual state transition, rather
than accepting a caller-constructed preparation. -/
abbrev StatePreparation := MaturityPolicy → PreparationInput → StatePrepared → Prop

def PreparedPlan (policy : MaturityPolicy) (admission : StatePreparation)
    (input : PreparationInput) (plan : Plan) : Prop :=
  ∃ prepared, admission policy input prepared ∧ PlanFromPrepared input prepared plan

/-- The seeded composition layer records the exact domain policy selected by the
wire package before any transparent validation relation is applied. -/
def SeededMaturitySelected (input : PreparationInput) (policy : MaturityPolicy) : Prop :=
  Zcash.Upgrades.Seeded.selectMaturityPolicy input.package = some policy

def SelectedPreparedPlan (admission : StatePreparation) (input : PreparationInput)
    (plan : Plan) : Prop :=
  ∃ policy, SeededMaturitySelected input policy ∧ PreparedPlan policy admission input plan

def matchingCount (job : Job) : List PrimitiveResult → Nat
  | [] => 0
  | result :: remaining =>
      (if result.job = job then 1 else 0) + matchingCount job remaining
/-- The integer key used by the result index is collision-free for canonical request IDs. -/
def JobIdsUnique (jobs : List Job) : Prop :=
  (jobs.map fun job => job.id.toNat).Nodup


/-- Multiplicity-aware bijection, so even byte-for-byte duplicated responses are rejected. -/
def ResultBijection (jobs : List Job) (results : List PrimitiveResult) : Prop :=
  (∀ job, job ∈ jobs → matchingCount job results = 1) ∧
    ∀ result, result ∈ results → result.job ∈ jobs

/-- The only successful primitive encodings accepted by the Lean kernel. -/
def PrimitiveOutputAccepted (result : PrimitiveResult) : Prop :=
  match result.job.kind with
  | 0 => result.output.size = 32
  | 1 => result.output = scriptSuccess
  | _ => False

def PrimitiveSucceeded (job : Job) (result : PrimitiveResult) : Prop :=
  result.job = job ∧ PrimitiveOutputAccepted result

def ResultsAccepted (jobs : List Job) (results : List PrimitiveResult) : Prop :=
  ResultBijection jobs results ∧
    ∀ result, result ∈ results → ∃ job, job ∈ jobs ∧ PrimitiveSucceeded job result

def SuccessfulResults (plan : Plan) (results : List PrimitiveResult) : Prop :=
  ResultsAccepted plan.jobs results

/-- The first exact matching result in wire order, used only by the independent
acceptance relation; executable validation uses its indexed scan cache. -/
def resultForJob? (job : Job) : List PrimitiveResult → Option PrimitiveResult
  | [] => none
  | result :: remaining =>
      if result.job = job then some result else resultForJob? job remaining

/-- Resolve the operation inputs from the actual transaction and prepared context. -/
def scriptRequest (input : PreparationInput) (plan : Plan) (job : Job) : Option ScriptRequest := do
  let transaction ← input.block.transactions[job.txIndex.toNat]?
  let _ ← transaction.inputs[job.inputIndex.toNat]?
  let context ← plan.contexts.find? (fun row => row.txIndex == job.txIndex)
  let _ ← context.previousOutputs[job.inputIndex.toNat]?
  return {
    binding := job.binding
    rawTransaction := transaction.raw
    txIndex := job.txIndex
    inputIndex := job.inputIndex
    previousOutputs := context.previousOutputs
  }

/-- One result's semantic obligation under an explicitly supplied primitive interpretation. -/
def ForeignPrimitiveObligation (stateRoot : StateRootPrimitive) (script : ScriptPrimitive)
    (input : PreparationInput) (plan : Plan) (job : Job) (result : PrimitiveResult) : Prop :=
  result.job = job ∧
    match job.kind with
    | 0 =>
        job = rootJob plan.binding plan.changes ∧
          ∃ digest, Hash32.ofWireBytes result.output = some digest ∧
            stateRoot (stateCommitmentPreimage plan.binding plan.changes) digest
    | 1 => result.output = scriptSuccess ∧
        ∃ request, scriptRequest input plan job = some request ∧ script request
    | _ => False

/-- A scoped backend-soundness hypothesis; this is a parameter, never an unchecked axiom. -/
def ScopedPrimitiveSound (stateRoot : StateRootPrimitive) (script : ScriptPrimitive)
    (input : PreparationInput) (plan : Plan) (results : List PrimitiveResult) : Prop :=
  ∀ result, result ∈ results →
    ForeignPrimitiveObligation stateRoot script input plan result.job result

/-- Every request in an accepted plan has a result satisfying the supplied primitive interpretation. -/
def RequiredPrimitiveObligations (stateRoot : StateRootPrimitive) (script : ScriptPrimitive)
    (input : PreparationInput) (transition : AcceptedTransition) : Prop :=
  ∀ job, job ∈ transition.plan.jobs → ∃ result, result ∈ transition.results ∧
    ForeignPrimitiveObligation stateRoot script input transition.plan job result


/-- Independent acceptance relation under one resolved domain policy: canonical
planning, a complete successful primitive bijection, and the unique ordered
root result. -/
def AcceptedTransitionSpec (policy : MaturityPolicy) (admission : StatePreparation)
    (input : PreparationInput) (transition : AcceptedTransition) : Prop :=
  PreparedPlan policy admission input transition.plan ∧
    SuccessfulResults transition.plan transition.results ∧
      ∃ rootResult,
        resultForJob? (rootJob transition.plan.binding transition.plan.changes) transition.results =
          some rootResult ∧ Hash32.ofWireBytes rootResult.output = some transition.commitment

/-- The composed seeded acceptance relation preserves which selected policy
governed preparation instead of hiding that choice in a validator branch. -/
def SelectedAcceptedTransitionSpec (admission : StatePreparation)
    (input : PreparationInput) (transition : AcceptedTransition) : Prop :=
  ∃ policy, SeededMaturitySelected input policy ∧
    AcceptedTransitionSpec policy admission input transition

end Zcash.Validation.Seeded
