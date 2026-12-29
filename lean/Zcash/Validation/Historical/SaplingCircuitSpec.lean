module

public import Zcash.Pools.Sapling.Circuit.Artifact
public import Zcash.Pools.Sapling.Statement.Concrete
public import Zcash.Validation.Historical.SaplingCircuitInputs
public import Zcash.Validation.Historical.SaplingBalanceSpec

@[expose] public section

namespace Zcash.Validation.Historical.SaplingCircuit

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Circuit
open SaplingAuthorization (Algorithms Plan Rows Witnesses Ordered spendKey outputKey)

/-- The selected verification key role, not the identity of a circuit. -/
def historicalKeyId : SaplingCircuitKind → String
  | .spend => spendKey
  | .output => outputKey

/-- Deterministic proof interpretation and the distinct setup association.
The latter concerns the actual key material and decoded artifact, not hashes
or lengths alone. No statement semantics are available to the verifier. -/
structure ProofSystem where
  Key : SaplingCircuitKind → Type
  keyId : {k : SaplingCircuitKind} → Key k → String
  verifies : {k : SaplingCircuitKind} → Key k → List Fr → ByteArray → Prop
  setupFor : {k : SaplingCircuitKind} → Key k → Artifact.Validated k → Prop

structure Selection (system : ProofSystem) where
  artifact : (k : SaplingCircuitKind) → Artifact.Validated k
  key : (k : SaplingCircuitKind) → system.Key k
  matchesHistoricalKey : ∀ k, system.keyId (key k) = historicalKeyId k

/-- Historical key/identified-system association, independent of proof
acceptance and of mathematical circuit correspondence. -/
def Selection.Setup {system : ProofSystem} (s : Selection system) : Prop :=
  ∀ k, system.setupFor (s.key k) (s.artifact k)

def Selection.Checked {system : ProofSystem} (s : Selection system) (k : SaplingCircuitKind)
    (i : k.Inputs) (proof : ByteArray) : Prop :=
  system.verifies (s.key k) (explicit k i) proof

/-- Interpreting a native proof verdict as a check under *this key* is a
separate bridge. It does not interpret native validation as extraction. -/
structure NativeProofBridge (alg : Algorithms) {system : ProofSystem} (s : Selection system) : Prop where
  spend : ∀ i proof, alg.spendProof spendKey (SaplingCircuitKind.spend.instances i) proof →
    s.Checked .spend i proof
  output : ∀ i proof, alg.outputProof outputKey (SaplingCircuitKind.output.instances i) proof →
    s.Checked .output i proof

def SatisfiesInput {k : SaplingCircuitKind} (a : Artifact.Validated k) (i : k.Inputs)
    (assignment : R1CS.Assignment) : Prop :=
  R1CS.Satisfied a.system assignment ∧ assignment.publicInputs = k.primary i

/-- A purely mathematical interface to the exact selected systems. The
projection is a deterministic function of the same numbered wires used
in satisfaction. Well-formed public representations come from the source;
external non-smallness and recipient admission are not circuit premises. -/
structure Correspondence (artifact : (k : SaplingCircuitKind) → Artifact.Validated k) where
  spendWitness : (R1CS.Var → Fr) → SpendWitness
  outputWitness : (R1CS.Var → Fr) → OutputWitness
  spend : ∀ i a, InputDomain .spend i → SatisfiesInput (artifact .spend) i a →
    SpendMeaning Coordinates.group Concrete.primitives i (spendWitness a.get)
  output : ∀ i a, InputDomain .output i → SatisfiesInput (artifact .output) i a →
    OutputMeaning Coordinates.group Concrete.primitives i (outputWitness a.get)

structure Assignments where
  spends : List R1CS.Assignment
  outputs : List R1CS.Assignment

structure SatisfiedRows (artifact : (k : SaplingCircuitKind) → Artifact.Validated k)
    (plan : Plan) (assignment : Assignments) : Prop where
  spends : Rows (SatisfiesInput (artifact .spend)) plan.spends assignment.spends
  outputs : Rows (SatisfiesInput (artifact .output)) plan.outputs assignment.outputs

def Correspondence.project {artifact} (c : Correspondence artifact) (a : Assignments) : Witnesses :=
  ⟨a.spends.map (fun x => c.spendWitness x.get), a.outputs.map (fun x => c.outputWitness x.get)⟩

private theorem mapRows {R : α → β → Prop} {S : α → γ → Prop} {xs ys} (rows : Rows R xs ys)
    (f : β → γ) (sound : ∀ x ∈ xs, ∀ y, R x y → S x (f y)) : Rows S xs (ys.map f) := by
  induction rows with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (sound _ (List.mem_cons_self ..) _ h)
      (ih fun x mem => sound x (List.mem_cons_of_mem _ mem))

/-- Project the extractor's one ordered return; no new witnesses are chosen
for balance, nullifier, or path reasoning. -/
theorem SatisfiedRows.ordered {artifact plan a} (sat : SatisfiedRows artifact plan a)
    (c : Correspondence artifact)
    (spends : ∀ i ∈ plan.spends, InputDomain .spend i)
    (outputs : ∀ i ∈ plan.outputs, InputDomain .output i) :
    Ordered Coordinates.group Concrete.primitives plan (c.project a) :=
  ⟨mapRows sat.spends _ fun i mem x h => c.spend i x (spends i mem) h,
   mapRows sat.outputs _ fun i mem x h => c.output i x (outputs i mem) h⟩

/-- These functions identify *proof bytes at an ordinal*. The transcript
retains ownership; the relation below does not perform input discovery. -/
structure ProofBytes where
  spends : Nat → Option ByteArray
  outputs : Nat → Option ByteArray

structure CheckedRows {system : ProofSystem} (s : Selection system) (plan : Plan)
    (proofs : ProofBytes) : Prop where
  spend : ∀ (index : Nat) i, plan.spends[index]? = some i →
    ∃ proof, proofs.spends index = some proof ∧ s.Checked .spend i proof
  output : ∀ (index : Nat) i, plan.outputs[index]? = some i →
    ∃ proof, proofs.outputs index = some proof ∧ s.Checked .output i proof

/-- A proof-system assumption scoped to one verifier/extractor experiment.
The recorded return belongs to the owning transcript `t`. Nothing here
computes a witness from public proof bytes or assumes a Sapling meaning. -/
def ProofExtraction {system : ProofSystem} (s : Selection system) {Transcript : Type}
    (returns : Transcript → Option Assignments) (t : Transcript) (plan : Plan) (proofs : ProofBytes) : Prop :=
  s.Setup → CheckedRows s plan proofs →
    ∃ a, returns t = some a ∧ SatisfiedRows s.artifact plan a

end Zcash.Validation.Historical.SaplingCircuit
