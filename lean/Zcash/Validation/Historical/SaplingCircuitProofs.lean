module

public import Zcash.Validation.Historical.SaplingCircuitSpec
public import Zcash.Pools.Sapling.Circuit.Artifact
public import Zcash.Pools.Sapling.Statement.Concrete
public import Zcash.Validation.Historical.SaplingBalanceProofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingCircuit

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Circuit
open SaplingAuthorization (Algorithms Plan Rows Witnesses Ordered spendKey outputKey)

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
  ConstraintInput k a.system i assignment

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
namespace Zcash.Validation.Historical.SaplingAuthorization

open Zcash.Encoding.Fields (Span)
open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Circuit
open Zcash.Primitives.Historical
open SaplingCircuit

/-- V5 and V6 share their proof grammar, not a reconstructed transaction.
The original backing buffer and ordinal come from the selected occurrence. -/
def Occurrence.circuitProofBytes (source : Occurrence) : ProofBytes :=
  ⟨fun n => (source.component.spendProofs[n]?).map (·.extract source.transaction.bytes),
   fun n => (source.component.outputProofs[n]?).map (·.extract source.transaction.bytes)⟩

/-- Native proof-only bridge. The local verifier can also establish
`CheckedRows` directly, without invoking this randomized batch premise. -/
theorem AcceptedUse.checkedCircuitProofs {hash result raw source receipt plan native alg system} {s : Selection system}
    (use : AcceptedUse hash result raw source receipt plan) (adapter : AdapterMeaning native receipt)
    (sound : BatchSound native alg source.job (plan.batch source)) (bridge : NativeProofBridge alg s) :
    CheckedRows s plan source.circuitProofBytes := by
  have verified := use.verifiedProofs adapter sound
  constructor
  · intro index i found
    obtain ⟨_, proof, signature, _, _, _, _, _, _, _, _, atProof, _, _, _, _, _, _, _, row, _, _⟩ :=
      use.inputs.spendAt use.original found
    obtain ⟨call, atCall, _, valid⟩ := verified.spend index i found
    cases Option.some.inj (atCall.symm.trans row)
    exact ⟨proof.extract raw, by simp [Occurrence.circuitProofBytes, atProof, use.original.bytes],
      bridge.spend i _ valid⟩
  · intro index i found
    obtain ⟨_, proof, _, _, _, _, _, _, atProof, _, _, _, _, row, _⟩ := use.inputs.outputAt use.original found
    obtain ⟨call, atCall, _, valid⟩ := verified.output index i found
    cases Option.some.inj (atCall.symm.trans row)
    exact ⟨proof.extract raw, by simp [Occurrence.circuitProofBytes, atProof, use.original.bytes],
      bridge.output i _ valid⟩

/-- Project the assignments of this one source plan, retaining both physical
list orders. The checked proofs can come from the native bridge or a local
verification route; this theorem does not require either route's receipt. -/
theorem SourcePlan.circuitOrdered {hash source plan system} {s : Selection system}
    (inputs : SourcePlan Coordinates.group hash source plan) (c : Correspondence s.artifact)
    (setup : s.Setup) {T : Type} {returns : T → Option Assignments} {t : T}
    (extraction : ProofExtraction s returns t plan source.circuitProofBytes)
    (checked : CheckedRows s plan source.circuitProofBytes) :
    ∃ a, returns t = some a ∧ SatisfiedRows s.artifact plan a ∧
      Ordered Coordinates.group Concrete.primitives plan (c.project a) := by
  obtain ⟨a, returned, sat⟩ := extraction setup checked
  refine ⟨a, returned, sat, sat.ordered c ?_ ?_⟩
  · intro i mem
    obtain ⟨_, found⟩ := List.getElem?_of_mem mem
    obtain ⟨_, _, related⟩ := inputs.spends.atIndex found
    exact ⟨related.cv.valid, related.rk.valid⟩
  · intro i mem
    obtain ⟨_, found⟩ := List.getElem?_of_mem mem
    obtain ⟨_, _, related⟩ := inputs.outputs.atIndex found
    exact ⟨related.cv.valid, related.ephemeral.valid⟩

/-- Fix the extraction transcript to the accepted occurrence and receipt. -/
theorem AcceptedUse.circuitOrdered {hash result raw source receipt plan system} {s : Selection system}
    (use : AcceptedUse hash result raw source receipt plan) (c : Correspondence s.artifact) (setup : s.Setup)
    {returns : Transcript → Option Assignments}
    (extraction : ProofExtraction s returns (transcript source receipt plan) plan source.circuitProofBytes)
    (checked : CheckedRows s plan source.circuitProofBytes) :
    ∃ a, returns (transcript source receipt plan) = some a ∧ SatisfiedRows s.artifact plan a ∧
      Ordered Coordinates.group Concrete.primitives plan (c.project a) :=
  use.inputs.circuitOrdered c setup extraction checked

/-- The selected original Spend and its proof, checked input and raw
assignment have one ordinal. The semantic witness is projected from that
assignment, not replaced by an existential match on an amount or nullifier. -/
theorem SourcePlan.circuitSpendAt {hash prepared projection raw source plan system} {s : Selection system}
    (inputs : SourcePlan Coordinates.group hash source plan) (original : source.Original prepared projection raw)
    (c : Correspondence s.artifact)
    (checked : CheckedRows s plan source.circuitProofBytes) {a}
    (sat : SatisfiedRows s.artifact plan a) {index : Nat} {i : SpendInputs}
    (found : plan.spends[index]? = some i) :
    ∃ (view : WireV5.Spend.View) (proof signature : Span) (x : R1CS.Assignment),
      source.component.spends[index]? = some view ∧
      SpendSource Coordinates.group (source.component.anchor.map Prod.fst) view i ∧
      source.component.spendProofs[index]? = some proof ∧ source.component.spendAuthSigs[index]? = some signature ∧
      (plan.batch source).spends[index]? = some (spendCall raw i (proof, signature)) ∧
      s.Checked .spend i (proof.extract raw) ∧ a.spends[index]? = some x ∧ SatisfiesInput (s.artifact .spend) i x ∧
      (x.publicInputs.map Jubjub.ofField).map Fin.val = 1 :: (spendCall raw i (proof, signature)).inputs ∧
      (c.project a).spends[index]? = some (c.spendWitness x.get) ∧
      SpendMeaning Coordinates.group Concrete.primitives i (c.spendWitness x.get) := by
  obtain ⟨view, proof, signature, _, _, _, _, _, _, atView, related, atProof, atSig, _, _, _, _, _, _, row, _, _⟩ :=
    inputs.spendAt original found
  obtain ⟨bytes, exactProof, valid⟩ := checked.spend index i found
  have eq : bytes = proof.extract raw := by
    symm
    simpa [Occurrence.circuitProofBytes, atProof, original.bytes] using exactProof
  obtain ⟨x, atX, sx⟩ := sat.spends.atLeft found
  refine ⟨view, proof, signature, x, atView, related, atProof, atSig, row, eq ▸ valid, atX, sx,
    sx.2.symm ▸ primary_words .spend i, ?_, c.spend i x ⟨related.cv.valid, related.rk.valid⟩ sx⟩
  simp [Correspondence.project, List.getElem?_map, atX]

/-- The recipient representation and its public ephemeral point are
interpreted by the mathematical Output theorem, not wallet admission. -/
theorem SourcePlan.circuitOutputAt {hash prepared projection raw source plan system} {s : Selection system}
    (inputs : SourcePlan Coordinates.group hash source plan) (original : source.Original prepared projection raw)
    (c : Correspondence s.artifact)
    (checked : CheckedRows s plan source.circuitProofBytes) {a}
    (sat : SatisfiedRows s.artifact plan a) {index : Nat} {i : OutputInputs}
    (found : plan.outputs[index]? = some i) :
    ∃ (view : WireV5.Output.View) (proof : Span) (x : R1CS.Assignment),
      source.component.outputs[index]? = some view ∧ OutputSource Coordinates.group view i ∧
      source.component.outputProofs[index]? = some proof ∧
      (plan.batch source).outputs[index]? = some (outputCall raw i proof) ∧
      s.Checked .output i (proof.extract raw) ∧ a.outputs[index]? = some x ∧ SatisfiesInput (s.artifact .output) i x ∧
      (x.publicInputs.map Jubjub.ofField).map Fin.val = 1 :: (outputCall raw i proof).inputs ∧
      (c.project a).outputs[index]? = some (c.outputWitness x.get) ∧
      OutputMeaning Coordinates.group Concrete.primitives i (c.outputWitness x.get) := by
  obtain ⟨view, proof, _, _, _, _, atView, related, atProof, _, _, _, _, row, _⟩ := inputs.outputAt original found
  obtain ⟨bytes, exactProof, valid⟩ := checked.output index i found
  have eq : bytes = proof.extract raw := by
    symm
    simpa [Occurrence.circuitProofBytes, atProof, original.bytes] using exactProof
  obtain ⟨x, atX, sx⟩ := sat.outputs.atLeft found
  refine ⟨view, proof, x, atView, related, atProof, row, eq ▸ valid, atX, sx,
    sx.2.symm ▸ primary_words .output i, ?_, c.output i x ⟨related.cv.valid, related.ephemeral.valid⟩ sx⟩
  simp [Correspondence.project, List.getElem?_map, atX]

end Zcash.Validation.Historical.SaplingAuthorization
