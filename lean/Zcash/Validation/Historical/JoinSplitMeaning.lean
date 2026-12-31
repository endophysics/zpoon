module

public import Zcash.Validation.Historical.JoinSplitPlan.LocalGroth16
public import Zcash.Pools.Sprout.Statement.Relation
public import Zcash.Pools.Sprout.Statement.Ed25519

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Primitives.Historical
open Zcash.Pools.Sprout.Statement

/-- The selected verifier accepted these exact consumed bytes, key and packed
inputs. This is not a claim about whether the prover knew any witness. -/
def ProofCall.Accepted (call : ProofCall) (native : HistoricalPrimitives) : Prop :=
  match call.input.revision with
  | .phgr => native.phgrProof call.observation
  | .groth16 => native.groth16Proof call.observation

theorem ProofCall.accepted_of_receipt {call : ProofCall} {receipt : Receipt} {native context}
    (kind : call.job.kind = proofKind call.input.revision)
    (matched : (Call.proof call).matches receipt)
    (meaning : SourceNativeJob native context receipt.job receipt) : call.Accepted native := by
  obtain ⟨_, _, job, observed, _⟩ := matched
  have run := meaning.2
  rw [job, kind] at run
  cases rev : call.input.revision
  · obtain ⟨_, result, same, ok⟩ := (show receipt.sigops = 0 ∧ ∃ c,
        receipt.sproutProof = some c ∧ native.phgrProof c by simpa [rev, proofKind] using run)
    have eq := Option.some.inj (same.symm.trans observed)
    simpa [ProofCall.Accepted, rev, eq] using ok
  · obtain ⟨_, result, same, ok⟩ := (show receipt.sigops = 0 ∧ ∃ c,
        receipt.sproutProof = some c ∧ native.groth16Proof c by simpa [rev, proofKind] using run)
    have eq := Option.some.inj (same.symm.trans observed)
    simpa [ProofCall.Accepted, rev, eq] using ok

theorem AuthorizationCall.accepted_of_receipt {call : AuthorizationCall} {receipt : Receipt} {native context}
    (kind : call.job.kind = .joinSplitSignature)
    (matched : (Call.signature call).matches receipt)
    (meaning : SourceNativeJob native context receipt.job receipt) :
    native.joinSplitAuthorization call.observation := by
  obtain ⟨_, _, job, observed, _⟩ := matched
  have run := meaning.2
  rw [job, kind] at run
  obtain ⟨_, result, same, ok⟩ := (show receipt.sigops = 0 ∧ ∃ c,
      receipt.sproutSignature = some c ∧ native.joinSplitAuthorization c from run)
  exact Option.some.inj (same.symm.trans observed) ▸ ok

/-- Choice of actual verified implementation, distinct from era. The two
legacy implementations have separate residual obligations even when their
observable verification contracts agree. -/
inductive Ed25519Adapter where
  | sodium1015
  | sodium1018ZcashPatches
  | zip215

/-- Implementation-level meaning. For the two legacy adapters this uses the
upstream 1.0.15 `ref10/open.c` rule (respectively the compatibility patches in
zcashd's 1.0.18 build), not a claim of equivalence to the protocol statement. -/
def Ed25519Adapter.Valid (adapter : Ed25519Adapter) (sha512 : Ed25519.Sha512)
    (input : SignatureInput) : Prop :=
  match adapter with
  | .sodium1015 | .sodium1018ZcashPatches => Ed25519.LegacySodiumValid sha512 input
  | .zip215 => input.revision = .canopy ∧ Ed25519.Valid sha512 input

/-- The residual correspondence to the selected implementation is only
about this authorized call; the transport comparison is proved separately. -/
def AuthorizationCall.AdapterMeaning (call : AuthorizationCall) (native : HistoricalPrimitives)
    (adapter : Ed25519Adapter) (sha512 : Ed25519.Sha512) : Prop :=
  native.joinSplitAuthorization call.observation → adapter.Valid sha512 call.input

/-- Residual circuit semantics at one revision and verifying key. Circuit
assignments and protocol witnesses are distinct; the latter are obtained by
a specific projection, not opaque transaction authorization. -/
structure CircuitModel where
  Assignment : Type
  satisfies : Zcash.Pools.Sprout.ProofRevision → String → List Nat → Assignment → Prop
  witness : Assignment → Option Witness

def CircuitModel.Satisfies (circuit : CircuitModel) (input : ProofInput)
    (assignment : circuit.Assignment) : Prop :=
  circuit.satisfies input.revision input.keySha256 input.packed assignment

/-- Extraction is an assumption on this exact accepted proof and key, not an
instance installed for PHGR or Groth16. In particular historical BCTV14 has a
known soundness caveat; strict verifier compatibility is not an extractor. -/
def ProofCall.Extracts (call : ProofCall) (native : HistoricalPrimitives) (circuit : CircuitModel) : Prop :=
  call.Accepted native → ∃ a : circuit.Assignment, circuit.Satisfies call.input a

/-- An assignment can remember which verifier actually accepted its proof.
The local alternative is an exact decoded equation, not an interpretation
of the native Groth16 predicate. -/
def ProofCall.AcceptedOrLocal (call : ProofCall) (native : HistoricalPrimitives) : Prop :=
  call.Accepted native ∨ call.LocalGroth16

/-- Conditional extraction for the original proof and concretely selected
Sprout Groth16 key. No native verdict is needed or implied. -/
def ProofCall.LocalExtracts (call : ProofCall) (circuit : CircuitModel) : Prop :=
  call.LocalGroth16 → ∃ a : circuit.Assignment, circuit.Satisfies call.input a

/-- Separate assumed circuit/setup correspondence: a satisfying assignment
for this key and packed vector projects to a witness for this exact logical
tuple. An accepted historical proof does not establish this premise either. -/
def ProofCall.CircuitCorrespondence (call : ProofCall) (circuit : CircuitModel) : Prop :=
  ∀ a : circuit.Assignment, circuit.Satisfies call.input a →
    ∃ w, circuit.witness a = some w ∧ Holds call.input.inputs w

private theorem statement_of_assignment {call : ProofCall} {circuit : CircuitModel}
    (assignment : ∃ a, circuit.Satisfies call.input a) (correct : call.CircuitCorrespondence circuit) :
    ∃ a w, circuit.Satisfies call.input a ∧ circuit.witness a = some w ∧
      Holds call.input.inputs w ∧ w.hiddenDelta = publicDelta call.input.inputs := by
  obtain ⟨a, aSat⟩ := assignment
  obtain ⟨w, decoded, holds⟩ := correct a aSat
  exact ⟨a, w, aSat, decoded, holds, holds.balance.hiddenDelta⟩

theorem ProofCall.statement {call : ProofCall} {native circuit} (accepted : call.Accepted native)
    (extracts : call.Extracts native circuit) (correct : call.CircuitCorrespondence circuit) :
    ∃ a w, circuit.Satisfies call.input a ∧ circuit.witness a = some w ∧
      Holds call.input.inputs w ∧ w.hiddenDelta = publicDelta call.input.inputs :=
  statement_of_assignment (extracts accepted) correct

theorem ProofCall.localStatement {call : ProofCall} {circuit} (accepted : call.LocalGroth16)
    (extracts : call.LocalExtracts circuit) (correct : call.CircuitCorrespondence circuit) :
    ∃ a w, circuit.Satisfies call.input a ∧ circuit.witness a = some w ∧
      Holds call.input.inputs w ∧ w.hiddenDelta = publicDelta call.input.inputs :=
  statement_of_assignment (extracts accepted) correct

end Zcash.Validation.Historical.JoinSplitPlan
