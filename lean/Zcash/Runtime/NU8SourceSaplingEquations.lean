module

public import Zcash.Runtime.NU8SourceSaplingDecode
public import Zcash.Experimental.NU8.Acceptance.SaplingLocal
public import Zcash.Primitives.Groth16.Verifier
import all Zcash.Experimental.NU8.Acceptance.SaplingLocal

@[expose] public section

namespace Zcash.Runtime.NU8SourceSapling
open Zcash.Types Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives Zcash.Validation.Historical
open Zcash.Experimental.NU8 Acceptance
open Zcash.Experimental.NU8.Authorization.Shielded (Call)
open SaplingAuthorization (Rows)

/-- The selected verification key, original compressed proof and explicit
instance vector are interpreted by the independent Groth16 equation. -/
def ProofEquation (keys : SaplingGroth16.Keys) (kind : SaplingCircuitKind)
    (rows : List (List Hash32)) (bytes : ByteArray) : Prop :=
  ∃ x : kind.Inputs, rows = [(kind.instances x).map encodeBase] ∧
    Groth16.SaplingProofEquation (keys.get kind) x bytes

/-- Canonical verification-key encoding and the role-specific RedJubjub
protocol equation, including the original signature encoding. -/
def SignatureEquation (role : Zcash.Primitives.RedJubjub.Role) (key : Hash32)
    (message : Blake2b256.Digest) (bytes : ByteArray) : Prop :=
  ∃ p : Jubjub.Represented, p.val.Decodes key ∧
    Zcash.Primitives.RedJubjub.ProtocolValid role p.val message.val bytes

def CallEquation (keys : SaplingGroth16.Keys) : Call → Prop
  | ⟨.spendProof _, .proof rows bytes⟩ => ProofEquation keys .spend rows bytes
  | ⟨.outputProof _, .proof rows bytes⟩ => ProofEquation keys .output rows bytes
  | ⟨.spendSignature _, .signature key msg bytes⟩ => SignatureEquation .spendAuth key msg bytes
  | ⟨.binding, .signature key msg bytes⟩ => SignatureEquation .binding key msg bytes
  | _ => False

private theorem proof_iff {keys kind rows bytes} :
    ProofEquation keys kind rows bytes ↔ LocalSaplingCheck.Proof keys kind rows bytes := by
  constructor
  · rintro ⟨x,encoded,eq⟩
    exact ⟨x,encoded,Groth16.checkSaplingProof_iff.mpr eq⟩
  · rintro ⟨x,encoded,ok⟩
    exact ⟨x,encoded,Groth16.checkSaplingProof_iff.mp ok⟩

private theorem signature_iff {role key msg bytes} :
    SignatureEquation role key msg bytes ↔
      Zcash.Primitives.RedJubjub.verify role key.toWireBytes msg.val bytes = true := by
  rw [Zcash.Primitives.RedJubjub.verify_protocol_iff]
  constructor
  · rintro ⟨p,h,valid⟩
    exact ⟨p,congrArg Hash32.toWireBytes h,valid⟩
  · rintro ⟨p,h,valid⟩
    have same := congrArg Hash32.ofWireBytes h
    change Hash32.ofWireBytes p.val.representation.toWireBytes = Hash32.ofWireBytes key.toWireBytes at same
    simp only [Hash32.ofWireBytes_toWireBytes,Option.some.injEq] at same
    exact ⟨p,same,valid⟩

/-- On exact call arguments, the concrete verifier interpretation is
equivalent to the independent selected equations and canonical encodings. -/
theorem callEquation_iff {keys c} : CallEquation keys c ↔ LocalSaplingCheck.ValidCall keys c := by
  cases c with
  | mk role args => cases role <;> cases args <;>
      simp [CallEquation,LocalSaplingCheck.ValidCall,proof_iff,signature_iff]

private theorem SignatureEquation.onPoint {role p key message bytes} (wf : p.WellFormed)
    (encoded : p.Decodes key) (h : SignatureEquation role key message bytes) :
    Zcash.Primitives.RedJubjub.ProtocolValid role p message.val bytes := by
  obtain ⟨q, there, equation⟩ := h
  have same : p = q.val := congrArg Subtype.val
    (Jubjub.unique (p := ⟨p,wf⟩) (q := q) (encoded.trans there.symm))
  rw [same]
  exact equation

private theorem rows_of_index {R S : α → β → Prop} {as : List α} {bs : List β} (rows : Rows R as bs)
    (rel : ∀ (i : Nat) a b, as[i]? = some a → bs[i]? = some b → R a b → S a b) : Rows S as bs := by
  induction rows with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (rel 0 _ _ rfl rfl h) (ih (fun i a b ha hb => rel (i+1) a b ha hb))

private theorem atCall {keys w} (x : RedJubjub.Inputs w)
    (valid : ∀ c ∈ x.steps.map RedJubjub.Step.call, CallEquation keys c)
    {n : Nat} {c : Call} (atStep : x.steps[n]?.map RedJubjub.Step.call = some c) : CallEquation keys c :=
  valid c (List.mem_of_getElem? (by simpa only [List.getElem?_map] using atStep))

/-- Retrieve exactly the local proof/signature obligations from the ordered
source-call equations; the independent source key is the commitment fold. -/
@[no_expose] def checked_of_equations {keys w} (x : RedJubjub.Inputs w)
    (valid : ∀ c ∈ x.steps.map RedJubjub.Step.call, CallEquation keys c) :
    LocalSaplingCheck.Checked keys w := by
  refine ⟨x, rows_of_index x.spendSource ?_, rows_of_index x.outputSource ?_, ?_⟩
  · intro i s input hs hi _
    obtain ⟨proofAt,sigAt,_⟩ := x.spendAt hs hi
    have proof : ProofEquation keys .spend [input.val.instanceValues.map encodeBase] (s.proof.extract w.raw) :=
      atCall x valid proofAt
    have signature : SignatureEquation .spendAuth input.val.rk.representation s.message
        (s.signature.extract w.raw) := atCall x valid (n := 2*i+1)
      (c := ⟨.spendSignature i, .signature input.val.rk.representation s.message (s.signature.extract w.raw)⟩)
      (by rw [sigAt]; rfl)
    exact ⟨SaplingLocal.exactProof (proof_iff.mp proof), signature.onPoint input.property rfl⟩
  · intro i o input ho hi _
    have proof : ProofEquation keys .output [input.instanceValues.map encodeBase] (o.proof.extract w.raw) :=
      atCall x valid (x.outputAt ho hi).1
    exact SaplingLocal.exactProof (proof_iff.mp proof)
  · have signature : SignatureEquation .binding x.bindingPoint.representation w.bindingMessage
        (w.binding.extract w.raw) := atCall x valid (n := 2*w.spends.length+w.outputs.length)
      (c := ⟨.binding,.signature x.bindingPoint.representation w.bindingMessage (w.binding.extract w.raw)⟩)
      (by rw [x.bindingAt]; rfl)
    exact signature.onPoint x.bindingWellFormed rfl

/-- Compatibility is required only for the selected Sapling primitive
components, not for Action proofs, tree operations or other meanings. -/
def Compatible (m : Meaning) (keys : SaplingGroth16.Keys) : Prop :=
  ∀ j, j.pool = .sapling → ∀ c, LocalSaplingCheck.ValidCall keys c → m.shielded.meaning j c

theorem concrete_iff {keys m j c} (pool : j.pool = .sapling) :
    (SaplingLocal.meaning keys m).shielded.meaning j c ↔ LocalSaplingCheck.ValidCall keys c := by
  cases c with
  | mk role args =>
    cases role <;> cases args <;>
      simp_all [LocalSaplingCheck.ValidCall, MixedShielded.Primitives.meaning,
        SaplingLocal.meaning, SaplingLocal.primitives, RedJubjub.primitives]

theorem Compatible.concrete (keys : SaplingGroth16.Keys) (m : Meaning) :
    Compatible (SaplingLocal.meaning keys m) keys :=
  fun _ pool _ valid => (concrete_iff pool).mpr valid

end Zcash.Runtime.NU8SourceSapling
