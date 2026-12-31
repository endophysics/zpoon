module

public import Zcash.Validation.Historical.JoinSplitPlan.PackingProofs
public import Zcash.Primitives.Blake2b256.Exec

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Primitives
open Zcash.Primitives.Groth16

inductive LocalGroth16Error where
  | profile
  | keyIdentity
  | hSig
  | verifier (error : CheckError)
  deriving Repr

/-- The caller schedules this on the original plan row, which already carries
its logical tuple, byte order and unreduced multipacking. Check the concrete
hash on this message even if the plan used a provider for personalized
hashing. Do not execute a second independent transaction/JoinSplit parser. -/
def ProofCall.checkGroth16 (call : ProofCall) (key : SelectedSproutKey) : Except LocalGroth16Error Unit :=
  if call.format = 4 ∧ call.input.revision = .groth16 then
    if call.input.keySha256 = keySha256 .groth16 then
      if call.hSig = Blake2b256.hash hSigPersonalization call.hSigMessage then
        (checkSproutProof key (groth16Scalars call.input.packed) call.input.proof).mapError .verifier
      else .error .hSig
    else .error .keyIdentity
  else .error .profile

/-- This tuple was checked by the selected concrete verifier, not by a
native authorization job. It makes no claim about knowledge or setup. Its
binding to the original transaction and proof interval is established by
`originalGroth16_of_plan`, not by treating a detached call as a wire parser. -/
structure ProofCall.LocalGroth16 (call : ProofCall) : Prop where
  format : call.format = 4
  revision : call.input.revision = .groth16
  keyIdentity : call.input.keySha256 = keySha256 .groth16
  hSig : call.hSig = Blake2b256.hash hSigPersonalization call.hSigMessage
  equation : ∃ key : SelectedSproutKey,
    SproutProofEquation key (groth16Scalars call.input.packed) call.input.proof

theorem ProofCall.checkGroth16_iff {call : ProofCall} {key : SelectedSproutKey} :
    call.checkGroth16 key = .ok () ↔ call.LocalGroth16 := by
  have mapped : (checkSproutProof key (groth16Scalars call.input.packed) call.input.proof).mapError
      LocalGroth16Error.verifier = .ok () ↔
      checkSproutProof key (groth16Scalars call.input.packed) call.input.proof = .ok () := by
    cases checkSproutProof key (groth16Scalars call.input.packed) call.input.proof <;> simp [Except.mapError]
  constructor
  · intro ok
    by_cases profile : call.format = 4 ∧ call.input.revision = .groth16
    · by_cases identity : call.input.keySha256 = keySha256 .groth16
      · by_cases digest : call.hSig = Blake2b256.hash hSigPersonalization call.hSigMessage
        · simp only [checkGroth16, ite_eq_left profile, ite_eq_left identity, ite_eq_left digest, mapped] at ok
          exact ⟨profile.1, profile.2, identity, digest, key, checkSproutProof_iff.mp ok⟩
        · simp [checkGroth16, profile, identity, digest] at ok
      · simp [checkGroth16, profile, identity] at ok
    · simp [checkGroth16, profile] at ok
  · rintro ⟨format, revision, identity, digest, witness, equation⟩
    rw [checkGroth16, ite_eq_left ⟨format, revision⟩, ite_eq_left identity, ite_eq_left digest, mapped,
      checkSproutProof_iff, key.unique witness]
    exact equation

theorem ProofCall.localGroth16_of_check {call : ProofCall} {key : SelectedSproutKey}
    (ok : call.checkGroth16 key = .ok ()) : call.LocalGroth16 := checkGroth16_iff.mp ok

/-- The exact source-specific statement. The two ordinals are in `call.site`;
this claim uses that occurrence's grammar and intervals, not a byte match
against any other copy of the same proof. -/
structure ProofCall.OriginalGroth16 (call : ProofCall) (auth : AuthorizationCall)
    (raw : ByteArray) : Prop where
  localChecked : call.LocalGroth16
  wire : ∃ first last, call.site.description.Wire first last ∧ first.bytes = raw
  wireRevision : Description.revision call.site.description = .groth16
  proofSpan : call.proofSpan = Description.proofSpan call.site.description
  proofBytes : call.input.proof = call.proofSpan.extract raw
  statement : call.input.inputs = logicalInputs call.site.description call.hSig
  hSigOriginal : let offset := call.site.description.span.start
    call.hSig = Blake2b256.hash hSigPersonalization
      (raw.extract (offset + 208) (offset + 240) ++ raw.extract (offset + 48) (offset + 80) ++
        raw.extract (offset + 80) (offset + 112) ++ auth.authorization.publicKey.extract raw)
  packingOriginal : let offset := call.site.description.span.start
    let field := fun a b => raw.extract (offset + a) (offset + b)
    call.publicBytes = field 16 48 ++ call.hSig.val ++ field 48 80 ++ field 240 272 ++ field 80 112 ++
      field 272 304 ++ field 112 144 ++ field 144 176 ++ field 0 8 ++ field 8 16
  packed : call.input.packed = pack .groth16 call.publicBytes
  equation : ∃ key : SelectedSproutKey,
    SproutProofEquation key (groth16Scalars (pack .groth16 call.publicBytes)) (call.proofSpan.extract raw)

theorem ProofCall.OriginalGroth16.proofSize {call : ProofCall} {auth raw}
    (source : call.OriginalGroth16 auth raw) : (call.proofSpan.extract raw).size = 192 := by
  obtain ⟨first, last, wire, bytes⟩ := source.wire
  rw [source.proofSpan, ← bytes]
  simpa only [source.wireRevision] using proofPayload_size wire

theorem ProofCall.OriginalGroth16.scalarArity {call : ProofCall} {auth raw}
    (source : call.OriginalGroth16 auth raw) :
    (groth16Scalars (pack .groth16 call.publicBytes)).length = sproutArity := by
  obtain ⟨_, equation⟩ := source.equation
  exact equation.arity

theorem ProofCall.OriginalGroth16.canonicalScalars {call : ProofCall} {auth raw}
    (source : call.OriginalGroth16 auth raw) :
    (groth16Scalars (pack .groth16 call.publicBytes)).map ZMod.val = call.input.packed := by
  rw [groth16Scalars_val, source.packed]

/-- Combine the verifier with the plan theorem for this original occurrence.
The checked hSig is specifically the existing concrete BLAKE2b-256 hash;
there is no remaining hash-provider premise for this message. -/
theorem originalGroth16_of_plan {sourceSha sourceBlake sha blake cursor projection prepared inventory tx row}
    (source : MixedBlockProjection.Source sourceSha sourceBlake cursor projection)
    (planned : plan sha blake prepared projection = .ok inventory) (selected : tx ∈ inventory)
    (rowSelected : row ∈ tx.proofs) (verified : row.LocalGroth16) :
    row.OriginalGroth16 tx.authorization cursor.bytes := by
  obtain ⟨first, last, wire, bytes, span, proof, revision, _, _, _, publicBytes, packed⟩ :=
    proof_bytes_source source planned selected rowSelected
  have statement := (proof_source planned selected rowSelected).2.1
  have message := (proof_hSig_original source planned selected rowSelected).1
  have packing := packingBytes_original wire row.hSig
  rw [bytes, ← statement, ← publicBytes] at packing
  rw [verified.revision] at revision packed
  refine ⟨verified, ⟨first, last, wire, bytes⟩, revision.symm, span, proof, statement,
    ?_, packing, packed, ?_⟩
  · rw [verified.hSig, message]
  · rw [← packed, ← proof]
    exact verified.equation

end Zcash.Validation.Historical.JoinSplitPlan
