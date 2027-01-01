module

public import Zcash.Validation.Historical.JoinSplitPlan.PackingProofs
public import Zcash.Primitives.Blake2b256.Exec
public import Zcash.Primitives.PHGR.Verifier
public import Zcash.Primitives.EthLib.Base.Hex

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Upgrades.Historical (Era)

/-- The selected formats are the effective wire formats, not numeric aliases
in a legacy transaction header. The containing era is checked separately by
historical preparation and is recovered from the same plan below. -/
def ProofCall.PhgrProfile (call : ProofCall) : Prop :=
  call.input.revision = .phgr ∧
    ((call.format = 2 ∧ call.branchId = Zcash.Upgrades.Historical.branchId .sprout) ∨
      (call.format = 3 ∧ call.branchId = Zcash.Upgrades.Historical.branchId .overwinter))

instance (call : ProofCall) : Decidable call.PhgrProfile := by
  unfold ProofCall.PhgrProfile
  infer_instance

inductive LocalPhgrError where
  | profile
  | keyIdentity
  | hSig
  | verifier (error : PHGR.CheckError)
  deriving Repr

/-- Local PHGR on an existing original plan row. The key is the selected
key decoded from checked bytes; a caller-supplied digest label is not a key.
The implicit constant is already in its input query, not sent as a row. -/
def ProofCall.checkPhgr (call : ProofCall) (key : PHGR.SelectedKey) : Except LocalPhgrError Unit :=
  if !decide call.PhgrProfile then .error .profile
  else if call.input.keySha256 ≠ keySha256 .phgr then .error .keyIdentity
  else if call.hSig ≠ Blake2b256.hash hSigPersonalization call.hSigMessage then .error .hSig
  else (PHGR.checkProof key call.input.packed call.input.proof).mapError .verifier

structure ProofCall.LocalPhgr (call : ProofCall) : Prop where
  profile : call.PhgrProfile
  keyIdentity : call.input.keySha256 = keySha256 .phgr
  hSig : call.hSig = Blake2b256.hash hSigPersonalization call.hSigMessage
  equation : ∃ key : PHGR.SelectedKey, PHGR.ProofEquation key call.input.packed call.input.proof

theorem ProofCall.checkPhgr_iff {call : ProofCall} {key : PHGR.SelectedKey} :
    call.checkPhgr key = .ok () ↔ call.LocalPhgr := by
  have mapped : (PHGR.checkProof key call.input.packed call.input.proof).mapError
      LocalPhgrError.verifier = .ok () ↔ PHGR.checkProof key call.input.packed call.input.proof = .ok () := by
    cases PHGR.checkProof key call.input.packed call.input.proof <;> simp [Except.mapError]
  constructor
  · intro ok
    by_cases profile : call.PhgrProfile
    · by_cases identity : call.input.keySha256 = keySha256 .phgr
      · by_cases digest : call.hSig = Blake2b256.hash hSigPersonalization call.hSigMessage
        · simp [checkPhgr, profile, identity, digest, mapped] at ok
          exact ⟨profile, identity, digest, key, PHGR.checkProof_iff.mp ok⟩
        · simp [checkPhgr, profile, identity, digest] at ok
      · simp [checkPhgr, profile, identity] at ok
    · simp [checkPhgr, profile] at ok
  · rintro ⟨profile, identity, digest, witness, equation⟩
    have checked : PHGR.checkProof key call.input.packed call.input.proof = .ok () := by
      rw [key.unique witness]
      exact PHGR.checkProof_iff.mpr equation
    simp [checkPhgr, profile, identity, digest, checked]

/-- Original eight full 253-bit chunks followed by the remaining 152
source bits. The coefficient order is given by `packChunk_testBit`. -/
theorem phgr_pack_rows (inputs : PublicInputs) :
    pack .phgr inputs.packingBytes = (List.range 9).map fun row =>
      packChunk inputs.packingBytes (row * 253) (if row = 8 then 152 else 253) := by
  simp only [pack, capacity, packingBytes_size, show (272 * 8 + 253 - 1) / 253 = 9 from rfl]
  apply List.map_congr_left
  intro row member
  have bound : row < 9 := List.mem_range.mp member
  congr 1
  split <;> omega

theorem phgr_pack_bound (bytes : ByteArray) {n : Nat} (member : n ∈ pack .phgr bytes) : n < 2 ^ 253 := by
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
  exact (packChunk_lt bytes (index * 253) _).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))

/-- All packed integers survive the scalar-field cast before any proof
verification. This is a property of the original 253-bit source packing. -/
theorem phgrScalars_val (bytes : ByteArray) :
    ((pack .phgr bytes).map PHGR.Fr.ofNat).map PHGR.Fr.toNat = pack .phgr bytes := by
  rw [List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro n member
  exact PHGR.Fr.toNat_ofNat_lt n ((phgr_pack_bound bytes member).trans (by decide))

/-- The hexadecimal label of the original plan denotes the very digest
checked during startup, not merely a caller-supplied key identifier. -/
theorem phgr_key_digest (key : PHGR.SelectedKey) :
    EthLib.Base.hexBytes? (keySha256 .phgr).toList = some (Sha256.hash PHGR.sproutKeyBytes).val := by
  rw [key.digest]
  decide

/-- Original effective grammar, branch, transaction/JoinSplit ordinals, raw
statement and selected verifier equation at a single projected occurrence.
This relates the historical verification algorithm, not extracted witnesses
or a knowledge-soundness claim. -/
structure ProofCall.OriginalPhgr (call : ProofCall) (auth : AuthorizationCall)
    (era : Era) (projection : MixedBlockProjection.Projection) (raw : ByteArray) : Prop where
  localChecked : call.LocalPhgr
  branch : call.branchId = Zcash.Upgrades.Historical.branchId era
  site : call.site ∈ SproutSource.fromOriginal projection
  ordinals : call.job.txIndex = call.site.txIndex ∧ call.job.joinSplitIndex = call.site.joinSplitIndex
  grammar : ∃ view : TransactionView, projection.view.transactions[call.site.txIndex]? = some view.supported ∧
    view.format = call.format ∧ view.span = auth.transaction ∧ view.bytes = raw ∧
    view.authorization = some auth.authorization
  wire : ∃ first last, call.site.description.Wire first last ∧ first.bytes = raw
  wireRevision : Description.revision call.site.description = .phgr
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
  publicBytes : call.publicBytes = call.input.inputs.packingBytes
  packed : call.input.packed = pack .phgr call.publicBytes

theorem ProofCall.OriginalPhgr.proofSize {call : ProofCall} {auth era projection raw}
    (source : call.OriginalPhgr auth era projection raw) : (call.proofSpan.extract raw).size = 296 := by
  obtain ⟨_, _, wire, bytes⟩ := source.wire
  rw [source.proofSpan, ← bytes]
  simpa only [source.wireRevision] using proofPayload_size wire

theorem ProofCall.OriginalPhgr.eraAllowed {call : ProofCall} {auth era projection raw}
    (source : call.OriginalPhgr auth era projection raw) :
    (call.format = 2 ∧ era = .sprout) ∨ (call.format = 3 ∧ era = .overwinter) := by
  obtain ⟨_, profile⟩ := source.localChecked.profile
  rw [source.branch] at profile
  cases era <;> simp [Zcash.Upgrades.Historical.branchId] at profile ⊢ <;> tauto

theorem ProofCall.OriginalPhgr.selectedEquation {call : ProofCall} {auth era projection raw}
    (source : call.OriginalPhgr auth era projection raw) (key : PHGR.SelectedKey) :
    PHGR.ProofEquation key (pack .phgr call.input.inputs.packingBytes) (call.proofSpan.extract raw) := by
  obtain ⟨actual, eq⟩ := source.localChecked.equation
  rw [← actual.unique key, ← source.publicBytes, ← source.packed, ← source.proofBytes]
  exact eq

theorem ProofCall.OriginalPhgr.scalarArity {call : ProofCall} {auth era projection raw}
    (source : call.OriginalPhgr auth era projection raw) : call.input.packed.length = PHGR.phgrArity := by
  rw [source.packed, source.publicBytes]
  exact packed_arity .phgr call.input.inputs

theorem ProofCall.OriginalPhgr.scalarValues {call : ProofCall} {auth era projection raw}
    (source : call.OriginalPhgr auth era projection raw) :
    ((pack .phgr call.input.inputs.packingBytes).map PHGR.Fr.ofNat).map PHGR.Fr.toNat = call.input.packed := by
  rw [source.packed, source.publicBytes]
  exact phgrScalars_val _

/-- Attach the local equation to the exact original selection, reusing the
wire and projection lemmas rather than parsing a detached second copy. -/
theorem originalPhgr_of_plan {sourceSha sourceBlake sha blake cursor projection prepared inventory tx row}
    (source : MixedBlockProjection.Source sourceSha sourceBlake cursor projection)
    (planned : plan sha blake prepared projection = .ok inventory) (selected : tx ∈ inventory)
    (rowSelected : row ∈ tx.proofs) (verified : row.LocalPhgr) :
    row.OriginalPhgr tx.authorization prepared.era projection cursor.bytes := by
  obtain ⟨first, last, wire, bytes, span, proof, revision, _, _, _, publicBytes, packed⟩ :=
    proof_bytes_source source planned selected rowSelected
  obtain ⟨site, statement, _, txIndex, jsIndex, _⟩ := proof_source planned selected rowSelected
  have message := (proof_hSig_original source planned selected rowSelected).1
  have packing := packingBytes_original wire row.hSig
  rw [bytes, ← statement, ← publicBytes] at packing
  rw [verified.profile.1] at revision packed
  refine ⟨verified, ?_, site, ⟨txIndex, jsIndex⟩, ?_, ⟨first, last, wire, bytes⟩, revision.symm,
    span, proof, statement, ?_, packing, publicBytes, packed⟩
  · obtain ⟨_, _, _, _, _, proofs⟩ := transaction_source planned selected
    rw [proofs] at rowSelected
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp rowSelected
    rfl
  · obtain ⟨target, msg, ⟨_, ordinal, atView, _, authorized⟩, _, auth, proofs⟩ := transaction_source planned selected
    have original := ((SproutSource.mixed_wire source).transaction_at atView).2.1
    rw [proofs] at rowSelected
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp rowSelected
    rw [auth]
    exact ⟨target.view, by simpa [makeProof, ordinal] using atView, rfl, rfl, original, authorized⟩
  · rw [verified.hSig, message]

end Zcash.Validation.Historical.JoinSplitPlan
