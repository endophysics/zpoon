module

public import Zcash.Validation.Historical.JoinSplitPlan.SourceProofs

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Types (Hash32)
open Zcash.Encoding.Fields (Cursor Span BytesSpec appendLE appendLE_size appendLE_prefix
  bytesSpec_span_valid bytesSpec_length)
open Zcash.Encoding.Words (Hash32WireSpec UInt32WireSpec)
open Zcash.Pools.Sprout
open Zcash.Transaction
open Zcash.Transaction.JoinSplitAuthorization (AuthorizationView AuthorizationWireSpec AuthorizationOptionWireSpec)

/-- The order on the original raw bytes, independent of the fast append
implementation. The personalization is a BLAKE parameter-block field. -/
theorem hSigMessage_bytes (seed nf0 nf1 : Hash32) (key : ByteArray) :
    hSigMessage seed nf0 nf1 key = seed.toWireBytes ++ nf0.toWireBytes ++ nf1.toWireBytes ++ key := by
  simp [hSigMessage, Hash32.appendWireBytes_eq, ByteArray.fastAppend_eq,
    show ByteArray.emptyWithCapacity 128 = ByteArray.empty from rfl]

theorem hSigMessage_size (seed nf0 nf1 : Hash32) (key : ByteArray) (width : key.size = 32) :
    (hSigMessage seed nf0 nf1 key).size = 128 := by
  rw [hSigMessage_bytes]
  simp [width]

theorem packingBytes_size (inputs : PublicInputs) : inputs.packingBytes.size = 272 := by
  simp [PublicInputs.packingBytes, Hash32.appendWireBytes_eq, appendLE_size,
    show ByteArray.emptyWithCapacity 272 = ByteArray.empty from rfl]

/-- Both instances have exactly nine external rows. PHGR's last row contains
152 source bits; Groth16's last row contains 144. The implicit one is not an
extra encoded input. -/
theorem packed_arity (revision : ProofRevision) (inputs : PublicInputs) :
    (pack revision inputs.packingBytes).length = 9 := by
  simp only [pack, List.length_map, List.length_range, packingBytes_size]
  cases revision <;> decide

theorem hSig_output_bytes (description : SproutSource.Description) (digest : HDigest) :
    (logicalInputs description digest).hSig.toWireBytes = digest.val :=
  Hash32.toWireBytes_ofWireBytes32 digest.val digest.property

private theorem scalarAndProof {description : SproutSource.Description} {first last : Cursor}
    (wire : description.Wire first last) :
    description.span.start = first.position ∧ ∃ afterScalars afterProof,
      Fields.ScalarWireSpec first description.scalars afterScalars ∧
      BytesSpec (match Description.revision description with | .phgr => 296 | .groth16 => 192)
        afterScalars (Description.proofSpan description) afterProof := by
  cases description with
  | phgr view =>
    obtain ⟨start, _, afterOld, afterNew, afterAnchor, afterNull0, afterNull1, afterCm0, afterCm1,
      afterEph, afterSeed, afterMac0, after, afterProof, _, old, new, anchor, null0, null1,
      cm0, cm1, eph, seed, mac0, mac1, proof, _, _⟩ := wire
    exact ⟨start, after, afterProof, ⟨afterOld, afterNew, afterAnchor, afterNull0, afterNull1,
      afterCm0, afterCm1, afterEph, afterSeed, afterMac0, old, new, anchor, null0, null1,
      cm0, cm1, eph, seed, mac0, mac1⟩, proof⟩
  | groth16 view =>
    obtain ⟨start, _, after, afterProof, _, scalars, proof, _, _⟩ := wire
    exact ⟨start, after, afterProof, scalars, proof⟩

private theorem hashConsumes {hash : Hash32} {before after : Cursor}
    (wire : Hash32WireSpec before hash after) : before.Consumes after 32 := by
  obtain ⟨_, le, _⟩ := wire
  exact le.1

private theorem valueConsumes {value : UInt64} {before after : Cursor}
    (wire : Fields.UInt64WireSpec before value after) : before.Consumes after 8 := by
  obtain ⟨_, le, _⟩ := wire
  exact le.1

private theorem raw_hash_field {original before after : Cursor} {hash : Hash32} {offset : Nat}
    (wire : Hash32WireSpec before hash after) (previous : original.Consumes before offset) :
    original.bytes.extract (original.position + offset) (original.position + (offset + 32)) = hash.toWireBytes := by
  have pos := (previous.trans (hashConsumes wire)).position_eq
  rw [← previous.position_eq, ← pos, ← previous.bytes_eq]
  exact wire.source_extract_eq_toWireBytes

private theorem raw_value_field {original before after : Cursor} {value : UInt64} {offset : Nat}
    (wire : Fields.UInt64WireSpec before value after) (previous : original.Consumes before offset) :
    original.bytes.extract (original.position + offset) (original.position + (offset + 8)) =
      appendLE ByteArray.empty 8 value.toNat := by
  have pos := (previous.trans (valueConsumes wire)).position_eq
  rw [← previous.position_eq, ← pos, ← previous.bytes_eq]
  exact wire.source_extract

private theorem raw_prefix_fields {first after : Cursor} {s : Fields.Scalars}
    (wire : Fields.ScalarWireSpec first s after) :
    let atOffset := fun start stop => first.bytes.extract (first.position + start) (first.position + stop)
    atOffset 0 8 = appendLE ByteArray.empty 8 s.vpubOld.toNat ∧
      atOffset 8 16 = appendLE ByteArray.empty 8 s.vpubNew.toNat ∧
      atOffset 16 48 = s.anchor.toWireBytes ∧
      atOffset 48 80 = s.nullifiers.1.toWireBytes ∧
      atOffset 80 112 = s.nullifiers.2.toWireBytes ∧
      atOffset 112 144 = s.commitments.1.toWireBytes ∧
      atOffset 144 176 = s.commitments.2.toWireBytes ∧
      atOffset 208 240 = s.randomSeed.toWireBytes ∧
      atOffset 240 272 = s.macs.1.toWireBytes ∧ atOffset 272 304 = s.macs.2.toWireBytes := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, old, new, anchor, nf0, nf1, cm0, cm1, epk, seed, mac0, mac1⟩ := wire
  have oldEnd := valueConsumes old
  have newEnd := oldEnd.trans (valueConsumes new)
  have anchorEnd := newEnd.trans (hashConsumes anchor)
  have nf0End := anchorEnd.trans (hashConsumes nf0)
  have nf1End := nf0End.trans (hashConsumes nf1)
  have cm0End := nf1End.trans (hashConsumes cm0)
  have cm1End := cm0End.trans (hashConsumes cm1)
  have epkEnd := cm1End.trans (hashConsumes epk)
  have seedEnd := epkEnd.trans (hashConsumes seed)
  have mac0End := seedEnd.trans (hashConsumes mac0)
  refine ⟨?_, raw_value_field new oldEnd, raw_hash_field anchor newEnd, raw_hash_field nf0 anchorEnd,
    raw_hash_field nf1 nf0End, raw_hash_field cm0 nf1End, raw_hash_field cm1 cm0End,
    raw_hash_field seed epkEnd, raw_hash_field mac0 seedEnd, raw_hash_field mac1 mac0End⟩
  dsimp only
  rw [← oldEnd.position_eq]
  exact old.source_extract

/-- Read the hSig message directly from three exact ranges of the original
JoinSplit followed by the same transaction key. The ephemeral key and
ciphertexts are not read by this message construction. -/
theorem hSigMessage_original {description : SproutSource.Description} {first last : Cursor}
    (wire : description.Wire first last) (key : ByteArray) :
    messageFor key description =
      first.bytes.extract (description.span.start + 208) (description.span.start + 240) ++
      first.bytes.extract (description.span.start + 48) (description.span.start + 80) ++
      first.bytes.extract (description.span.start + 80) (description.span.start + 112) ++ key := by
  obtain ⟨start, _, _, scalar, _⟩ := scalarAndProof wire
  obtain ⟨_, _, _, nf0, nf1, _, _, seed, _, _⟩ := raw_prefix_fields scalar
  dsimp only at nf0 nf1 seed
  rw [start, seed, nf0, nf1]
  exact hSigMessage_bytes _ _ _ _

/-- The physical packing bytes are a rearrangement of exact original wire
slices plus the actual raw hSig output. This distinguishes signed amount
interpretation from the wire bit pattern before contextual admission. -/
theorem packingBytes_original {description : SproutSource.Description} {first last : Cursor}
    (wire : description.Wire first last) (digest : HDigest) :
    let atOffset := fun start stop => first.bytes.extract (description.span.start + start) (description.span.start + stop)
    (logicalInputs description digest).packingBytes =
      atOffset 16 48 ++ digest.val ++ atOffset 48 80 ++ atOffset 240 272 ++ atOffset 80 112 ++
      atOffset 272 304 ++ atOffset 112 144 ++ atOffset 144 176 ++ atOffset 0 8 ++ atOffset 8 16 := by
  obtain ⟨start, _, _, scalar, _⟩ := scalarAndProof wire
  obtain ⟨old, new, anchor, nf0, nf1, cm0, cm1, _, mac0, mac1⟩ := raw_prefix_fields scalar
  dsimp only at old new anchor nf0 nf1 cm0 cm1 mac0 mac1 ⊢
  rw [start, old, new, anchor, nf0, nf1, cm0, cm1, mac0, mac1]
  unfold PublicInputs.packingBytes
  dsimp only
  rw [appendLE_prefix, appendLE_prefix]
  simp only [Hash32.appendWireBytes_eq, hSig_output_bytes,
    show ByteArray.emptyWithCapacity 272 = ByteArray.empty from rfl, ByteArray.empty_append]
  rfl

/-- Framing provides exactly the original opaque payload, not a decoded proof
point or an acceptance claim. -/
theorem proofPayload_size {description : SproutSource.Description} {first last : Cursor}
    (wire : description.Wire first last) :
    ((Description.proofSpan description).extract first.bytes).size =
      match Description.revision description with | .phgr => 296 | .groth16 => 192 := by
  obtain ⟨_, afterScalars, _, scalar, proof⟩ := scalarAndProof wire
  rw [← scalar.consumes.bytes_eq]
  exact (Span.extract_size (bytesSpec_span_valid proof)).trans (bytesSpec_length proof)

private theorem authSizesFromTail {α : Type} {items : List α} {option : Option AuthorizationView}
    {auth : AuthorizationView} {before after : Cursor}
    (tail : AuthorizationOptionWireSpec before items option after) (present : option = some auth) :
    (auth.publicKey.extract before.bytes).size = 32 ∧ (auth.signature.extract before.bytes).size = 64 := by
  subst option
  cases items with
  | nil => cases tail
  | cons _ _ =>
    have wire : AuthorizationWireSpec before auth after := tail
    exact wire.materialize_sizes

private theorem u32Bytes {before after : Cursor} {v : UInt32}
    (wire : UInt32WireSpec before v after) : after.bytes = before.bytes := by
  obtain ⟨_, le, _⟩ := wire
  exact le.1.bytes_eq

private theorem viewAuthWidths {view : TransactionView} {auth : AuthorizationView}
    (wire : Supported.ViewWireSpec view.supported.cursor view.supported view.supported.next)
    (present : view.authorization = some auth) :
    (auth.publicKey.extract view.bytes).size = 32 ∧ (auth.signature.extract view.bytes).size = 64 := by
  cases view with
  | effectiveV2 v =>
    change EffectiveV2.ViewWireSpec v.cursor v _ at wire
    obtain ⟨_, _, _, _, _, _, _, _, version, _, inputs, outputs, lock, joins, tail⟩ := wire
    have same := (joins.advances Wire.elementMinimum).2.1.trans
      ((u32Bytes lock).trans ((outputs.advances Transparent.Wire.outputWireMinimum).2.1.trans
        ((inputs.advances Transparent.Wire.inputWireMinimum).2.1.trans version.1.1.bytes_eq)))
    have widths := authSizesFromTail tail present
    rw [same] at widths
    exact widths
  | v3 v =>
    change V3.ViewWireSpec v.cursor v v.next at wire
    obtain ⟨_, _, _, _, _, _, _, _, _, _, version, group, _, inputs, outputs, lock, _, expiry, joins, tail⟩ := wire
    have same := (joins.advances Wire.elementMinimum).2.1.trans
      ((u32Bytes expiry).trans ((u32Bytes lock).trans ((outputs.advances Transparent.Wire.outputWireMinimum).2.1.trans
        ((inputs.advances Transparent.Wire.inputWireMinimum).2.1.trans
          ((u32Bytes group).trans version.1.1.bytes_eq)))))
    have widths := authSizesFromTail tail present
    rw [same] at widths
    exact widths
  | v4 v =>
    change V4.ViewWireSpec v.cursor v v.next at wire
    obtain ⟨_, _, _, _, envelope, _, body⟩ := wire
    obtain ⟨_, _, _, _, _, _, _, _, _, inputs, outputs, lock, _, expiry, _, balance, spends, saplingOutputs,
      joins, tail, _⟩ := body
    have same := (joins.advances Groth16Wire.elementMinimum).2.1.trans
      ((saplingOutputs.advances Zcash.Pools.Sapling.WireV4.Output.elementMinimum).2.1.trans
        ((spends.advances Zcash.Pools.Sapling.WireV4.Spend.elementMinimum).2.1.trans
          (balance.1.bytes_eq.trans ((u32Bytes expiry).trans ((u32Bytes lock).trans
            ((outputs.advances Transparent.Wire.outputWireMinimum).2.1.trans
              ((inputs.advances Transparent.Wire.inputWireMinimum).2.1.trans envelope.advances.2.1)))))))
    have widths := authSizesFromTail tail present
    rw [same] at widths
    exact widths

/-- The selected original key, signature and computed digest have exactly the
sizes at the Ed25519 boundary, without assuming that any point decodes. -/
theorem authorization_widths {sourceSha sourceBlake sha blake cursor projection prepared inventory tx}
    (source : MixedBlockProjection.Source sourceSha sourceBlake cursor projection)
    (planned : plan sha blake prepared projection = .ok inventory) (selected : tx ∈ inventory) :
    tx.authorization.input.key.size = 32 ∧ tx.authorization.input.signature.size = 64 ∧
      tx.authorization.input.message.size = 32 := by
  obtain ⟨view, atView, auth, key, signature, signing⟩ := authorization_source source planned selected
  obtain ⟨wire, bytes, _⟩ := (SproutSource.mixed_wire source).transaction_at atView
  have widths := viewAuthWidths wire auth
  rw [TransactionView.bytes, bytes] at widths
  refine ⟨by rw [key]; exact widths.1, by rw [signature]; exact widths.2, ?_⟩
  cases view <;> obtain ⟨d, _, eq⟩ := signing <;> exact eq ▸ d.property

/-- Complete original inputs to hSig, including the 128-byte width
and its separate fixed parameter-block personalization. -/
theorem proof_hSig_original {sourceSha sourceBlake sha blake cursor projection prepared inventory tx row}
    (source : MixedBlockProjection.Source sourceSha sourceBlake cursor projection)
    (planned : plan sha blake prepared projection = .ok inventory) (selected : tx ∈ inventory)
    (rowSelected : row ∈ tx.proofs) :
    let offset := row.site.description.span.start
    row.hSigMessage =
      cursor.bytes.extract (offset + 208) (offset + 240) ++
      cursor.bytes.extract (offset + 48) (offset + 80) ++
      cursor.bytes.extract (offset + 80) (offset + 112) ++
      tx.authorization.authorization.publicKey.extract cursor.bytes ∧
    row.hSigMessage.size = 128 ∧ row.hSig = blake hSigPersonalization row.hSigMessage := by
  obtain ⟨_, _, _, originalKey, _, _⟩ := authorization_source source planned selected
  have width := (authorization_widths source planned selected).1
  obtain ⟨first, last, wire, same, _, _, _, _, message, digest, _, _⟩ :=
    proof_bytes_source source planned selected rowSelected
  have fromBytes := hSigMessage_original wire tx.authorization.input.key
  exact ⟨by simpa only [same, originalKey] using message.trans fromBytes,
    by rw [message]; exact hSigMessage_size _ _ _ _ width, digest⟩

end Zcash.Validation.Historical.JoinSplitPlan
