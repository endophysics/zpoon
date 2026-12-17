module

public import Lean.Elab.Tactic.Omega
public import Zcash.Encoding.Fields.ReconstructionProofs
public import Zcash.Encoding.Words.Proofs
public import Zcash.Pools.Orchard.WireV5.Exec

@[expose] public section

namespace Zcash.Pools.Orchard.WireV5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

private theorem appendLE_prepend (prefixBytes out : ByteArray) (width value : Nat) :
    appendLE (prefixBytes ++ out) width value = prefixBytes ++ appendLE out width value := by
  rw [appendLE_prefix (prefixBytes ++ out), appendLE_prefix out, ByteArray.append_assoc]

private theorem replayHash32 {start cursor next : Cursor} {out : ByteArray} {hash : Hash32}
    (replay : AppendReplay start cursor out) (source : Hash32WireSpec cursor hash next) :
    AppendReplay start next (hash.appendWireBytes out) := by
  have original := Hash32WireSpec.source_extract_eq_appendLE source
  obtain ⟨_, le, _⟩ := source
  exact replay.fixed le.1 (appendLE_prefix out 32 hash.toNat) original

private theorem replayOpaque {start cursor next : Cursor} {out : ByteArray} {span : Span} {width : Nat}
    (replay : AppendReplay start cursor out) (source : BytesSpec width cursor span next) :
    AppendReplay start next (out.fastAppend (span.extract start.bytes)) := by
  apply replay.fixed source.1 (ByteArray.fastAppend_eq ..)
  rw [replay.sameBytes] at ⊢
  exact (replay.sameBytes ▸ bytesSpec_extract source).symm

private theorem replayI64 {start cursor next : Cursor} {out : ByteArray} {value : Int}
    (replay : AppendReplay start cursor out) (source : I64Spec cursor value next) :
    AppendReplay start next (appendI64 out value) := by
  exact replay.fixed source.1 (appendI64_prefix out value) (appendI64_extract_of_spec source)

private theorem replayFlags {start cursor next : Cursor} {out : ByteArray} {flags : UInt8}
    (replay : AppendReplay start cursor out) (source : Tail.FlagsWireSpec cursor flags next) :
    AppendReplay start next (appendLE out 1 flags.toNat) := by
  obtain ⟨raw, field, flagsEq⟩ := source
  subst flags
  have range : raw < 256 ^ 1 := LESpec_value_range field
  have rawEq : (UInt8.ofNat raw).toNat = raw := by
    simp [Nat.mod_eq_of_lt (by simpa using range)]
  rw [rawEq]
  exact replay.fixed field.1 (appendLE_prefix out 1 raw) (appendLE_extract_of_spec field)

namespace Action

/-- Each independently specified V5 action consumes its literal 820-byte width. -/
theorem ViewWireSpec.consumes {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) : cursor.Consumes next wireBytes := by
  rcases source with ⟨_, _, afterCv, afterNullifier, afterRk, afterCmx, afterEphemeral, afterEnc,
    cv, nullifier, rk, cmx, ephemeral, enc, out⟩
  rcases cv with ⟨cvRaw, cvLE, cvEq⟩
  rcases nullifier with ⟨nullifierRaw, nullifierLE, nullifierEq⟩
  rcases rk with ⟨rkRaw, rkLE, rkEq⟩
  rcases cmx with ⟨cmxRaw, cmxLE, cmxEq⟩
  rcases ephemeral with ⟨ephemeralRaw, ephemeralLE, ephemeralEq⟩
  have scalars := Cursor.Consumes.trans (Cursor.Consumes.trans
    (Cursor.Consumes.trans (Cursor.Consumes.trans cvLE.1 nullifierLE.1) rkLE.1) cmxLE.1) ephemeralLE.1
  have combined := Cursor.Consumes.trans (Cursor.Consumes.trans scalars enc.1) out.1
  simpa [wireBytes, encCiphertextBytes, outCiphertextBytes] using combined

/-- The action grammar supplies the positive feasibility minimum for counted parsing. -/
theorem elementMinimum : ElementMinimum wireBytes ViewWireSpec := by
  intro cursor view next source
  have consumed := source.consumes
  refine ⟨consumed.1, consumed.bytes_eq, consumed.limit_eq, ?_, consumed.2.2⟩
  rw [consumed.position_eq]
  exact Nat.le_refl _

/-- Action ciphertext spans are physical fixed-width regions of the action. -/
theorem ViewWireSpec.ciphertext_extents {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) :
    view.encCiphertext.start = cursor.position + 160 ∧
      view.encCiphertext.stop = cursor.position + 740 ∧
        view.outCiphertext.start = cursor.position + 740 ∧
          view.outCiphertext.stop = next.position := by
  rcases source with ⟨_, _, afterCv, afterNullifier, afterRk, afterCmx, afterEphemeral, afterEnc,
    cv, nullifier, rk, cmx, ephemeral, enc, out⟩
  rcases cv with ⟨cvRaw, cvLE, cvEq⟩
  rcases nullifier with ⟨nullifierRaw, nullifierLE, nullifierEq⟩
  rcases rk with ⟨rkRaw, rkLE, rkEq⟩
  rcases cmx with ⟨cmxRaw, cmxLE, cmxEq⟩
  rcases ephemeral with ⟨ephemeralRaw, ephemeralLE, ephemeralEq⟩
  have cvPosition := cvLE.1.position_eq
  have nullifierPosition := nullifierLE.1.position_eq
  have rkPosition := rkLE.1.position_eq
  have cmxPosition := cmxLE.1.position_eq
  have ephemeralPosition := ephemeralLE.1.position_eq
  have encPosition := enc.1.position_eq
  have outPosition := out.1.position_eq
  have encStart := enc.2.1
  have encStop := enc.2.2
  have outStart := out.2.1
  have outStop := out.2.2
  simp [encCiphertextBytes, outCiphertextBytes] at encPosition outPosition
  omega

/-- The executable action reader is equivalent to the independently ordered source grammar. -/
theorem read_iff (cursor : Cursor) (view : View) (next : Cursor) :
    read cursor = .ok (view, next) ↔ ViewWireSpec cursor view next := by
  constructor
  · intro decoded
    by_cases available : wireBytes ≤ cursor.remaining
    · cases cvDecoded : readHash32 cursor with
      | error error => simp [read, available, cvDecoded] at decoded
      | ok cvResult =>
        rcases cvResult with ⟨cv, afterCv⟩
        cases nullifierDecoded : readHash32 afterCv with
        | error error => simp [read, available, cvDecoded, nullifierDecoded] at decoded
        | ok nullifierResult =>
          rcases nullifierResult with ⟨nullifier, afterNullifier⟩
          cases rkDecoded : readHash32 afterNullifier with
          | error error => simp [read, available, cvDecoded, nullifierDecoded, rkDecoded] at decoded
          | ok rkResult =>
            rcases rkResult with ⟨rk, afterRk⟩
            cases cmxDecoded : readHash32 afterRk with
            | error error => simp [read, available, cvDecoded, nullifierDecoded, rkDecoded, cmxDecoded] at decoded
            | ok cmxResult =>
              rcases cmxResult with ⟨cmx, afterCmx⟩
              cases ephemeralDecoded : readHash32 afterCmx with
              | error error => simp [read, available, cvDecoded, nullifierDecoded, rkDecoded, cmxDecoded,
                ephemeralDecoded] at decoded
              | ok ephemeralResult =>
                rcases ephemeralResult with ⟨ephemeralKey, afterEphemeral⟩
                cases encDecoded : readBytes encCiphertextBytes afterEphemeral with
                | error error => simp [read, available, cvDecoded, nullifierDecoded, rkDecoded, cmxDecoded,
                  ephemeralDecoded, encDecoded] at decoded
                | ok encResult =>
                  rcases encResult with ⟨encCiphertext, afterEnc⟩
                  cases outDecoded : readBytes outCiphertextBytes afterEnc with
                  | error error => simp [read, available, cvDecoded, nullifierDecoded, rkDecoded, cmxDecoded,
                    ephemeralDecoded, encDecoded, outDecoded] at decoded
                  | ok outResult =>
                    rcases outResult with ⟨outCiphertext, afterOut⟩
                    let parsed : View :=
                      { span := { start := cursor.position, stop := afterOut.position }
                        cv := cv, nullifier := nullifier, rk := rk, cmx := cmx,
                        ephemeralKey := ephemeralKey, encCiphertext := encCiphertext,
                        outCiphertext := outCiphertext }
                    have same : (parsed, afterOut) = (view, next) := by
                      simpa [parsed, read, available, cvDecoded, nullifierDecoded, rkDecoded,
                        cmxDecoded, ephemeralDecoded, encDecoded, outDecoded] using decoded
                    obtain ⟨viewEq, nextEq⟩ := Prod.mk.inj same
                    subst view
                    subst next
                    dsimp [parsed]
                    refine ⟨rfl, rfl, afterCv, afterNullifier, afterRk, afterCmx, afterEphemeral,
                      afterEnc, (readHash32_iff cursor cv afterCv).mp cvDecoded,
                      (readHash32_iff afterCv nullifier afterNullifier).mp nullifierDecoded,
                      (readHash32_iff afterNullifier rk afterRk).mp rkDecoded,
                      (readHash32_iff afterRk cmx afterCmx).mp cmxDecoded,
                      (readHash32_iff afterCmx ephemeralKey afterEphemeral).mp ephemeralDecoded,
                      (readBytes_iff encCiphertextBytes afterEphemeral encCiphertext afterEnc).mp encDecoded,
                      (readBytes_iff outCiphertextBytes afterEnc outCiphertext afterOut).mp outDecoded⟩
    · simp [read, available] at decoded
  · intro source
    have consumed := source.consumes
    have available : wireBytes ≤ cursor.remaining := by
      have fits := consumed.fits
      change 820 ≤ cursor.remaining
      unfold Cursor.remaining
      change cursor.position + 820 ≤ cursor.limit at fits
      omega
    rcases source with ⟨spanStart, spanStop, afterCv, afterNullifier, afterRk, afterCmx,
      afterEphemeral, afterEnc, cv, nullifier, rk, cmx, ephemeral, enc, out⟩
    rcases view with ⟨span, viewCv, viewNullifier, viewRk, viewCmx, viewEphemeral, viewEnc, viewOut⟩
    rcases span with ⟨spanStart', spanStop'⟩
    change spanStart' = cursor.position at spanStart
    change spanStop' = next.position at spanStop
    subst spanStart'
    subst spanStop'
    have cvDecoded := (readHash32_iff cursor viewCv afterCv).mpr cv
    have nullifierDecoded := (readHash32_iff afterCv viewNullifier afterNullifier).mpr nullifier
    have rkDecoded := (readHash32_iff afterNullifier viewRk afterRk).mpr rk
    have cmxDecoded := (readHash32_iff afterRk viewCmx afterCmx).mpr cmx
    have ephemeralDecoded := (readHash32_iff afterCmx viewEphemeral afterEphemeral).mpr ephemeral
    have encDecoded := (readBytes_iff encCiphertextBytes afterEphemeral viewEnc afterEnc).mpr enc
    have outDecoded := (readBytes_iff outCiphertextBytes afterEnc viewOut next).mpr out
    simp [read, available, cvDecoded, nullifierDecoded, rkDecoded, cmxDecoded, ephemeralDecoded,
      encDecoded, outDecoded]

/-- All action opaque spans lie in the original source interval. -/
theorem ViewWireSpec.ciphertext_spans_valid {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) :
    view.encCiphertext.ValidFor cursor.bytes ∧ view.outCiphertext.ValidFor cursor.bytes := by
  have extents := source.ciphertext_extents
  have consumed := source.consumes
  have endpoint := consumed.position_eq
  have fits := consumed.fits
  change next.position = cursor.position + 820 at endpoint
  change cursor.position + 820 ≤ cursor.limit at fits
  constructor
  · constructor
    · rw [extents.1, extents.2.1]
      omega
    · rw [extents.2.1]
      exact Nat.le_trans (by omega) consumed.1.2
  · constructor
    · rw [extents.2.2.1, extents.2.2.2]
      omega
    · rw [extents.2.2.2]
      exact Nat.le_trans consumed.2.2 consumed.1.2

/-- Materializing a specified action produces writer-shaped ciphertexts. -/
theorem ViewWireSpec.materialize_wellFormed {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) :
    (View.materialize cursor.bytes view).WellFormed := by
  have valid := source.ciphertext_spans_valid
  have extents := source.ciphertext_extents
  have endpoint := source.consumes.position_eq
  unfold Value.WellFormed View.materialize
  constructor
  · rw [Span.extract_size valid.1]
    unfold Span.length
    rw [extents.1, extents.2.1]
    simp [encCiphertextBytes]
  · rw [Span.extract_size valid.2]
    unfold Span.length
    rw [extents.2.2.1, extents.2.2.2, endpoint]
    simp [wireBytes, outCiphertextBytes]

/-- Action append preserves its supplied accumulator prefix. -/
theorem append_prefix (out : ByteArray) (value : Value) :
    append out value = out ++ append ByteArray.empty value := by
  calc
    append out value = append (out ++ ByteArray.empty) value := by simp
    _ = out ++ append ByteArray.empty value := by
      simp only [append, Hash32.appendWireBytes, appendLE_prepend, ByteArray.fastAppend_eq,
        ByteArray.append_assoc]

/-- Re-encoding a zero-copy action recovers its exact source interval. -/
theorem ViewWireSpec.append_reconstruct {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) :
    append ByteArray.empty (View.materialize cursor.bytes view) =
      cursor.bytes.extract cursor.position next.position := by
  obtain ⟨_, _, _, _, _, _, _, _, cv, nullifier, rk, cmx, ephemeral, enc, out⟩ := source
  have scalars := replayHash32 (replayHash32 (replayHash32 (replayHash32
    (replayHash32 (AppendReplay.initial cursor) cv) nullifier) rk) cmx) ephemeral
  have allBytes := replayOpaque (replayOpaque scalars enc) out
  exact allBytes.original

/-- The action relation is invariant under replacement outside its consumed coordinates. -/
theorem ViewWireSpec.replace_source {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement view { replacement with position := next.position } := by
  rcases source with ⟨spanStart, spanStop, afterCv, afterNullifier, afterRk, afterCmx,
    afterEphemeral, afterEnc, cv, nullifier, rk, cmx, ephemeral, enc, out⟩
  rcases cv with ⟨cvRaw, cvLE, cvEq⟩
  rcases nullifier with ⟨nullifierRaw, nullifierLE, nullifierEq⟩
  rcases rk with ⟨rkRaw, rkLE, rkEq⟩
  rcases cmx with ⟨cmxRaw, cmxLE, cmxEq⟩
  rcases ephemeral with ⟨ephemeralRaw, ephemeralLE, ephemeralEq⟩
  have cvPosition := cvLE.1.position_eq
  have nullifierPosition := nullifierLE.1.position_eq
  have rkPosition := rkLE.1.position_eq
  have cmxPosition := cmxLE.1.position_eq
  have ephemeralPosition := ephemeralLE.1.position_eq
  have encPosition := enc.1.position_eq
  have outPosition := out.1.position_eq
  simp [encCiphertextBytes, outCiphertextBytes] at encPosition outPosition
  have cvAdvance := cvLE.1.advances
  have nullifierAdvance := nullifierLE.1.advances
  have rkAdvance := rkLE.1.advances
  have cmxAdvance := cmxLE.1.advances
  have ephemeralAdvance := ephemeralLE.1.advances
  have encAdvance := enc.1.advances
  obtain ⟨cvFrame, tail⟩ := frame.split cvAdvance (by omega)
  obtain ⟨nullifierFrame, tail⟩ := tail.split nullifierAdvance (by omega)
  obtain ⟨rkFrame, tail⟩ := tail.split rkAdvance (by omega)
  obtain ⟨cmxFrame, tail⟩ := tail.split cmxAdvance (by omega)
  obtain ⟨ephemeralFrame, tail⟩ := tail.split ephemeralAdvance (by omega)
  obtain ⟨encFrame, outFrame⟩ := tail.split encAdvance (by omega)
  exact ⟨spanStart.trans frame.start_eq.symm, spanStop, _, _, _, _, _, _,
    ⟨cvRaw, cvLE.replace_source cvFrame, cvEq⟩,
    ⟨nullifierRaw, nullifierLE.replace_source nullifierFrame, nullifierEq⟩,
    ⟨rkRaw, rkLE.replace_source rkFrame, rkEq⟩,
    ⟨cmxRaw, cmxLE.replace_source cmxFrame, cmxEq⟩,
    ⟨ephemeralRaw, ephemeralLE.replace_source ephemeralFrame, ephemeralEq⟩,
    enc.replace_source encFrame, out.replace_source outFrame⟩

end Action


namespace Tail

/-- Each externally counted authorization signature has its fixed physical width. -/
theorem actionSigMinimum :
    ElementMinimum actionSigBytes (fun cursor signature next =>
      BytesSpec actionSigBytes cursor signature next) := by
  intro cursor signature next source
  exact source.1.advances

/-- A specified present tail preserves its bounded source view and never moves backwards. -/
theorem ViewWireSpec.advances {actionCount : Nat} {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec actionCount cursor view next) : cursor.AdvancesAtLeast next 0 := by
  rcases source with ⟨_, _, afterFlags, afterBalance, afterAnchor, afterProofLength, afterProof,
    afterActionSigs, flags, _, _, balance, _, _, anchor, _, _, proofLength, _, _, proof, sigs, binding⟩
  rcases flags with ⟨rawFlags, flagsLE, flagsEq⟩
  rcases anchor with ⟨rawAnchor, anchorLE, anchorEq⟩
  have beforeSigs := Cursor.Consumes.trans
    (Cursor.Consumes.trans
      (Cursor.Consumes.trans
        (Cursor.Consumes.trans flagsLE.1 balance.1) anchorLE.1) proofLength.consumes)
      proof.1
  have signatures := steps_preserve_view actionSigMinimum sigs
  have bindingAdvance := binding.1.advances
  have finalBound := binding.1.2.2
  rw [signatures.2.1, beforeSigs.limit_eq] at finalBound
  refine ⟨beforeSigs.1, ?_, ?_, ?_, finalBound⟩
  · exact binding.1.bytes_eq.trans (signatures.1.trans beforeSigs.bytes_eq)
  · exact binding.1.limit_eq.trans (signatures.2.1.trans beforeSigs.limit_eq)
  · exact Nat.le_trans (Nat.le_trans beforeSigs.advances.position_le signatures.2.2)
      bindingAdvance.position_le

/-- The aggregate proof is one bundle-level physical region inside its tail. -/
theorem ViewWireSpec.proof_extent {actionCount : Nat} {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec actionCount cursor view next) :
    cursor.position ≤ view.proof.start ∧ view.proof.stop ≤ next.position := by
  rcases source with ⟨_, _, afterFlags, afterBalance, afterAnchor, afterProofLength, afterProof,
    afterActionSigs, flags, _, _, balance, _, _, anchor, _, _, proofLength, _, _, proof, sigs, binding⟩
  rcases flags with ⟨rawFlags, flagsLE, flagsEq⟩
  rcases anchor with ⟨rawAnchor, anchorLE, anchorEq⟩
  have beforeProof := Cursor.Consumes.trans
    (Cursor.Consumes.trans
      (Cursor.Consumes.trans flagsLE.1 balance.1) anchorLE.1) proofLength.consumes
  have signatures := steps_preserve_view actionSigMinimum sigs
  have proofStart := proof.2.1
  have proofStop := proof.2.2
  have proofEnd := proof.1.position_eq
  constructor
  · rw [proofStart]
    exact beforeProof.advances.position_le
  · rw [proofStop]
    exact Nat.le_trans signatures.2.2 binding.1.advances.position_le

/-- The aggregate proof's exposed length is exactly the canonical CompactSize payload count. -/
theorem ViewWireSpec.proof_length_source {actionCount : Nat} {cursor : Cursor} {view : View}
    {next : Cursor} (source : ViewWireSpec actionCount cursor view next) :
    ∃ afterAnchor afterProofLength,
      CompactSize64Spec afterAnchor view.proof.length afterProofLength ∧
        view.proofLengthSpan.start = afterAnchor.position ∧
          view.proofLengthSpan.stop = afterProofLength.position := by
  rcases source with ⟨_, _, afterFlags, afterBalance, afterAnchor, afterProofLength, afterProof,
    afterActionSigs, flags, flagsStart, flagsStop, balance, balanceStart, balanceStop, anchor,
    anchorStart, anchorStop, proofLength, lengthStart, lengthStop, proof, sigs, binding⟩
  exact ⟨afterAnchor, afterProofLength, proofLength, lengthStart, lengthStop⟩

/-- An action-signature source witness is selected by its actual list index. -/
theorem ViewWireSpec.actionSig_at_index {actionCount index : Nat} {cursor : Cursor} {view : View}
    {next : Cursor} {signature : Span} (source : ViewWireSpec actionCount cursor view next)
    (indexed : view.actionSigs[index]? = some signature) :
    ∃ first last, BytesSpec actionSigBytes first signature last ∧
      first.bytes = cursor.bytes ∧ first.limit = cursor.limit ∧
        cursor.position ≤ first.position ∧ last.position ≤ next.position := by
  rcases source with ⟨_, _, afterFlags, afterBalance, afterAnchor, afterProofLength, afterProof,
    afterActionSigs, flags, flagsStart, flagsStop, balance, balanceStart, balanceStop, anchor,
    anchorStart, anchorStop, proofLength, lengthStart, lengthStop, proof, sigs, binding⟩
  obtain ⟨first, last, signatureSource, bytes, limit, lower, upper⟩ :=
    sigs.at_index actionSigMinimum indexed
  rcases flags with ⟨rawFlags, flagsLE, flagsEq⟩
  rcases anchor with ⟨rawAnchor, anchorLE, anchorEq⟩
  have beforeSigs := Cursor.Consumes.trans
    (Cursor.Consumes.trans
      (Cursor.Consumes.trans
        (Cursor.Consumes.trans flagsLE.1 balance.1) anchorLE.1) proofLength.consumes) proof.1
  exact ⟨first, last, signatureSource, bytes.trans beforeSigs.bytes_eq, limit.trans beforeSigs.limit_eq,
    Nat.le_trans beforeSigs.advances.position_le lower,
    Nat.le_trans upper binding.1.advances.position_le⟩

end Tail
/-- The full V5 Orchard region advances at least over its physical count byte. -/
theorem ViewWireSpec.advances {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) : cursor.AdvancesAtLeast next 1 := by
  rcases view with ⟨viewSpan, actionsList, tailOption⟩
  rcases source with ⟨spanStart, spanStop, afterActions, actions, tail⟩
  have actionAdvance := actions.advances Action.elementMinimum
  have countAdvance := actions.count_advances Action.elementMinimum
  cases actionsList with
  | nil =>
    cases tailOption with
    | none =>
      change afterActions = next at tail
      subst next
      exact ⟨actionAdvance.1, actionAdvance.2.1, actionAdvance.2.2.1, countAdvance,
        actionAdvance.2.2.2.2⟩
    | some present => simp at tail
  | cons action rest =>
    cases tailOption with
    | none => simp at tail
    | some present =>
      have tailAdvance := Tail.ViewWireSpec.advances tail
      have finalBound := tailAdvance.2.2.2.2
      rw [actionAdvance.2.2.1] at finalBound
      exact ⟨actionAdvance.1, tailAdvance.2.1.trans actionAdvance.2.1,
        tailAdvance.2.2.1.trans actionAdvance.2.2.1,
        Nat.le_trans countAdvance tailAdvance.position_le, finalBound⟩

/-- The aggregate proof length is absent exactly for an empty Orchard bundle. -/
theorem View.proofLength_eq_zero_of_tail_none (view : View) (absent : view.tail = none) :
    view.proofLength = 0 := by
  simp [View.proofLength, absent]

/-- Source action count and aggregate-proof bytes fit in the original bounded interval. -/
theorem ViewWireSpec.counts_fit {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) :
    view.actions.length ≤ cursor.remaining / Action.wireBytes ∧
      view.proofLength ≤ cursor.remaining := by
  rcases view with ⟨viewSpan, actionsList, tailOption⟩
  rcases source with ⟨spanStart, spanStop, afterActions, actions, tail⟩
  have actionFit := countedSpec_le_remaining_div (by decide) Action.elementMinimum actions
  constructor
  · exact actionFit
  cases actionsList with
  | nil =>
    cases tailOption with
    | none => simp [View.proofLength]
    | some present => simp at tail
  | cons action rest =>
    cases tailOption with
    | none => simp at tail
    | some present =>
      have actionAdvance := actions.advances Action.elementMinimum
      have actionOrder := actionAdvance.position_le
      have tailAdvance := Tail.ViewWireSpec.advances tail
      have proofExtent := Tail.ViewWireSpec.proof_extent tail
      have finalBound := tailAdvance.2.2.2.2
      rw [actionAdvance.2.2.1] at finalBound
      unfold View.proofLength
      simp only [Option.map_some, Option.getD_some]
      unfold Span.length
      unfold Cursor.remaining
      omega

/-- A specified tail has exactly the externally counted number of action signatures. -/
theorem Tail.ViewWireSpec.actionSigs_length {actionCount : Nat} {cursor : Cursor}
    {view : Tail.View} {next : Cursor} (source : Tail.ViewWireSpec actionCount cursor view next) :
    view.actionSigs.length = actionCount := by
  rcases source with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sigs, _⟩
  exact sigs.length_eq

private theorem index_lt_length {α : Type} {values : List α} {index : Nat} {value : α}
    (indexed : values[index]? = some value) : index < values.length := by
  induction values generalizing index with
  | nil => simp at indexed
  | cons head tail ih =>
      cases index with
      | zero => simp
      | succ index => simpa using ih (by simpa using indexed)

private theorem exists_indexed {α : Type} (values : List α) (index : Nat)
    (bound : index < values.length) : ∃ value, values[index]? = some value := by
  induction values generalizing index with
  | nil => simp at bound
  | cons head tail ih =>
      cases index with
      | zero => exact ⟨head, rfl⟩
      | succ index => exact ih index (by simpa using bound)

/-- A source-valid action lookup constructively discovers the present tail and
its same-index authorization signature in the original bounded source view. -/
theorem ViewWireSpec.action_signature_association {cursor : Cursor} {view : View} {next : Cursor}
    {index : Nat} {action : Action.View} (source : ViewWireSpec cursor view next)
    (actionIndexed : view.actions[index]? = some action) :
    ∃ tail signature actionStart actionNext afterActions signatureStart signatureNext,
      view.tail = some tail ∧
        tail.actionSigs[index]? = some signature ∧
          Action.ViewWireSpec actionStart action actionNext ∧
            Tail.ViewWireSpec view.actions.length afterActions tail next ∧
              BytesSpec Tail.actionSigBytes signatureStart signature signatureNext ∧
                actionStart.bytes = cursor.bytes ∧ signatureStart.bytes = cursor.bytes ∧
                  actionStart.limit = cursor.limit ∧ signatureStart.limit = cursor.limit ∧
                    cursor.position ≤ actionStart.position ∧
                      actionNext.position ≤ signatureStart.position ∧
                        signatureNext.position ≤ next.position := by
  rcases view with ⟨viewSpan, actionsList, tailOption⟩
  rcases source with ⟨spanStart, spanStop, afterActions, actions, body⟩
  cases actionsList with
  | nil => simp at actionIndexed
  | cons first rest =>
      cases tailOption with
      | none => simp at body
      | some tail =>
          have tailSource : Tail.ViewWireSpec (first :: rest).length afterActions tail next := by
            simpa using body
          have actionBound : index < (first :: rest).length := index_lt_length actionIndexed
          have signatureBound : index < tail.actionSigs.length := by
            rw [tailSource.actionSigs_length]
            exact actionBound
          obtain ⟨signature, signatureIndexed⟩ :=
            exists_indexed tail.actionSigs index signatureBound
          obtain ⟨actionStart, actionNext, actionSource, actionBytes, actionLimit, actionLower,
            actionUpper⟩ := actions.at_index Action.elementMinimum actionIndexed
          obtain ⟨signatureStart, signatureNext, signatureSource, signatureBytes, signatureLimit,
            signatureLower, signatureUpper⟩ :=
            Tail.ViewWireSpec.actionSig_at_index tailSource signatureIndexed
          have actionsAdvance := actions.advances Action.elementMinimum
          exact ⟨tail, signature, actionStart, actionNext, afterActions, signatureStart,
            signatureNext, rfl, signatureIndexed, actionSource, tailSource, signatureSource,
            actionBytes, signatureBytes.trans actionsAdvance.2.1, actionLimit,
            signatureLimit.trans actionsAdvance.2.2.1, actionLower,
            Nat.le_trans actionUpper signatureLower, signatureUpper⟩


/-- A valid action index and signature index are witnessed at their actual same
source index; the aggregate proof remains outside this per-action relation. -/
theorem ViewWireSpec.indexed_action_signature {cursor : Cursor} {view : View} {next : Cursor}
    {index : Nat} {action : Action.View} {tail : Tail.View} {signature : Span}
    (source : ViewWireSpec cursor view next)
    (actionIndexed : view.actions[index]? = some action)
    (tailEq : view.tail = some tail)
    (signatureIndexed : tail.actionSigs[index]? = some signature) :
    ∃ actionStart actionNext signatureStart signatureNext,
      Action.ViewWireSpec actionStart action actionNext ∧
        BytesSpec Tail.actionSigBytes signatureStart signature signatureNext ∧
          actionStart.bytes = cursor.bytes ∧ signatureStart.bytes = cursor.bytes ∧
            actionStart.limit = cursor.limit ∧ signatureStart.limit = cursor.limit := by
  rcases view with ⟨viewSpan, actionsList, tailOption⟩
  rcases source with ⟨spanStart, spanStop, afterActions, actions, body⟩
  cases actionsList with
  | nil => simp at actionIndexed
  | cons first rest =>
    cases tailOption with
    | none => simp at tailEq
    | some actual =>
      have tailValueEq : actual = tail := Option.some.inj tailEq
      subst actual
      have tailSource : Tail.ViewWireSpec (first :: rest).length afterActions tail next := by
        simpa using body
      have actionAdvance := actions.advances Action.elementMinimum
      obtain ⟨actionStart, actionNext, actionSource, actionBytes, actionLimit, actionLower, actionUpper⟩ :=
        actions.at_index Action.elementMinimum actionIndexed
      obtain ⟨signatureStart, signatureNext, signatureSource, signatureBytes, signatureLimit,
        signatureLower, signatureUpper⟩ :=
        Tail.ViewWireSpec.actionSig_at_index tailSource signatureIndexed
      exact ⟨actionStart, actionNext, signatureStart, signatureNext, actionSource, signatureSource,
        actionBytes, signatureBytes.trans actionAdvance.2.1, actionLimit,
        signatureLimit.trans actionAdvance.2.2.1⟩


end Zcash.Pools.Orchard.WireV5
