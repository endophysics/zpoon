module
import all Zcash.Pools.Sapling.WireV5.Exec

public import Lean.Elab.Tactic.Omega
public import Zcash.Encoding.Fields.ReconstructionProofs
public import Zcash.Encoding.Words.Proofs
public import Zcash.Pools.Sapling.WireV5.Exec

@[expose] public section

namespace Zcash.Pools.Sapling.WireV5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

private theorem appendLE_prepend (prefixBytes out : ByteArray) (width value : Nat) :
    appendLE (prefixBytes ++ out) width value = prefixBytes ++ appendLE out width value := by
  rw [appendLE_prefix (prefixBytes ++ out), appendLE_prefix out, ByteArray.append_assoc]

namespace Spend

/-- The independent V5 spend grammar consumes exactly its 96-byte effect. -/
theorem ViewWireSpec.consumes {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) : cursor.Consumes next wireBytes := by
  rcases source with ⟨_, _, afterCv, afterNullifier, cv, nullifier, rk⟩
  rcases cv with ⟨_, cv, _⟩
  rcases nullifier with ⟨_, nullifier, _⟩
  rcases rk with ⟨_, rk, _⟩
  simpa [wireBytes] using Cursor.Consumes.trans (Cursor.Consumes.trans cv.1 nullifier.1) rk.1

/-- The spend effect supplies the positive lower bound for counted decoding. -/
theorem elementMinimum : ElementMinimum wireBytes ViewWireSpec := by
  intro cursor view next source
  have consumed := source.consumes
  refine ⟨consumed.1, consumed.bytes_eq, consumed.limit_eq, ?_, consumed.2.2⟩
  rw [consumed.position_eq]
  simp [wireBytes]

/-- The executable V5 spend-effect reader is equivalent to the independently
ordered source grammar. -/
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
            let parsed : View :=
              { span := { start := cursor.position, stop := afterRk.position }, cv, nullifier, rk }
            have same : (parsed, afterRk) = (view, next) := by
              simpa [parsed, read, available, cvDecoded, nullifierDecoded, rkDecoded] using decoded
            obtain ⟨viewEq, nextEq⟩ := Prod.mk.inj same
            subst view
            subst next
            obtain ⟨cvRaw, cvSpec, cvEq⟩ :=
              (Zcash.Encoding.Words.readHash32_iff cursor cv afterCv).mp cvDecoded
            obtain ⟨nullifierRaw, nullifierSpec, nullifierEq⟩ :=
              (Zcash.Encoding.Words.readHash32_iff afterCv nullifier afterNullifier).mp nullifierDecoded
            obtain ⟨rkRaw, rkSpec, rkEq⟩ :=
              (Zcash.Encoding.Words.readHash32_iff afterNullifier rk afterRk).mp rkDecoded
            exact ⟨rfl, rfl, afterCv, afterNullifier,
              ⟨cvRaw, cvSpec, cvEq⟩, ⟨nullifierRaw, nullifierSpec, nullifierEq⟩,
              ⟨rkRaw, rkSpec, rkEq⟩⟩
    · simp [read, available] at decoded
  · intro source
    have consumed := source.consumes
    have available : wireBytes ≤ cursor.remaining := by
      have fits := consumed.fits
      unfold Cursor.remaining
      simp [wireBytes] at fits ⊢
      omega
    rcases source with ⟨spanStart, spanStop, afterCv, afterNullifier, cv, nullifier, rk⟩
    rcases view with ⟨span, viewCv, viewNullifier, viewRk⟩
    rcases span with ⟨spanStart', spanStop'⟩
    change spanStart' = cursor.position at spanStart
    change spanStop' = next.position at spanStop
    subst spanStart'
    subst spanStop'
    have cvDecoded := (Zcash.Encoding.Words.readHash32_iff cursor viewCv afterCv).mpr cv
    have nullifierDecoded :=
      (Zcash.Encoding.Words.readHash32_iff afterCv viewNullifier afterNullifier).mpr nullifier
    have rkDecoded := (Zcash.Encoding.Words.readHash32_iff afterNullifier viewRk next).mpr rk
    simp [read, available, cvDecoded, nullifierDecoded, rkDecoded]

/-- Appending a V5 spend effect preserves the supplied output prefix. -/
theorem append_prefix (out : ByteArray) (value : Value) :
    append out value = out ++ append ByteArray.empty value := by
  calc
    append out value = append (out ++ ByteArray.empty) value := by simp
    _ = out ++ append ByteArray.empty value := by
      simp only [append, Hash32.appendWireBytes, appendLE_prepend]

end Spend

namespace Output

/-- The independent V5 output grammar consumes exactly its 756-byte effect. -/
theorem ViewWireSpec.consumes {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) : cursor.Consumes next wireBytes := by
  rcases source with ⟨_, _, afterCv, afterCmu, afterEphemeral, afterEnc,
    cv, cmu, ephemeral, encCiphertext, outCiphertext⟩
  rcases cv with ⟨_, cv, _⟩
  rcases cmu with ⟨_, cmu, _⟩
  rcases ephemeral with ⟨_, ephemeral, _⟩
  have fields := Cursor.Consumes.trans (Cursor.Consumes.trans cv.1 cmu.1) ephemeral.1
  simpa [wireBytes, encCiphertextBytes, outCiphertextBytes] using
    Cursor.Consumes.trans (Cursor.Consumes.trans fields encCiphertext.1) outCiphertext.1

/-- The output effect supplies the positive lower bound for counted decoding. -/
theorem elementMinimum : ElementMinimum wireBytes ViewWireSpec := by
  intro cursor view next source
  have consumed := source.consumes
  refine ⟨consumed.1, consumed.bytes_eq, consumed.limit_eq, ?_, consumed.2.2⟩
  rw [consumed.position_eq]
  simp [wireBytes]

/-- The executable V5 output-effect reader is equivalent to the independently
ordered source grammar. -/
theorem read_iff (cursor : Cursor) (view : View) (next : Cursor) :
    read cursor = .ok (view, next) ↔ ViewWireSpec cursor view next := by
  constructor
  · intro decoded
    by_cases available : wireBytes ≤ cursor.remaining
    · cases cvDecoded : readHash32 cursor with
      | error error => simp [read, available, cvDecoded] at decoded
      | ok cvResult =>
        rcases cvResult with ⟨cv, afterCv⟩
        cases cmuDecoded : readHash32 afterCv with
        | error error => simp [read, available, cvDecoded, cmuDecoded] at decoded
        | ok cmuResult =>
          rcases cmuResult with ⟨cmu, afterCmu⟩
          cases ephemeralDecoded : readHash32 afterCmu with
          | error error => simp [read, available, cvDecoded, cmuDecoded, ephemeralDecoded] at decoded
          | ok ephemeralResult =>
            rcases ephemeralResult with ⟨ephemeralKey, afterEphemeral⟩
            cases encDecoded : consume encCiphertextBytes afterEphemeral with
            | error error => simp [read, available, cvDecoded, cmuDecoded, ephemeralDecoded, encDecoded] at decoded
            | ok afterEnc =>
              cases outDecoded : consume outCiphertextBytes afterEnc with
              | error error => simp [read, available, cvDecoded, cmuDecoded, ephemeralDecoded, encDecoded, outDecoded] at decoded
              | ok afterOut =>
                let parsed : View :=
                  { span := { start := cursor.position, stop := afterOut.position }, cv, cmu, ephemeralKey }
                have same : (parsed, afterOut) = (view, next) := by
                  simpa [parsed, read, available, cvDecoded, cmuDecoded, ephemeralDecoded,
                    encDecoded, outDecoded] using decoded
                obtain ⟨viewEq, nextEq⟩ := Prod.mk.inj same
                subst view
                subst next
                obtain ⟨cvRaw, cvSpec, cvEq⟩ :=
                  (Zcash.Encoding.Words.readHash32_iff cursor cv afterCv).mp cvDecoded
                obtain ⟨cmuRaw, cmuSpec, cmuEq⟩ :=
                  (Zcash.Encoding.Words.readHash32_iff afterCv cmu afterCmu).mp cmuDecoded
                obtain ⟨ephemeralRaw, ephemeralSpec, ephemeralEq⟩ :=
                  (Zcash.Encoding.Words.readHash32_iff afterCmu ephemeralKey afterEphemeral).mp ephemeralDecoded
                have encSpec := (consume_iff encCiphertextBytes afterEphemeral afterEnc).mp encDecoded
                have outSpec := (consume_iff outCiphertextBytes afterEnc afterOut).mp outDecoded
                have cvPosition := cvSpec.1.position_eq
                have cmuPosition := cmuSpec.1.position_eq
                have ephemeralPosition := ephemeralSpec.1.position_eq
                have encPosition := encSpec.position_eq
                have outPosition := outSpec.position_eq
                simp [encCiphertextBytes, outCiphertextBytes] at encPosition outPosition
                refine ⟨rfl, rfl, afterCv, afterCmu, afterEphemeral, afterEnc,
                  ⟨cvRaw, cvSpec, cvEq⟩, ⟨cmuRaw, cmuSpec, cmuEq⟩,
                  ⟨ephemeralRaw, ephemeralSpec, ephemeralEq⟩, ?_, ?_⟩
                · exact ⟨encSpec, by
                    change cursor.position + 96 = afterEphemeral.position
                    omega, by
                    change cursor.position + 676 = afterEnc.position
                    omega⟩
                · exact ⟨outSpec, by
                    change cursor.position + 676 = afterEnc.position
                    omega, by
                    change cursor.position + 756 = afterOut.position
                    omega⟩
    · simp [read, available] at decoded
  · intro source
    have consumed := source.consumes
    have available : wireBytes ≤ cursor.remaining := by
      have fits := consumed.fits
      unfold Cursor.remaining
      simp [wireBytes] at fits ⊢
      omega
    rcases source with ⟨spanStart, spanStop, afterCv, afterCmu, afterEphemeral, afterEnc,
      cv, cmu, ephemeral, encCiphertext, outCiphertext⟩
    rcases view with ⟨span, viewCv, viewCmu, viewEphemeral⟩
    rcases span with ⟨spanStart', spanStop'⟩
    change spanStart' = cursor.position at spanStart
    change spanStop' = next.position at spanStop
    subst spanStart'
    subst spanStop'
    have cvDecoded := (Zcash.Encoding.Words.readHash32_iff cursor viewCv afterCv).mpr cv
    have cmuDecoded := (Zcash.Encoding.Words.readHash32_iff afterCv viewCmu afterCmu).mpr cmu
    have ephemeralDecoded :=
      (Zcash.Encoding.Words.readHash32_iff afterCmu viewEphemeral afterEphemeral).mpr ephemeral
    have encDecoded := (consume_iff encCiphertextBytes afterEphemeral afterEnc).mpr encCiphertext.1
    have outDecoded := (consume_iff outCiphertextBytes afterEnc next).mpr outCiphertext.1
    simp [read, available, cvDecoded, cmuDecoded, ephemeralDecoded, encDecoded, outDecoded]

/-- Fixed ciphertext offsets exposed by a specified V5 output effect. -/
theorem ViewWireSpec.fixedOffsets {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) :
    view.encCiphertextSpan.start = cursor.position + 96 ∧
      view.encCiphertextSpan.stop = cursor.position + 676 ∧
        view.outCiphertextSpan.start = cursor.position + 676 ∧
          view.outCiphertextSpan.stop = next.position := by
  rcases source with ⟨spanStart, spanStop, afterCv, afterCmu, afterEphemeral, afterEnc,
    cv, cmu, ephemeral, encCiphertext, outCiphertext⟩
  rcases cv with ⟨_, cv, _⟩
  rcases cmu with ⟨_, cmu, _⟩
  rcases ephemeral with ⟨_, ephemeral, _⟩
  have cvPosition := cv.1.position_eq
  have cmuPosition := cmu.1.position_eq
  have ephemeralPosition := ephemeral.1.position_eq
  have encPosition := encCiphertext.1.position_eq
  have outPosition := outCiphertext.1.position_eq
  have encStart := encCiphertext.2.1
  have encStop := encCiphertext.2.2
  have outStart := outCiphertext.2.1
  have outStop := outCiphertext.2.2
  simp [encCiphertextBytes, outCiphertextBytes] at encPosition outPosition
  unfold View.encCiphertextSpan at encStart encStop
  unfold View.outCiphertextSpan at outStart outStop
  rw [spanStart] at encStart encStop outStart outStop
  unfold View.encCiphertextSpan View.outCiphertextSpan
  rw [spanStart]
  omega

/-- Appending a V5 output effect preserves the supplied output prefix. -/
theorem append_prefix (out : ByteArray) (value : Value) :
    append out value = out ++ append ByteArray.empty value := by
  calc
    append out value = append (out ++ ByteArray.empty) value := by simp
    _ = out ++ append ByteArray.empty value := by
      simp only [append, Hash32.appendWireBytes, appendLE_prepend, ByteArray.fastAppend_eq,
        ByteArray.append_assoc]

end Output


/-- In the V5 source grammar the shared anchor is absent exactly when there are
no spend effects. -/
theorem ViewWireSpec.anchor_none_iff_spends_nil {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) : view.anchor = none ↔ view.spends = [] := by
  rcases source with ⟨_, _, afterSpends, afterOutputs, spends, outputs, tails⟩
  constructor
  · intro noAnchor
    cases hSpends : view.spends with
    | nil => rfl
    | cons spend rest =>
        cases view.outputs <;> simp only [hSpends] at tails
        all_goals
          rcases tails with ⟨balance, balanceSpan, afterBalance, _, _, _, _, anchorTail⟩
          simp only [hSpends] at anchorTail
          rcases anchorTail with ⟨anchor, anchorSpan, afterAnchor, anchorEq, _, _, _, _⟩
          rw [noAnchor] at anchorEq
          cases anchorEq
  · intro noSpends
    cases hOutputs : view.outputs with
    | nil =>
        simp only [noSpends, hOutputs] at tails
        exact tails.2.1
    | cons output outputs =>
        simp only [noSpends, hOutputs] at tails
        rcases tails with ⟨balance, balanceSpan, afterBalance, _, _, _, _, anchorTail⟩
        simp [noSpends] at anchorTail
        exact anchorTail.1


/-- Effect counts are feasible in the original bounded source before any
authorization arrays are traversed. -/
theorem ViewWireSpec.counts_fit {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    view.spends.length ≤ cursor.remaining / Spend.wireBytes ∧
      view.outputs.length ≤ cursor.remaining / Output.wireBytes := by
  rcases source with ⟨_, _, afterSpends, afterOutputs, spends, outputs, _⟩
  rcases spends with ⟨spendCount, afterSpendCount, spendCompact, spendLength, spendSteps⟩
  rcases outputs with ⟨outputCount, afterOutputCount, outputCompact, outputLength, outputSteps⟩
  have spendBound := steps_minimum_remaining Spend.elementMinimum
    (compactSize64Spec_next_valid spendCompact) spendSteps
  have outputBound := steps_minimum_remaining Output.elementMinimum
    (compactSize64Spec_next_valid outputCompact) outputSteps
  constructor
  · rw [spendLength]
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    exact Nat.le_trans spendBound spendCompact.consumes.advances.remaining_le
  · rw [outputLength]
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have spendStepsView := steps_preserve_view Spend.elementMinimum spendSteps
    have spendCountPosition := spendCompact.consumes.position_eq
    have spendRemaining : afterSpends.remaining ≤ cursor.remaining := by
      unfold Cursor.remaining
      rw [spendStepsView.2.1, spendCompact.consumes.limit_eq]
      omega
    exact Nat.le_trans outputBound
      (Nat.le_trans outputCompact.consumes.advances.remaining_le spendRemaining)
end Zcash.Pools.Sapling.WireV5
