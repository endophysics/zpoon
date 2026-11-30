import Zcash.Transaction.EffectiveV2.Proofs
import Zcash.Pools.Sprout.Wire.SourceBytesProofs
import Zcash.Transaction.Transparent.Wire.SourceBytesProofs

namespace Zcash.Transaction.EffectiveV2

open Zcash.Encoding
open Zcash.Encoding.Fields

/-- Appending an authorization tail preserves every supplied output byte. -/
theorem appendAuthorization_prefix (out : ByteArray) (authorization : AuthorizationValue) :
    appendAuthorization out authorization = out ++ appendAuthorization ByteArray.empty authorization := by
  simp [appendAuthorization, ByteArray.fastAppend_eq, ByteArray.append_assoc]

/-- A specified authorization materializes to its fixed protocol widths. -/
theorem AuthorizationWireSpec.materialize_sizes {cursor next : Cursor}
    {authorization : AuthorizationView}
    (specified : AuthorizationWireSpec cursor authorization next) :
    (AuthorizationView.materialize cursor.bytes authorization).publicKey.size = 32 ∧
      (AuthorizationView.materialize cursor.bytes authorization).signature.size = 64 := by
  rcases specified with ⟨afterPublicKey, publicKeySpec, signatureSpec⟩
  have publicKeyValid := bytesSpec_span_valid publicKeySpec
  have signatureValid := bytesSpec_span_valid signatureSpec
  have afterPublicKeyBytes : afterPublicKey.bytes = cursor.bytes := publicKeySpec.1.bytes_eq
  constructor
  · change (authorization.publicKey.extract cursor.bytes).size = 32
    rw [Span.extract_size publicKeyValid]
    exact bytesSpec_length publicKeySpec
  · change (authorization.signature.extract cursor.bytes).size = 64
    rw [← afterPublicKeyBytes]
    rw [Span.extract_size signatureValid]
    exact bytesSpec_length signatureSpec

/-- Re-encoding a specified authorization tail reproduces its exact original
source interval, including both public key and signature bytes. -/
theorem AuthorizationWireSpec.append_reconstruct {cursor next : Cursor}
    {authorization : AuthorizationView}
    (specified : AuthorizationWireSpec cursor authorization next) :
    appendAuthorization ByteArray.empty (AuthorizationView.materialize cursor.bytes authorization) =
      cursor.bytes.extract cursor.position next.position := by
  rcases specified with ⟨afterPublicKey, publicKeySpec, signatureSpec⟩
  have afterPublicKeyBytes : afterPublicKey.bytes = cursor.bytes := publicKeySpec.1.bytes_eq
  have publicKeyExtract := bytesSpec_extract publicKeySpec
  have signatureExtract :
      authorization.signature.extract cursor.bytes =
        cursor.bytes.extract afterPublicKey.position next.position := by
    simpa only [afterPublicKeyBytes] using bytesSpec_extract signatureSpec
  have publicKeyOrder : cursor.position ≤ afterPublicKey.position := by
    rw [publicKeySpec.1.position_eq]
    omega
  have signatureOrder : afterPublicKey.position ≤ next.position := by
    rw [signatureSpec.1.position_eq]
    omega
  have sourceSplit :
      cursor.bytes.extract cursor.position next.position =
        cursor.bytes.extract cursor.position afterPublicKey.position ++
          cursor.bytes.extract afterPublicKey.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterPublicKey.position publicKeyOrder signatureOrder
  calc
    appendAuthorization ByteArray.empty (AuthorizationView.materialize cursor.bytes authorization) =
        authorization.publicKey.extract cursor.bytes ++ authorization.signature.extract cursor.bytes := by
      simp [appendAuthorization, AuthorizationView.materialize, ByteArray.fastAppend_eq]
    _ = cursor.bytes.extract cursor.position afterPublicKey.position ++
          cursor.bytes.extract afterPublicKey.position next.position := by
      rw [publicKeyExtract, signatureExtract]
    _ = cursor.bytes.extract cursor.position next.position := sourceSplit.symm

/-- The optional writer consumes exactly the independently specified tail. -/
private theorem appendAuthorizationOption_reconstruct (out base : ByteArray)
    {cursor next : Cursor} {joinSplits : List Pools.Sprout.Wire.View}
    {authorization : Option AuthorizationView}
    (bytes : cursor.bytes = base)
    (specified : AuthorizationOptionWireSpec cursor joinSplits authorization next) :
    appendAuthorizationOption out (authorization.map (AuthorizationView.materialize base)) =
      out ++ cursor.bytes.extract cursor.position next.position := by
  subst base
  cases joinSplits <;> cases authorization <;> simp [AuthorizationOptionWireSpec] at specified
  · subst next
    simp [appendAuthorizationOption]
  · simp only [Option.map, appendAuthorizationOption, appendAuthorization_prefix out, specified.append_reconstruct]

private theorem append_prepend {α : Type} (writer : ByteArray → α → ByteArray)
    (law : ∀ out value, writer out value = out ++ writer ByteArray.empty value)
    (leading out : ByteArray) (value : α) :
    writer (leading ++ out) value = leading ++ writer out value := by
  rw [law (leading ++ out), law out, ByteArray.append_assoc]

private theorem appendCounted_prepend {α : Type} (writer : ByteArray → α → ByteArray)
    (law : ∀ out value, writer out value = out ++ writer ByteArray.empty value)
    (leading out : ByteArray) (values : List α) :
    appendCounted (leading ++ out) writer values = leading ++ appendCounted out writer values := by
  rw [appendCounted_prefix writer _ law (leading ++ out), appendCounted_prefix writer _ law out,
    ByteArray.append_assoc]

/-- Complete effective-V2 writes preserve an arbitrary accumulator prefix. -/
theorem append_prefix (leading : ByteArray) (value : Value) :
    append leading value = leading ++ append ByteArray.empty value := by
  calc
    append leading value = append (leading ++ ByteArray.empty) value := by simp
    _ = leading ++ append ByteArray.empty value := by
      rcases value with ⟨version, inputs, outputs, lockTime, joinSplits, authorization⟩
      cases authorization <;> simp only [append, appendAuthorizationOption,
        append_prepend VersionWord.append VersionWord.append_prefix,
        appendCounted_prepend Transparent.Wire.appendInput Transparent.Wire.appendInput_prefix,
        appendCounted_prepend Transparent.Wire.appendOutput Transparent.Wire.appendOutput_prefix,
        append_prepend Words.appendUInt32 Words.appendUInt32_prefix,
        appendCounted_prepend Pools.Sprout.Wire.append Pools.Sprout.Wire.append_prefix,
        append_prepend appendAuthorization appendAuthorization_prefix]

/-- Re-encoding reconstructs the entire independently specified transaction,
including the original selector word and any transaction-wide authorization. -/
theorem ViewWireSpec.append_reconstruct {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    append ByteArray.empty view.materialize = cursor.bytes.extract cursor.position next.position := by
  obtain ⟨backing, _, _, afterVersion, _, _, _, _, version, _, inputs, outputs, lock, joins, tail⟩ := source
  have outVersion : AppendReplay cursor afterVersion (VersionWord.append ByteArray.empty view.version) :=
    (AppendReplay.initial cursor).fixed version.1.1
      ByteArray.empty_append.symm (VersionWord.source_extract_eq_append _ _ _ version)
  have outInputs := outVersion.counted inputs Transparent.Wire.inputWireMinimum
    Transparent.Wire.InputView.materialize Transparent.Wire.appendInput
    Transparent.Wire.appendInput_prefix Transparent.Wire.input_append_extract
  have outOutputs := outInputs.counted outputs Transparent.Wire.outputWireMinimum
    Transparent.Wire.OutputView.materialize Transparent.Wire.appendOutput
    Transparent.Wire.appendOutput_prefix Transparent.Wire.output_append_extract
  have lockConsumed := (show ∃ raw, LESpec 4 _ raw _ ∧ view.lockTime = UInt32.ofNat raw from lock)
  obtain ⟨_, lockLE, _⟩ := lockConsumed
  have outLockTime := outOutputs.fixed lockLE.1
    (Words.appendUInt32_prefix _ _) (Words.appendUInt32_extract_of_spec lock).symm
  have outJoins := outLockTime.counted joins Pools.Sprout.Wire.elementMinimum
    Pools.Sprout.Wire.View.materialize Pools.Sprout.Wire.append Pools.Sprout.Wire.append_prefix
    (fun wire => Pools.Sprout.Wire.ViewWireSpec.append_reconstruct wire |>.symm)
  have joinAdvance := joins.advances Pools.Sprout.Wire.elementMinimum
  have final := (outJoins.advance (authorizationOption_advances (joinAdvance.nextValid joinAdvance.1) tail)
    (appendAuthorizationOption_reconstruct _ cursor.bytes outJoins.sameBytes tail)).original
  simpa only [append, View.materialize, View.bytes, backing] using final

end Zcash.Transaction.EffectiveV2
