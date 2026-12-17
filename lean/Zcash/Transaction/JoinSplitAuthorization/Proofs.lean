module

public import Zcash.Encoding.Fields.LocalityProofs
public import Zcash.Transaction.JoinSplitAuthorization.Exec

@[expose] public section

namespace Zcash.Transaction.JoinSplitAuthorization

open Zcash.Encoding.Fields

attribute [local simp] bind pure Except.bind Except.pure

/-- The authorization reader is equivalent to the independently ordered two
fixed-width source ranges. -/
theorem readAuthorization_iff (cursor : Cursor) (authorization : AuthorizationView)
    (next : Cursor) :
    readAuthorization cursor = .ok (authorization, next) ↔
      AuthorizationWireSpec cursor authorization next := by
  constructor
  · intro decoded
    cases publicKeyDecoded : readBytes 32 cursor with
    | error error => simp [readAuthorization, publicKeyDecoded] at decoded
    | ok publicKeyResult =>
      rcases publicKeyResult with ⟨publicKey, afterPublicKey⟩
      cases signatureDecoded : readBytes 64 afterPublicKey with
      | error error =>
        simp [readAuthorization, publicKeyDecoded, signatureDecoded] at decoded
      | ok signatureResult =>
        rcases signatureResult with ⟨signature, afterSignature⟩
        have result :
            (({ publicKey, signature } : AuthorizationView), afterSignature) =
              (authorization, next) := by
          simpa [readAuthorization, publicKeyDecoded, signatureDecoded] using decoded
        obtain ⟨authorizationEq, nextEq⟩ := Prod.mk.inj result
        subst authorization
        subst next
        exact ⟨afterPublicKey,
          (readBytes_iff 32 cursor publicKey afterPublicKey).mp publicKeyDecoded,
          (readBytes_iff 64 afterPublicKey signature afterSignature).mp signatureDecoded⟩
  · rintro ⟨afterPublicKey, publicKeySpec, signatureSpec⟩
    have publicKeyDecoded : readBytes 32 cursor = .ok (authorization.publicKey, afterPublicKey) :=
      (readBytes_iff 32 cursor authorization.publicKey afterPublicKey).mpr publicKeySpec
    have signatureDecoded : readBytes 64 afterPublicKey = .ok (authorization.signature, next) :=
      (readBytes_iff 64 afterPublicKey authorization.signature next).mpr signatureSpec
    cases authorization
    simp [readAuthorization, publicKeyDecoded, signatureDecoded]

/-- A conditional authorization source grammar has the same 96-byte lower
bound in its nonempty branch, and consumes no bytes in its empty branch. -/
theorem authorizationOption_advances {cursor next : Cursor}
    {joinSplits : List α} {authorization : Option AuthorizationView}
    (valid : cursor.Valid)
    (specified : AuthorizationOptionWireSpec cursor joinSplits authorization next) :
    cursor.AdvancesAtLeast next (if joinSplits.isEmpty then 0 else 96) := by
  cases joinSplits with
  | nil =>
    cases authorization <;> simp [AuthorizationOptionWireSpec] at specified ⊢
    subst next
    exact ⟨valid, rfl, rfl, by omega, valid.1⟩
  | cons head tail =>
    cases authorization with
    | none => simp [AuthorizationOptionWireSpec] at specified
    | some authorization =>
      rcases specified with ⟨afterPublicKey, publicKeySpec, signatureSpec⟩
      have consumed := Cursor.Consumes.compose publicKeySpec.1 signatureSpec.1
      refine ⟨consumed.1, consumed.bytes_eq, consumed.limit_eq, ?_, consumed.2.2⟩
      change cursor.position + 96 ≤ next.position
      rw [consumed.position_eq]
      omega

/-- The independent conditional-tail grammar makes authorization presence
equivalent to a nonempty JoinSplit vector. -/
theorem AuthorizationOptionWireSpec.present_iff_nonempty {cursor next : Cursor}
    {joinSplits : List α} {authorization : Option AuthorizationView}
    (specified : AuthorizationOptionWireSpec cursor joinSplits authorization next) :
    authorization.isSome ↔ joinSplits ≠ [] := by
  cases joinSplits <;> cases authorization <;>
    simp [AuthorizationOptionWireSpec] at specified ⊢

theorem AuthorizationOptionWireSpec.position_eq {cursor next : Cursor}
    {joins : List α} {tail : Option AuthorizationView}
    (wire : AuthorizationOptionWireSpec cursor joins tail next) :
    next.position = cursor.position + (if joins.isEmpty then 0 else 96) := by
  cases joins <;> cases tail <;> simp [AuthorizationOptionWireSpec] at wire ⊢
  · exact congrArg Cursor.position wire
  · obtain ⟨_, key, signature⟩ := wire
    rw [signature.1.position_eq, key.1.position_eq]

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
theorem appendAuthorizationOption_reconstruct (out base : ByteArray)
    {cursor next : Cursor} {joinSplits : List α}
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

/-- Transport an authorization's two fixed source ranges to an agreeing
replacement cursor without changing either range coordinate. -/
theorem AuthorizationWireSpec.replace_source {cursor next replacement : Cursor}
    {authorization : AuthorizationView}
    (source : AuthorizationWireSpec cursor authorization next)
    (frame : cursor.Replacement next replacement) :
    AuthorizationWireSpec replacement authorization { replacement with position := next.position } := by
  rcases source with ⟨afterPublicKey, publicKeySpec, signatureSpec⟩
  have signatureOrder := signatureSpec.1.advances.position_le
  obtain ⟨publicKeyFrame, signatureFrame⟩ :=
    frame.split publicKeySpec.1.advances signatureOrder
  exact ⟨_, publicKeySpec.replace_source publicKeyFrame,
    signatureSpec.replace_source signatureFrame⟩

/-- Transport conditional authorization presence without creating or dropping a
tail. The empty branch remains an exact zero-width transition. -/
theorem AuthorizationOptionWireSpec.replace_source {cursor next replacement : Cursor}
    {joinSplits : List α} {authorization : Option AuthorizationView}
    (source : AuthorizationOptionWireSpec cursor joinSplits authorization next)
    (frame : cursor.Replacement next replacement) :
    AuthorizationOptionWireSpec replacement joinSplits authorization
      { replacement with position := next.position } := by
  cases joinSplits with
  | nil =>
    cases authorization with
    | none =>
      change next = cursor at source
      change { replacement with position := next.position } = replacement
      subst next
      rw [← frame.start_eq]
    | some authorization => simp [AuthorizationOptionWireSpec] at source
  | cons joinSplit joinSplits =>
    cases authorization with
    | none => simp [AuthorizationOptionWireSpec] at source
    | some authorization =>
      exact AuthorizationWireSpec.replace_source source frame

/-- Authorization materialization is invariant under any agreeing replacement
of the complete authorization source interval. -/
theorem AuthorizationWireSpec.materialize_replace_source {cursor next replacement : Cursor}
    {authorization : AuthorizationView}
    (source : AuthorizationWireSpec cursor authorization next)
    (frame : cursor.Replacement next replacement) :
    AuthorizationView.materialize replacement.bytes authorization =
      AuthorizationView.materialize cursor.bytes authorization := by
  rcases source with ⟨afterPublicKey, publicKeySpec, signatureSpec⟩
  have publicKeyValid := bytesSpec_span_valid publicKeySpec
  have signatureValidAtAfter := bytesSpec_span_valid signatureSpec
  have afterPublicKeyBytes : afterPublicKey.bytes = cursor.bytes := publicKeySpec.1.bytes_eq
  have signatureValid : authorization.signature.ValidFor cursor.bytes := by
    simpa only [afterPublicKeyBytes] using signatureValidAtAfter
  have publicKeyStart : cursor.position ≤ authorization.publicKey.start := by
    rw [publicKeySpec.2.1]
    exact Nat.le_refl _
  have publicKeyStop : authorization.publicKey.stop ≤ next.position := by
    rw [publicKeySpec.2.2]
    exact signatureSpec.1.advances.position_le
  have signatureStart : cursor.position ≤ authorization.signature.start := by
    rw [signatureSpec.2.1, publicKeySpec.1.position_eq]
    omega
  have signatureStop : authorization.signature.stop ≤ next.position := by
    rw [signatureSpec.2.2]
    exact Nat.le_refl _
  unfold AuthorizationView.materialize
  rw [frame.extract_eq publicKeyValid publicKeyStart publicKeyStop,
    frame.extract_eq signatureValid signatureStart signatureStop]

/-- A materialized authorization together with the exact source view that
materializes it. -/
def AuthorizationValueWireSpec (cursor : Cursor) (authorization : AuthorizationValue)
    (next : Cursor) : Prop :=
  ∃ source : AuthorizationView, AuthorizationWireSpec cursor source next ∧
    source.materialize cursor.bytes = authorization

/-- A representation-domain-valid authorization writer has its independent
source grammar in arbitrary leading and trailing bytes. -/
theorem appendAuthorization_value_spec_with_suffix (leading suffix : ByteArray)
    (authorization : AuthorizationValue) (wellFormed : authorization.WellFormed) :
    AuthorizationValueWireSpec
      { bytes := leading ++ appendAuthorization ByteArray.empty authorization ++ suffix
        position := leading.size
        limit := (leading ++ appendAuthorization ByteArray.empty authorization ++ suffix).size }
      authorization
      { bytes := leading ++ appendAuthorization ByteArray.empty authorization ++ suffix
        position := leading.size + (appendAuthorization ByteArray.empty authorization).size
        limit := (leading ++ appendAuthorization ByteArray.empty authorization ++ suffix).size } := by
  rcases wellFormed with ⟨publicKeySize, signatureSize⟩
  let bytes := leading ++ appendAuthorization ByteArray.empty authorization ++ suffix
  let start : Cursor := { bytes, position := leading.size, limit := bytes.size }
  let afterPublicKey : Cursor :=
    { bytes, position := (appendBytes leading authorization.publicKey).size, limit := bytes.size }
  let next : Cursor :=
    { bytes, position := leading.size + (appendAuthorization ByteArray.empty authorization).size,
      limit := bytes.size }
  let source : AuthorizationView :=
    { publicKey := { start := leading.size, stop := afterPublicKey.position }
      signature := { start := afterPublicKey.position, stop := next.position } }
  have publicKeySpecRaw :=
    appendBytes_spec_with_suffix leading authorization.publicKey (authorization.signature ++ suffix)
  have signatureSpecRaw :=
    appendBytes_spec_with_suffix (appendBytes leading authorization.publicKey) authorization.signature suffix
  have publicKeySpec : BytesSpec 32 start source.publicKey afterPublicKey := by
    simpa [bytes, start, afterPublicKey, source, appendAuthorization, appendBytes,
      ByteArray.fastAppend_eq, ByteArray.append_assoc, Nat.add_assoc, publicKeySize] using publicKeySpecRaw
  have signatureSpec : BytesSpec 64 afterPublicKey source.signature next := by
    simpa [bytes, afterPublicKey, next, source, appendAuthorization, appendBytes,
      ByteArray.fastAppend_eq, ByteArray.append_assoc, Nat.add_assoc, signatureSize] using signatureSpecRaw
  have publicKeyExtract : source.publicKey.extract bytes = authorization.publicKey := by
    have split := ByteArray.extract_append_size_add
      (a := leading) (b := authorization.publicKey ++ authorization.signature ++ suffix)
      (i := 0) (j := authorization.publicKey.size)
    calc
      source.publicKey.extract bytes =
          (authorization.publicKey ++ authorization.signature ++ suffix).extract 0
            authorization.publicKey.size := by
        simpa [Span.extract, bytes, source, afterPublicKey, appendAuthorization, appendBytes,
          ByteArray.fastAppend_eq, ByteArray.append_assoc] using split
      _ = authorization.publicKey := by
        simpa [ByteArray.append_assoc] using
          ByteArray.extract_append_eq_left (a := authorization.publicKey)
            (b := authorization.signature ++ suffix) rfl
  have signatureExtract : source.signature.extract bytes = authorization.signature := by
    have split := ByteArray.extract_append_size_add
      (a := leading ++ authorization.publicKey) (b := authorization.signature ++ suffix)
      (i := 0) (j := authorization.signature.size)
    calc
      source.signature.extract bytes =
          (authorization.signature ++ suffix).extract 0 authorization.signature.size := by
        simpa [Span.extract, bytes, source, afterPublicKey, next, appendAuthorization, appendBytes,
          ByteArray.fastAppend_eq, ByteArray.append_assoc, Nat.add_assoc] using split
      _ = authorization.signature :=
        ByteArray.extract_append_eq_left (a := authorization.signature) (b := suffix) rfl
  change AuthorizationValueWireSpec start authorization next
  refine ⟨source, ⟨afterPublicKey, publicKeySpec, signatureSpec⟩, ?_⟩
  change AuthorizationValue.mk (source.publicKey.extract bytes)
    (source.signature.extract bytes) = authorization
  cases authorization
  simp_all

theorem appendAuthorizationOption_views (leading suffix : ByteArray)
    (joinSplits : List α) (authorization : Option AuthorizationValue)
    (valid : AuthorizationWellFormed joinSplits authorization) :
    let written := appendAuthorizationOption leading authorization
    let bytes := written ++ suffix
    ∃ tail, AuthorizationOptionWireSpec ⟨bytes, leading.size, bytes.size⟩ joinSplits tail
        ⟨bytes, written.size, bytes.size⟩ ∧
      tail.map (AuthorizationView.materialize bytes) = authorization := by
  cases joinSplits with
  | nil =>
    cases authorization with
    | none => exact ⟨none, rfl, rfl⟩
    | some _ => exact False.elim valid
  | cons _ _ =>
    cases authorization with
    | none => exact False.elim valid
    | some tail =>
      obtain ⟨view, wire, same⟩ := appendAuthorization_value_spec_with_suffix leading suffix tail valid
      refine ⟨some view, ?_, ?_⟩
      · simpa only [AuthorizationOptionWireSpec, appendAuthorizationOption,
          appendAuthorization_prefix leading tail, ByteArray.size_append] using wire
      · simpa only [Option.map, appendAuthorizationOption, appendAuthorization_prefix leading tail] using
          congrArg some same

theorem appendAuthorizationOption_prefix (leading : ByteArray) (authorization : Option AuthorizationValue) :
    appendAuthorizationOption leading authorization =
      leading ++ appendAuthorizationOption ByteArray.empty authorization := by
  cases authorization with
  | none => exact ByteArray.append_empty.symm
  | some tail => exact appendAuthorization_prefix leading tail

/-- The conditional reader selects the same zero-width or 96-byte branch as
its independent grammar. -/
theorem readAuthorizationOption_iff (joinSplits : List α) (cursor : Cursor)
    (authorization : Option AuthorizationView) (next : Cursor) :
    readAuthorizationOption joinSplits cursor = .ok (authorization, next) ↔
      AuthorizationOptionWireSpec cursor joinSplits authorization next := by
  cases joinSplits with
  | nil => cases authorization <;> simp [readAuthorizationOption, AuthorizationOptionWireSpec, eq_comm]
  | cons head tail =>
    cases decoded : readAuthorization cursor with
    | error error =>
      cases authorization with
      | none => simp [readAuthorizationOption, AuthorizationOptionWireSpec, decoded]
      | some auth => simp [readAuthorizationOption, AuthorizationOptionWireSpec,
          ← readAuthorization_iff, decoded]
    | ok result =>
      rcases result with ⟨auth, after⟩
      cases authorization <;> simp [readAuthorizationOption, AuthorizationOptionWireSpec,
        ← readAuthorization_iff, decoded]

/-- The optional contents are independent of any bytes outside their interval. -/
theorem AuthorizationOptionWireSpec.materialize_replace_source {cursor next replacement : Cursor}
    {joinSplits : List α} {authorization : Option AuthorizationView}
    (source : AuthorizationOptionWireSpec cursor joinSplits authorization next)
    (frame : cursor.Replacement next replacement) :
    authorization.map (AuthorizationView.materialize replacement.bytes) =
      authorization.map (AuthorizationView.materialize cursor.bytes) := by
  cases joinSplits <;> cases authorization <;> simp [AuthorizationOptionWireSpec] at source ⊢
  exact AuthorizationWireSpec.materialize_replace_source source frame


end Zcash.Transaction.JoinSplitAuthorization
