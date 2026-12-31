module

public import Init.Data.ByteArray.Lemmas
public import Lean.Elab.Tactic.Omega
public import Zcash.Encoding.Fields.CompositionExec
public import Zcash.Encoding.Fields.Proofs

@[expose] public section

namespace Zcash.Encoding.Fields

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

/-- Opaque appending preserves its supplied byte prefix. -/
theorem appendBytes_prefix (out bytes : ByteArray) :
    appendBytes out bytes = out ++ appendBytes ByteArray.empty bytes := by
  simp [appendBytes]

theorem appendBytes_spec_with_suffix (out payload suffix : ByteArray) :
    BytesSpec payload.size
      { bytes := appendBytes out payload ++ suffix
        position := out.size
        limit := (appendBytes out payload).size + suffix.size }
      { start := out.size, stop := (appendBytes out payload).size }
      { bytes := appendBytes out payload ++ suffix
        position := (appendBytes out payload).size
        limit := (appendBytes out payload).size + suffix.size } := by
  refine ⟨?_, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · simp [appendBytes, ByteArray.size_append]
      omega
    · simp [appendBytes, ByteArray.size_append]
  · simp [Cursor.advance, appendBytes, ByteArray.size_append]
  · simp [appendBytes, ByteArray.size_append]

/-- The endpoint of an exact consumption is again a valid cursor. -/
theorem Cursor.Consumes.nextValid {cursor next : Cursor} {width : Nat}
    (consumes : cursor.Consumes next width) : next.Valid := by
  rcases consumes with ⟨valid, nextEq, nextWithin⟩
  subst next
  constructor
  · simpa [Cursor.advance] using nextWithin
  · simpa [Cursor.advance] using valid.2


/-- A lower-bound transition from a valid source remains a valid cursor view. -/
theorem Cursor.AdvancesAtLeast.nextValid {cursor next : Cursor} {width : Nat}
    (advances : cursor.AdvancesAtLeast next width) (valid : cursor.Valid) : next.Valid := by
  rcases advances with ⟨_, bytesEq, limitEq, _, nextWithin⟩
  constructor
  · rw [limitEq]
    exact nextWithin
  · rw [bytesEq, limitEq]
    exact valid.2

/-- Sequential exact consumptions compose without changing the source view. -/
theorem Cursor.Consumes.compose {cursor middle next : Cursor} {first second : Nat}
    (left : cursor.Consumes middle first) (right : middle.Consumes next second) :
    cursor.Consumes next (first + second) := by
  rcases left with ⟨valid, middleEq, middleWithin⟩
  rcases right with ⟨_, nextEq, nextWithin⟩
  subst middle
  subst next
  refine ⟨valid, ?_, ?_⟩
  · simp [Cursor.advance, Nat.add_assoc]
  · dsimp [Cursor.advance] at nextWithin ⊢
    omega

/-- A fixed opaque read's span lies completely in the source backing bytes. -/
theorem bytesSpec_span_valid {count : Nat} {cursor next : Cursor} {span : Span}
    (spec : BytesSpec count cursor span next) : span.ValidFor cursor.bytes := by
  rcases spec with ⟨consumes, startEq, stopEq⟩
  rcases consumes with ⟨valid, nextEq, nextWithin⟩
  subst next
  constructor
  · dsimp [Cursor.advance] at stopEq
    omega
  · rw [stopEq]
    dsimp [Cursor.advance] at nextWithin
    exact Nat.le_trans nextWithin valid.2

/-- A fixed opaque read consumes exactly the declared number of source bytes. -/
theorem bytesSpec_length {count : Nat} {cursor next : Cursor} {span : Span}
    (spec : BytesSpec count cursor span next) : span.length = count := by
  rcases spec with ⟨consumes, startEq, stopEq⟩
  rcases consumes with ⟨_, nextEq, _⟩
  dsimp [Span.length]
  rw [startEq, stopEq, nextEq]
  simp [Cursor.advance]

/-- The materialized bytes of a fixed opaque read are its exact source subrange. -/
theorem bytesSpec_extract {count : Nat} {cursor next : Cursor} {span : Span}
    (spec : BytesSpec count cursor span next) :
    span.extract cursor.bytes = cursor.bytes.extract cursor.position next.position := by
  simp only [Span.extract]
  rw [spec.2.1, spec.2.2]

/-- Fixed opaque boundaries are uniquely determined by their cursor and count. -/
theorem bytesSpec_deterministic {count : Nat} {cursor next next' : Cursor}
    {span span' : Span} (left : BytesSpec count cursor span next)
    (right : BytesSpec count cursor span' next') : span = span' ∧ next = next' := by
  rcases left with ⟨leftConsumes, leftStart, leftStop⟩
  rcases right with ⟨rightConsumes, rightStart, rightStop⟩
  have nextEq : next = next' := leftConsumes.2.1.trans rightConsumes.2.1.symm
  subst next'
  constructor
  · cases span
    cases span'
    simp_all
  · rfl

/-- Adjacent opaque reads compose into one exact source span. -/
theorem bytesSpec_compose {first second : Nat} {cursor middle next : Cursor}
    {left right : Span} (leftSpec : BytesSpec first cursor left middle)
    (rightSpec : BytesSpec second middle right next) :
    BytesSpec (first + second) cursor { start := left.start, stop := right.stop } next := by
  refine ⟨Cursor.Consumes.compose leftSpec.1 rightSpec.1, leftSpec.2.1, rightSpec.2.2⟩

/-- An opaque span parsed between exact prefix and suffix transitions lies in their total extent. -/
theorem bytesSpec_within_transition {beforeWidth suffix count : Nat}
    {cursor middle after next : Cursor} {span : Span}
    (before : cursor.Consumes middle beforeWidth)
    (body : BytesSpec count middle span after)
    (following : after.Consumes next suffix) :
    span.Within { start := cursor.position, stop := next.position } := by
  rcases before with ⟨_, middleEq, _⟩
  rcases body with ⟨_, bodyStart, bodyStop⟩
  rcases following with ⟨_, nextEq, _⟩
  constructor
  · rw [bodyStart, middleEq]
    dsimp [Cursor.advance]
    omega
  · rw [bodyStop, nextEq]
    dsimp [Cursor.advance]
    omega

/-- Fixed opaque boundaries relink to any backing bytes with the same bounded offsets. -/
theorem bytesSpec_relink {count : Nat} {cursor next : Cursor} {span : Span}
    (spec : BytesSpec count cursor span next) (bytes : ByteArray)
    (bounded : cursor.limit ≤ bytes.size) :
    BytesSpec count
      { bytes := bytes, position := cursor.position, limit := cursor.limit }
      span
      { bytes := bytes, position := next.position, limit := cursor.limit } := by
  rcases spec with ⟨consumes, startEq, stopEq⟩
  rcases consumes with ⟨valid, nextEq, nextWithin⟩
  refine ⟨⟨⟨valid.1, bounded⟩, ?_, nextWithin⟩, startEq, stopEq⟩
  simp [nextEq, Cursor.advance]

/-- The byte size of a valid span is its arithmetic length. -/
theorem Span.extract_size {span : Span} {bytes : ByteArray}
    (valid : span.ValidFor bytes) : (span.extract bytes).size = span.length := by
  rcases valid with ⟨_, bounded⟩
  simp [Span.extract, Span.length, Nat.min_eq_left bounded]

/-- A source span appended to an output has the specified materialized bytes. -/
theorem appendOpaque_spec (out : ByteArray) (span : Span) (bytes : ByteArray)
    (valid : span.ValidFor bytes) : AppendOpaqueSpec out span bytes (appendOpaque out span bytes) := by
  rcases valid with ⟨ordered, bounded⟩
  refine ⟨⟨ordered, bounded⟩, ?_⟩
  have stopEq : span.start + span.length = span.stop := by
    dsimp [Span.length]
    omega
  have available : span.length ≤ bytes.data.size - span.start := by
    dsimp [Span.length]
    have boundedData : span.stop ≤ bytes.data.size := by simpa using bounded
    omega
  have tailEmpty : out.extract (out.size + span.length) out.data.size = ByteArray.empty := by
    apply ByteArray.extract_eq_empty_iff.mpr
    simp [ByteArray.size_data]
  change bytes.copySlice span.start out out.size span.length false =
    out ++ bytes.extract span.start span.stop
  rw [ByteArray.copySlice_eq_append, ByteArray.extract_zero_size, stopEq,
    Nat.min_eq_left available, tailEmpty]
  simp

/-- Appending a valid opaque span leaves the pre-existing output prefix unchanged. -/
theorem appendOpaque_prefix (out : ByteArray) (span : Span) (bytes : ByteArray)
    (valid : span.ValidFor bytes) :
    (appendOpaque out span bytes).extract 0 out.size = out := by
  rw [(appendOpaque_spec out span bytes valid).2]
  simpa using ByteArray.extract_append_eq_left (a := out) (b := span.extract bytes) rfl

/-- The appended output region is exactly the selected source span. -/
theorem appendOpaque_region (out : ByteArray) (span : Span) (bytes : ByteArray)
    (valid : span.ValidFor bytes) :
    (appendOpaque out span bytes).extract out.size (out.size + span.length) = span.extract bytes := by
  rw [(appendOpaque_spec out span bytes valid).2, ← Span.extract_size valid]
  simpa using ByteArray.extract_append_eq_right (a := out) (b := span.extract bytes) rfl rfl

/-- Appending is insensitive to a relinked backing source with the same selected bytes. -/
theorem appendOpaque_congr (out : ByteArray) (span : Span) {bytes bytes' : ByteArray}
    (valid : span.ValidFor bytes) (valid' : span.ValidFor bytes')
    (same : span.extract bytes = span.extract bytes') :
    appendOpaque out span bytes = appendOpaque out span bytes' := by
  rw [(appendOpaque_spec out span bytes valid).2, (appendOpaque_spec out span bytes' valid').2, same]

/-- Appending no elements leaves its input buffer unchanged. -/
@[simp] theorem appendElements_nil {α : Type} (appendElement : ByteArray → α → ByteArray)
    (out : ByteArray) : appendElements appendElement out [] = out := rfl

/-- The element appender is tail-recursive and preserves the supplied element order. -/
@[simp] theorem appendElements_cons {α : Type} (appendElement : ByteArray → α → ByteArray)
    (out : ByteArray) (value : α) (values : List α) :
    appendElements appendElement out (value :: values) =
      appendElements appendElement (appendElement out value) values := rfl

/-- Sequential element encodings compose over list concatenation. -/
theorem appendElements_append {α : Type} (appendElement : ByteArray → α → ByteArray)
    (out : ByteArray) (left right : List α) :
    appendElements appendElement out (left ++ right) =
      appendElements appendElement (appendElements appendElement out left) right := by
  induction left generalizing out with
  | nil => rfl
  | cons value values ih =>
      simpa [appendElements] using ih (appendElement out value)

/-- Prefix-preserving value appenders preserve the original prefix across a whole sequence. -/
theorem appendElements_prefix {α : Type} (appendElement : ByteArray → α → ByteArray)
    (encodeElement : α → ByteArray) (appends : AppendElementSpec appendElement encodeElement)
    (out : ByteArray) (values : List α) :
    appendElements appendElement out values = out ++ appendElements appendElement ByteArray.empty values := by
  induction values generalizing out with
  | nil => simp [appendElements]
  | cons value values ih =>
      calc
        appendElements appendElement out (value :: values) =
            appendElements appendElement (appendElement out value) values := rfl
        _ = appendElement out value ++ appendElements appendElement ByteArray.empty values :=
          ih (appendElement out value)
        _ = (out ++ encodeElement value) ++ appendElements appendElement ByteArray.empty values := by
          rw [appends]
        _ = out ++ (encodeElement value ++ appendElements appendElement ByteArray.empty values) :=
          ByteArray.append_assoc
        _ = out ++ appendElements appendElement (appendElement ByteArray.empty value) values := by
          rw [ih (appendElement ByteArray.empty value), appends ByteArray.empty value]
          simp
        _ = out ++ appendElements appendElement ByteArray.empty (value :: values) := rfl

/-- A membership-restricted element invariant lifts to the encoded ordered list. -/
theorem appendElements_steps_spec_of_mem {α : Type}
    (elementSpec : Cursor → α → Cursor → Prop)
    (appendElement : ByteArray → α → ByteArray) (encodeElement : α → ByteArray)
    (appends : AppendElementSpec appendElement encodeElement)
    (leading suffix : ByteArray) (values : List α)
    (elementForward : ∀ (before after : ByteArray) (value : α), value ∈ values →
      elementSpec
        { bytes := before ++ encodeElement value ++ after,
          position := before.size,
          limit := (before ++ encodeElement value ++ after).size }
        value
        { bytes := before ++ encodeElement value ++ after,
          position := before.size + (encodeElement value).size,
          limit := (before ++ encodeElement value ++ after).size }) :
    Steps elementSpec values.length
      { bytes := leading ++ appendElements appendElement ByteArray.empty values ++ suffix,
        position := leading.size,
        limit := (leading ++ appendElements appendElement ByteArray.empty values ++ suffix).size }
      values
      { bytes := leading ++ appendElements appendElement ByteArray.empty values ++ suffix,
        position := (leading ++ appendElements appendElement ByteArray.empty values).size,
        limit := (leading ++ appendElements appendElement ByteArray.empty values ++ suffix).size } := by
  induction values generalizing leading with
  | nil =>
      simpa [appendElements] using
        (Steps.nil { bytes := leading ++ suffix, position := leading.size, limit := (leading ++ suffix).size })
  | cons value values ih =>
      have sequence :
          appendElements appendElement ByteArray.empty (value :: values) =
            encodeElement value ++ appendElements appendElement ByteArray.empty values := by
        calc
          appendElements appendElement ByteArray.empty (value :: values) =
              appendElements appendElement (appendElement ByteArray.empty value) values := rfl
          _ = appendElement ByteArray.empty value ++
              appendElements appendElement ByteArray.empty values :=
            appendElements_prefix appendElement encodeElement appends
              (appendElement ByteArray.empty value) values
          _ = encodeElement value ++ appendElements appendElement ByteArray.empty values := by
            rw [appends ByteArray.empty value]
            simp
      have head := elementForward leading
        (appendElements appendElement ByteArray.empty values ++ suffix) value (by simp)
      have tailForward : ∀ (before after : ByteArray) (item : α), item ∈ values →
          elementSpec
            { bytes := before ++ encodeElement item ++ after,
              position := before.size,
              limit := (before ++ encodeElement item ++ after).size }
            item
            { bytes := before ++ encodeElement item ++ after,
              position := before.size + (encodeElement item).size,
              limit := (before ++ encodeElement item ++ after).size } :=
        fun before after item member => elementForward before after item (by simp [member])
      have tail := ih (leading := leading ++ encodeElement value) tailForward
      simp only [sequence, ByteArray.append_assoc, ByteArray.size_append,
        List.length_cons] at head tail ⊢
      exact Steps.cons head tail

/-- Encoding an ordered list lifts the source invariant of its elements. -/
theorem appendElements_steps_spec {α : Type}
    (elementSpec : Cursor → α → Cursor → Prop)
    (appendElement : ByteArray → α → ByteArray) (encodeElement : α → ByteArray)
    (appends : AppendElementSpec appendElement encodeElement)
    (elementForward : ∀ (leading suffix : ByteArray) (value : α),
      elementSpec
        { bytes := leading ++ encodeElement value ++ suffix,
          position := leading.size,
          limit := (leading ++ encodeElement value ++ suffix).size }
        value
        { bytes := leading ++ encodeElement value ++ suffix,
          position := leading.size + (encodeElement value).size,
          limit := (leading ++ encodeElement value ++ suffix).size })
    (leading suffix : ByteArray) (values : List α) :
    Steps elementSpec values.length
      { bytes := leading ++ appendElements appendElement ByteArray.empty values ++ suffix,
        position := leading.size,
        limit := (leading ++ appendElements appendElement ByteArray.empty values ++ suffix).size }
      values
      { bytes := leading ++ appendElements appendElement ByteArray.empty values ++ suffix,
        position := (leading ++ appendElements appendElement ByteArray.empty values).size,
        limit := (leading ++ appendElements appendElement ByteArray.empty values ++ suffix).size } :=
  appendElements_steps_spec_of_mem elementSpec appendElement encodeElement appends leading suffix
    values (fun before after value _ => elementForward before after value)


/-- A varbytes writer begins with exactly its canonical CompactSize header. -/
theorem appendVarBytes_header (out bytes : ByteArray) :
    (appendVarBytes out bytes).extract 0 (appendCompactSize64 out bytes.size).size =
      appendCompactSize64 out bytes.size := by
  change ((appendCompactSize64 out bytes.size).fastAppend bytes).extract 0
    (appendCompactSize64 out bytes.size).size = appendCompactSize64 out bytes.size
  rw [ByteArray.fastAppend_eq]
  simpa using ByteArray.extract_append_eq_left
    (a := appendCompactSize64 out bytes.size) (b := bytes) rfl

/-- The opaque payload region of a varbytes writer is exactly its input bytes. -/
theorem appendVarBytes_payload (out bytes : ByteArray) :
    (appendVarBytes out bytes).extract (appendCompactSize64 out bytes.size).size
      ((appendCompactSize64 out bytes.size).size + bytes.size) = bytes := by
  change ((appendCompactSize64 out bytes.size).fastAppend bytes).extract
    (appendCompactSize64 out bytes.size).size
    ((appendCompactSize64 out bytes.size).size + bytes.size) = bytes
  rw [ByteArray.fastAppend_eq]
  simpa using ByteArray.extract_append_eq_right
    (a := appendCompactSize64 out bytes.size) (b := bytes) rfl rfl

/-- A varbytes writer consumes exactly its canonical header and opaque payload lengths. -/
theorem appendVarBytes_size (out bytes : ByteArray) :
    (appendVarBytes out bytes).size = out.size + compactSizeWidth bytes.size + bytes.size := by
  change ((appendCompactSize64 out bytes.size).fastAppend bytes).size =
    out.size + compactSizeWidth bytes.size + bytes.size
  rw [ByteArray.fastAppend_eq, ByteArray.size_append, appendCompactSize64_size]

theorem varBytesVector_size (xs : List α) (getBytes : α → ByteArray) :
    (varBytesVector xs getBytes).size = varBytesVectorWidth xs getBytes := by
  have step (out : ByteArray) (ys : List α) :
      (ys.foldl (fun b x => appendVarBytes b (getBytes x)) out).size =
        ys.foldl (fun n x => n + varBytesWidth (getBytes x).size) out.size := by
    induction ys generalizing out with
    | nil => rfl
    | cons x ys ih =>
      rw [List.foldl_cons, List.foldl_cons, ih, appendVarBytes_size, varBytesWidth, Nat.add_assoc]
  exact step _ xs

theorem varBytesVector_bytes (xs : List α) (getBytes : α → ByteArray) :
    varBytesVector xs getBytes =
      xs.foldr (fun x tail => appendVarBytes .empty (getBytes x) ++ tail) .empty := by
  have step (ys : List α) (out : ByteArray) :
      ys.foldl (fun b x => appendVarBytes b (getBytes x)) out =
        out ++ ys.foldr (fun x tail => appendVarBytes .empty (getBytes x) ++ tail) .empty := by
    induction ys generalizing out with
    | nil => simp
    | cons x ys ih =>
      rw [List.foldl_cons, List.foldr_cons, ih]
      rw [show appendVarBytes out (getBytes x) = out ++ appendVarBytes .empty (getBytes x) by
        simp [appendVarBytes, ByteArray.fastAppend_eq, appendCompactSize64_prefix out,
          ByteArray.append_assoc]]
      rw [ByteArray.append_assoc]
  simpa only [varBytesVector, show ByteArray.emptyWithCapacity (varBytesVectorWidth xs getBytes) =
    ByteArray.empty from rfl, ByteArray.empty_append] using step xs ByteArray.empty

/-- Re-encoding a specified canonical varbytes field reproduces its exact source extent. -/
theorem appendVarBytes_extract_of_spec (out : ByteArray) {cursor next : Cursor} {span : Span}
    (specified : VarBytesSpec cursor span next) :
    appendVarBytes out (span.extract cursor.bytes) =
      out ++ cursor.bytes.extract cursor.position next.position := by
  rcases specified with ⟨count, afterCount, compactSpec, bytesSpec⟩
  have compactExtract := appendCompactSize64_extract_of_spec compactSpec
  rcases compactSpec with ⟨_, _, compactConsumes⟩
  have afterBytes : afterCount.bytes = cursor.bytes := compactConsumes.bytes_eq
  have firstPosition := compactConsumes.position_eq
  have firstOrder : cursor.position ≤ afterCount.position := by
    rw [firstPosition]
    omega
  have secondPosition := bytesSpec.1.position_eq
  have secondOrder : afterCount.position ≤ next.position := by
    rw [secondPosition]
    omega
  have spanValid : span.ValidFor cursor.bytes := by
    simpa [afterBytes] using bytesSpec_span_valid bytesSpec
  have payloadSize : (span.extract cursor.bytes).size = count := by
    calc
      (span.extract cursor.bytes).size = span.length := Span.extract_size spanValid
      _ = count := bytesSpec_length bytesSpec
  have payloadExtract : span.extract cursor.bytes =
      cursor.bytes.extract afterCount.position next.position := by
    simpa [afterBytes] using bytesSpec_extract bytesSpec
  have sourceSplit : cursor.bytes.extract cursor.position next.position =
      cursor.bytes.extract cursor.position afterCount.position ++
        cursor.bytes.extract afterCount.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterCount.position firstOrder secondOrder
  calc
    appendVarBytes out (span.extract cursor.bytes) =
        (appendCompactSize64 out count).fastAppend (span.extract cursor.bytes) := by
          simp [appendVarBytes, payloadSize]
    _ = (out ++ appendCompactSize64 ByteArray.empty count).fastAppend
        (span.extract cursor.bytes) := by rw [appendCompactSize64_prefix]
    _ = (out ++ appendCompactSize64 ByteArray.empty count) ++ span.extract cursor.bytes := by
          rw [ByteArray.fastAppend_eq]
    _ = out ++ (appendCompactSize64 ByteArray.empty count ++ span.extract cursor.bytes) :=
          ByteArray.append_assoc
    _ = out ++ (cursor.bytes.extract cursor.position afterCount.position ++
        cursor.bytes.extract afterCount.position next.position) := by
          rw [← compactExtract, payloadExtract]
    _ = out ++ cursor.bytes.extract cursor.position next.position := by rw [sourceSplit]



/-- Counted writer framing is exactly a CompactSize header followed by ordered elements. -/
theorem appendCounted_eq_elements {α : Type} (out : ByteArray)
    (appendElement : ByteArray → α → ByteArray) (values : List α) :
    appendCounted out appendElement values =
      appendElements appendElement (appendCompactSize64 out values.length) values := rfl

/-- Appending a fixed-width word gives its exact source relation even when
more bytes follow it in the same bounded view. -/
theorem appendLE_spec_with_suffix (out : ByteArray) (width value : Nat)
    (suffix : ByteArray) (bounded : value < 256 ^ width) :
    LESpec width
      ⟨appendLE out width value ++ suffix, out.size, (appendLE out width value).size + suffix.size⟩
      value
      ⟨appendLE out width value ++ suffix, out.size + width,
        (appendLE out width value).size + suffix.size⟩ := by
  let target : Cursor :=
    ⟨appendLE out width value ++ suffix, out.size, (appendLE out width value).size + suffix.size⟩
  have fits : target.position + width ≤ target.limit := by
    simp [target, appendLE_size]
  have valid : target.Valid := by
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) fits, by simp [target, ByteArray.size_append]⟩
  have same : ∀ index, index < width →
      byteAt (appendLE out width value) (out.size + index) =
        byteAt (appendLE out width value ++ suffix) (out.size + index) := by
    intro index within
    symm
    apply byteAt_append_prefix
    rw [appendLE_size]
    omega
  exact LESpec.relink (appendLE_spec out width value bounded) valid fits same

/-- Appending a counted sequence preserves the supplied prefix bytes. -/
theorem appendCounted_prefix {α : Type} (appendElement : ByteArray → α → ByteArray)
    (encodeElement : α → ByteArray) (appends : AppendElementSpec appendElement encodeElement)
    (out : ByteArray) (values : List α) :
    appendCounted out appendElement values =
      out ++ appendCounted ByteArray.empty appendElement values := by
  simp only [appendCounted_eq_elements,
    appendElements_prefix appendElement encodeElement appends
      (appendCompactSize64 out values.length) values,
    appendElements_prefix appendElement encodeElement appends
      (appendCompactSize64 ByteArray.empty values.length) values]
  rw [appendCompactSize64_prefix out values.length, ByteArray.append_assoc]

/-- A canonical counted writer has the independent source specification in an arbitrary suffix. -/
theorem appendCounted_spec_with_suffix {α : Type}
    (elementSpec : Cursor → α → Cursor → Prop)
    (appendElement : ByteArray → α → ByteArray) (encodeElement : α → ByteArray)
    (appends : AppendElementSpec appendElement encodeElement)
    (elementForward : ∀ (leading suffix : ByteArray) (value : α),
      elementSpec
        { bytes := leading ++ encodeElement value ++ suffix,
          position := leading.size,
          limit := (leading ++ encodeElement value ++ suffix).size }
        value
        { bytes := leading ++ encodeElement value ++ suffix,
          position := leading.size + (encodeElement value).size,
          limit := (leading ++ encodeElement value ++ suffix).size })
    (out : ByteArray) (values : List α) (suffix : ByteArray)
    (bounded : values.length ≤ maxCompactSize64) :
    CountedSpec elementSpec
      { bytes := appendCounted out appendElement values ++ suffix,
        position := out.size, limit := (appendCounted out appendElement values ++ suffix).size }
      values
      { bytes := appendCounted out appendElement values ++ suffix,
        position := (appendCounted out appendElement values).size,
        limit := (appendCounted out appendElement values ++ suffix).size } := by
  have countedEq : appendCounted out appendElement values =
      appendCompactSize64 out values.length ++ appendElements appendElement ByteArray.empty values := by
    rw [appendCounted_eq_elements]
    exact appendElements_prefix appendElement encodeElement appends
      (appendCompactSize64 out values.length) values
  have compactSpec : CompactSize64Spec
      { bytes := appendCounted out appendElement values ++ suffix,
        position := out.size, limit := (appendCounted out appendElement values ++ suffix).size }
      values.length
      { bytes := appendCounted out appendElement values ++ suffix,
        position := out.size + compactSizeWidth values.length,
        limit := (appendCounted out appendElement values ++ suffix).size } := by
    simpa [countedEq, ByteArray.append_assoc, ByteArray.size_append, appendCompactSize64_size] using
      appendCompactSize64_spec_with_suffix out values.length
        (appendElements appendElement ByteArray.empty values ++ suffix) bounded
  have elementsSpec := appendElements_steps_spec elementSpec appendElement encodeElement appends
    elementForward (appendCompactSize64 out values.length) suffix values
  refine ⟨values.length,
    { bytes := appendCounted out appendElement values ++ suffix,
      position := out.size + compactSizeWidth values.length,
      limit := (appendCounted out appendElement values ++ suffix).size },
    compactSpec, rfl, ?_⟩
  simpa [countedEq, ByteArray.append_assoc, ByteArray.size_append, appendCompactSize64_size] using
    elementsSpec

/-- A counted writer only needs its element invariant for members of the emitted list. -/
theorem appendCounted_spec_with_suffix_of_mem {α : Type}
    (elementSpec : Cursor → α → Cursor → Prop)
    (appendElement : ByteArray → α → ByteArray) (encodeElement : α → ByteArray)
    (appends : AppendElementSpec appendElement encodeElement)
    (out : ByteArray) (values : List α) (suffix : ByteArray)
    (elementForward : ∀ (leading trailing : ByteArray) (value : α), value ∈ values →
      elementSpec
        { bytes := leading ++ encodeElement value ++ trailing,
          position := leading.size,
          limit := (leading ++ encodeElement value ++ trailing).size }
        value
        { bytes := leading ++ encodeElement value ++ trailing,
          position := leading.size + (encodeElement value).size,
          limit := (leading ++ encodeElement value ++ trailing).size })
    (bounded : values.length ≤ maxCompactSize64) :
    CountedSpec elementSpec
      { bytes := appendCounted out appendElement values ++ suffix,
        position := out.size, limit := (appendCounted out appendElement values ++ suffix).size }
      values
      { bytes := appendCounted out appendElement values ++ suffix,
        position := (appendCounted out appendElement values).size,
        limit := (appendCounted out appendElement values ++ suffix).size } := by
  have countedEq : appendCounted out appendElement values =
      appendCompactSize64 out values.length ++ appendElements appendElement ByteArray.empty values := by
    rw [appendCounted_eq_elements]
    exact appendElements_prefix appendElement encodeElement appends
      (appendCompactSize64 out values.length) values
  have compactSpec : CompactSize64Spec
      { bytes := appendCounted out appendElement values ++ suffix,
        position := out.size, limit := (appendCounted out appendElement values ++ suffix).size }
      values.length
      { bytes := appendCounted out appendElement values ++ suffix,
        position := out.size + compactSizeWidth values.length,
        limit := (appendCounted out appendElement values ++ suffix).size } := by
    simpa [countedEq, ByteArray.append_assoc, ByteArray.size_append, appendCompactSize64_size] using
      appendCompactSize64_spec_with_suffix out values.length
        (appendElements appendElement ByteArray.empty values ++ suffix) bounded
  have elementsSpec := appendElements_steps_spec_of_mem elementSpec appendElement encodeElement appends
    (appendCompactSize64 out values.length) suffix values elementForward
  refine ⟨values.length,
    { bytes := appendCounted out appendElement values ++ suffix,
      position := out.size + compactSizeWidth values.length,
      limit := (appendCounted out appendElement values ++ suffix).size },
    compactSpec, rfl, ?_⟩
  simpa [countedEq, ByteArray.append_assoc, ByteArray.size_append, appendCompactSize64_size] using
    elementsSpec


/-- The empty counted writer consists only of its canonical zero count field. -/
@[simp] theorem appendCounted_nil {α : Type} (out : ByteArray)
    (appendElement : ByteArray → α → ByteArray) :
    appendCounted out appendElement [] = appendCompactSize64 out 0 := rfl

/-- The checked varbytes encoder accepts exactly the full-u64 length domain. -/
theorem encodeVarBytes_ok (out bytes : ByteArray) (bounded : bytes.size ≤ maxCompactSize64) :
    encodeVarBytes out bytes = .ok (appendVarBytes out bytes) := by
  simp [encodeVarBytes, bounded]

/-- Values outside CompactSize's full-u64 length domain are rejected explicitly. -/
theorem encodeVarBytes_refused (out bytes : ByteArray) (unbounded : ¬ bytes.size ≤ maxCompactSize64) :
    encodeVarBytes out bytes = .error .outOfRange := by
  simp [encodeVarBytes, unbounded]

/-- The checked varbytes encoder's success result is uniquely its pure encoding. -/
theorem encodeVarBytes_iff (out bytes result : ByteArray) :
    encodeVarBytes out bytes = .ok result ↔
      bytes.size ≤ maxCompactSize64 ∧ result = appendVarBytes out bytes := by
  constructor
  · intro encoded
    by_cases bounded : bytes.size ≤ maxCompactSize64
    · have output : appendVarBytes out bytes = result := by
        simpa [encodeVarBytes, bounded] using encoded
      exact ⟨bounded, output.symm⟩
    · simp [encodeVarBytes, bounded] at encoded
  · rintro ⟨bounded, rfl⟩
    simp [encodeVarBytes, bounded]

/-- The checked counted encoder accepts exactly the full-u64 count domain. -/
theorem encodeCounted_ok {α : Type} (out : ByteArray)
    (appendElement : ByteArray → α → ByteArray) (values : List α)
    (bounded : values.length ≤ maxCompactSize64) :
    encodeCounted out appendElement values = .ok (appendCounted out appendElement values) := by
  simp [encodeCounted, bounded]

/-- Values outside CompactSize's full-u64 count domain are rejected explicitly. -/
theorem encodeCounted_refused {α : Type} (out : ByteArray)
    (appendElement : ByteArray → α → ByteArray) (values : List α)
    (unbounded : ¬ values.length ≤ maxCompactSize64) :
    encodeCounted out appendElement values = .error .outOfRange := by
  simp [encodeCounted, unbounded]

/-- The checked counted encoder's success result is uniquely its pure encoding. -/
theorem encodeCounted_iff {α : Type} (out : ByteArray)
    (appendElement : ByteArray → α → ByteArray) (values : List α) (result : ByteArray) :
    encodeCounted out appendElement values = .ok result ↔
      values.length ≤ maxCompactSize64 ∧ result = appendCounted out appendElement values := by
  constructor
  · intro encoded
    by_cases bounded : values.length ≤ maxCompactSize64
    · have output : appendCounted out appendElement values = result := by
        simpa [encodeCounted, bounded] using encoded
      exact ⟨bounded, output.symm⟩
    · simp [encodeCounted, bounded] at encoded
  · rintro ⟨bounded, rfl⟩
    simp [encodeCounted, bounded]

/-- Every ordered sequence has exactly the number of values stated by its grammar. -/
theorem Steps.length_eq {α : Type} {elementSpec : Cursor → α → Cursor → Prop}
    {count : Nat} {cursor next : Cursor} {values : List α}
    (steps : Steps elementSpec count cursor values next) : values.length = count := by
  induction steps with
  | nil => rfl
  | cons _ _ ih => simpa using congrArg Nat.succ ih

/-- Ordered steps preserve the backing bytes and limit and never move backwards. -/
theorem steps_preserve_view {α : Type} {elementSpec : Cursor → α → Cursor → Prop}
    {minimum count : Nat} {cursor next : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum elementSpec)
    (steps : Steps elementSpec count cursor values next) :
    next.bytes = cursor.bytes ∧ next.limit = cursor.limit ∧ cursor.position ≤ next.position := by
  induction steps with
  | nil =>
      exact ⟨rfl, rfl, Nat.le_refl _⟩
  | cons element tail induction =>
      rcases minimumBound element with ⟨_, bytesEq, limitEq, positionBound, _⟩
      rcases induction with ⟨tailBytes, tailLimit, tailPosition⟩
      refine ⟨tailBytes.trans bytesEq, tailLimit.trans limitEq, ?_⟩
      omega

/-- Ordered element steps cannot move backwards relative to their positive-width bound. -/
theorem steps_minimum_bound {α : Type} {elementSpec : Cursor → α → Cursor → Prop}
    {minimum count : Nat} {cursor next : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum elementSpec)
    (steps : Steps elementSpec count cursor values next) :
    cursor.position + count * minimum ≤ next.position := by
  induction steps with
  | nil => simp
  | cons element tail ih =>
      rcases minimumBound element with ⟨_, _, _, firstBound, _⟩
      simp only [Nat.add_mul, Nat.one_mul]
      omega
/-- Re-encoding ordered elements from their independent source relation reproduces their span. -/
theorem steps_append_extract_of_spec {α : Type}
    (elementSpec : Cursor → α → Cursor → Prop) (minimum : Nat)
    (appendElement : ByteArray → α → ByteArray)
    (appends : AppendElementSpec appendElement (fun value => appendElement ByteArray.empty value))
    (elementExtract : ∀ {cursor next value}, elementSpec cursor value next →
      cursor.bytes.extract cursor.position next.position = appendElement ByteArray.empty value)
    {count : Nat} {cursor next : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum elementSpec)
    (steps : Steps elementSpec count cursor values next) :
    appendElements appendElement ByteArray.empty values =
      cursor.bytes.extract cursor.position next.position := by
  induction steps with
  | nil => simp [appendElements]
  | @cons count cursor after next value values element tail ih =>
      rcases minimumBound element with ⟨_, bytesEq, _, firstBound, _⟩
      have firstOrder : cursor.position ≤ after.position := by omega
      have tailBound := steps_minimum_bound minimumBound tail
      have tailOrder : after.position ≤ next.position := by omega
      calc
        appendElements appendElement ByteArray.empty (value :: values) =
            appendElements appendElement (appendElement ByteArray.empty value) values := rfl
        _ = appendElement ByteArray.empty value ++ appendElements appendElement ByteArray.empty values :=
          appendElements_prefix appendElement (fun value => appendElement ByteArray.empty value)
            appends (appendElement ByteArray.empty value) values
        _ = cursor.bytes.extract cursor.position after.position ++
            after.bytes.extract after.position next.position := by
              rw [← elementExtract element, ih]
        _ = cursor.bytes.extract cursor.position after.position ++
            cursor.bytes.extract after.position next.position := by rw [bytesEq]
        _ = cursor.bytes.extract cursor.position next.position :=
          (ByteArray.extract_eq_extract_append_extract after.position firstOrder tailOrder).symm

/-- Re-encoding a specified canonical counted sequence reproduces its exact source extent. -/
theorem appendCounted_extract_of_spec {α : Type} (out : ByteArray)
    (elementSpec : Cursor → α → Cursor → Prop) (minimum : Nat)
    (appendElement : ByteArray → α → ByteArray)
    (appends : AppendElementSpec appendElement (fun value => appendElement ByteArray.empty value))
    (elementExtract : ∀ {cursor next value}, elementSpec cursor value next →
      cursor.bytes.extract cursor.position next.position = appendElement ByteArray.empty value)
    {cursor next : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum elementSpec)
    (specified : CountedSpec elementSpec cursor values next) :
    appendCounted out appendElement values =
      out ++ cursor.bytes.extract cursor.position next.position := by
  rcases specified with ⟨count, afterCount, compactSpec, lengthEq, steps⟩
  have compactExtract := appendCompactSize64_extract_of_spec compactSpec
  rcases compactSpec with ⟨_, _, compactConsumes⟩
  have afterBytes : afterCount.bytes = cursor.bytes := compactConsumes.bytes_eq
  have firstPosition := compactConsumes.position_eq
  have firstOrder : cursor.position ≤ afterCount.position := by
    rw [firstPosition]
    omega
  have tailBound := steps_minimum_bound minimumBound steps
  have secondOrder : afterCount.position ≤ next.position := by omega
  have elementsExtract : appendElements appendElement ByteArray.empty values =
      cursor.bytes.extract afterCount.position next.position := by
    simpa [afterBytes] using
      steps_append_extract_of_spec elementSpec minimum appendElement appends elementExtract minimumBound steps
  have sourceSplit : cursor.bytes.extract cursor.position next.position =
      cursor.bytes.extract cursor.position afterCount.position ++
        cursor.bytes.extract afterCount.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterCount.position firstOrder secondOrder
  calc
    appendCounted out appendElement values =
        appendElements appendElement (appendCompactSize64 out count) values := by
          rw [appendCounted_eq_elements, lengthEq]
    _ = appendCompactSize64 out count ++ appendElements appendElement ByteArray.empty values :=
      appendElements_prefix appendElement (fun value => appendElement ByteArray.empty value)
        appends (appendCompactSize64 out count) values
    _ = (out ++ appendCompactSize64 ByteArray.empty count) ++
        appendElements appendElement ByteArray.empty values := by rw [appendCompactSize64_prefix]
    _ = out ++ (appendCompactSize64 ByteArray.empty count ++
        appendElements appendElement ByteArray.empty values) := ByteArray.append_assoc
    _ = out ++ (cursor.bytes.extract cursor.position afterCount.position ++
        cursor.bytes.extract afterCount.position next.position) := by
          rw [← compactExtract, elementsExtract]
    _ = out ++ cursor.bytes.extract cursor.position next.position := by rw [sourceSplit]

/-- Ordered element steps remain within the original bounded cursor view. -/
theorem steps_endpoint_within {α : Type} {elementSpec : Cursor → α → Cursor → Prop}
    {minimum count : Nat} {cursor next : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum elementSpec)
    (steps : Steps elementSpec count cursor values next) :
    cursor.Valid → next.position ≤ cursor.limit := by
  induction steps with
  | nil =>
      intro valid
      exact valid.1
  | cons element tail ih =>
      intro valid
      have afterValid := (minimumBound element).nextValid valid
      rcases minimumBound element with ⟨_, _, limitEq, _, _⟩
      have endpointWithin := ih afterValid
      rw [limitEq] at endpointWithin
      exact endpointWithin

/-- A minimum-width ordered grammar proves the count feasibility check before traversal. -/
theorem steps_minimum_remaining {α : Type} {elementSpec : Cursor → α → Cursor → Prop}
    {minimum count : Nat} {cursor next : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum elementSpec)
    (valid : cursor.Valid) (steps : Steps elementSpec count cursor values next) :
    count * minimum ≤ cursor.remaining := by
  have progressed := steps_minimum_bound minimumBound steps
  have endpointWithin := steps_endpoint_within minimumBound steps valid
  dsimp [Cursor.remaining]
  omega

/-- All four canonical CompactSize encodings consume at least one byte. -/
theorem compactSizeWidth_positive (value : Nat) : 0 < compactSizeWidth value := by
  unfold compactSizeWidth
  split <;> (try split) <;> (try split) <;> omega

/-- Canonical CompactSize endpoints preserve cursor validity. -/
theorem compactSize64Spec_next_valid {cursor next : Cursor} {value : Nat}
    (spec : CompactSize64Spec cursor value next) : next.Valid := by
  rcases spec with ⟨_, _, consumes⟩
  exact consumes.nextValid

/-- A counted source grammar proves feasibility at the cursor after its count field. -/
theorem countedSpec_minimum_remaining {α : Type} {elementSpec : Cursor → α → Cursor → Prop}
    {minimum : Nat} {cursor next : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum elementSpec)
    (source : CountedSpec elementSpec cursor values next) :
    ∃ afterCount, CompactSize64Spec cursor values.length afterCount ∧
      values.length * minimum ≤ afterCount.remaining := by
  rcases source with ⟨count, afterCount, compactSpec, lengthEq, steps⟩
  have afterValid : afterCount.Valid := compactSize64Spec_next_valid compactSpec
  refine ⟨afterCount, ?_, ?_⟩
  · rw [lengthEq]
    exact compactSpec
  · rw [lengthEq]
    exact steps_minimum_remaining minimumBound afterValid steps

/-- A counted source grammar is bounded by the original cursor's remaining bytes. -/
theorem countedSpec_minimum_le_remaining {α : Type}
    {elementSpec : Cursor → α → Cursor → Prop} {minimum : Nat}
    {cursor next : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum elementSpec)
    (source : CountedSpec elementSpec cursor values next) :
    values.length * minimum ≤ cursor.remaining := by
  rcases source with ⟨count, afterCount, compactSpec, lengthEq, steps⟩
  have afterValid : afterCount.Valid := compactSize64Spec_next_valid compactSpec
  have afterBound : count * minimum ≤ afterCount.remaining :=
    steps_minimum_remaining minimumBound afterValid steps
  have remainingBound : afterCount.remaining ≤ cursor.remaining := by
    rcases compactSpec with ⟨_, _, consumes⟩
    rcases consumes with ⟨cursorValid, afterEq, _⟩
    have cursorWithin := cursorValid.1
    subst afterCount
    dsimp [Cursor.remaining, Cursor.advance]
    omega
  rw [lengthEq]
  exact Nat.le_trans afterBound remainingBound

/-- A positive minimum width turns the source-byte bound into an exact count budget. -/
theorem countedSpec_le_remaining_div {α : Type}
    {elementSpec : Cursor → α → Cursor → Prop} {minimum : Nat}
    {cursor next : Cursor} {values : List α}
    (minimumPositive : 0 < minimum)
    (minimumBound : ElementMinimum minimum elementSpec)
    (source : CountedSpec elementSpec cursor values next) :
    values.length ≤ cursor.remaining / minimum :=
  (Nat.le_div_iff_mul_le minimumPositive).mpr
    (countedSpec_minimum_le_remaining minimumBound source)

/-- Exact opaque parsing is equivalent to its independent source relation. -/
theorem readBytes_iff (count : Nat) (cursor : Cursor) (span : Span) (next : Cursor) :
    readBytes count cursor = .ok (span, next) ↔ BytesSpec count cursor span next := by
  constructor
  · intro decoded
    cases consumed : consume count cursor with
    | error error => simp [readBytes, consumed] at decoded
    | ok actualNext =>
        have result :
            ({ start := cursor.position, stop := actualNext.position }, actualNext) = (span, next) := by
          simpa [readBytes, consumed] using decoded
        rcases Prod.mk.inj result with ⟨spanEq, nextEq⟩
        subst span
        subst next
        exact ⟨(consume_iff count cursor actualNext).mp consumed, rfl, rfl⟩
  · rintro ⟨consumes, startEq, stopEq⟩
    have consumed : consume count cursor = .ok next := (consume_iff count cursor next).mpr consumes
    have spanEq : span = { start := cursor.position, stop := next.position } := by
      cases span
      simp_all
    rw [spanEq]
    simp [readBytes, consumed]

/-- Canonical CompactSize-prefixed opaque parsing is equivalent to its source relation. -/
theorem readVarBytes_iff (cursor : Cursor) (span : Span) (next : Cursor) :
    readVarBytes cursor = .ok (span, next) ↔ VarBytesSpec cursor span next := by
  constructor
  · intro decoded
    cases compactDecoded : readCompactSize64 cursor with
    | error error => simp [readVarBytes, compactDecoded] at decoded
    | ok result =>
        rcases result with ⟨count, afterCount⟩
        have bytesDecoded : readBytes count afterCount = .ok (span, next) := by
          simpa [readVarBytes, compactDecoded] using decoded
        exact ⟨count, afterCount, (readCompactSize64_iff cursor count afterCount).mp compactDecoded,
          (readBytes_iff count afterCount span next).mp bytesDecoded⟩
  · rintro ⟨count, afterCount, compactSpec, bytesSpec⟩
    have compactDecoded : readCompactSize64 cursor = .ok (count, afterCount) :=
      (readCompactSize64_iff cursor count afterCount).mpr compactSpec
    have bytesDecoded : readBytes count afterCount = .ok (span, next) :=
      (readBytes_iff count afterCount span next).mpr bytesSpec
    simp [readVarBytes, compactDecoded, bytesDecoded]

/-- Raw output parsing is equivalent to raw i64-plus-varbytes framing. -/
theorem readRawOutput_iff (cursor : Cursor) (output : RawOutput) :
    readRawOutput cursor = .ok output ↔ RawOutputSpec cursor output := by
  constructor
  · intro decoded
    cases i64Decoded : readI64 cursor with
    | error error => simp [readRawOutput, i64Decoded] at decoded
    | ok i64Result =>
        rcases i64Result with ⟨value, afterValue⟩
        cases bytesDecoded : readVarBytes afterValue with
        | error error => simp [readRawOutput, i64Decoded, bytesDecoded] at decoded
        | ok bytesResult =>
            rcases bytesResult with ⟨script, next⟩
            have result : { value, script, next } = output := by
              simpa [readRawOutput, i64Decoded, bytesDecoded] using decoded
            subst output
            exact ⟨afterValue, (readI64_iff cursor value afterValue).mp i64Decoded,
              (readVarBytes_iff afterValue script next).mp bytesDecoded⟩
  · rintro ⟨afterValue, i64Spec, bytesSpec⟩
    have i64Decoded : readI64 cursor = .ok (output.value, afterValue) :=
      (readI64_iff cursor output.value afterValue).mpr i64Spec
    have bytesDecoded : readVarBytes afterValue = .ok (output.script, output.next) :=
      (readVarBytes_iff afterValue output.script output.next).mpr bytesSpec
    simp [readRawOutput, i64Decoded, bytesDecoded]

/-- Tail-recursive element parsing preserves source order when its accumulator is reversed. -/
theorem readCountedLoop_iff {α ε δ : Type} (count : Nat)
    (readElement : Cursor → Except ε (α × Cursor)) (onError : List α → ε → δ)
    (elementSpec : Cursor → α → Cursor → Prop)
    (readerIff : ∀ cursor value next,
      readElement cursor = .ok (value, next) ↔ elementSpec cursor value next)
    (cursor : Cursor) (reversed values : List α) (next : Cursor) :
    readCountedLoop count readElement onError cursor reversed = .ok (values, next) ↔
      ∃ suffix, values = reversed.reverse ++ suffix ∧
        Steps elementSpec count cursor suffix next := by
  induction count generalizing cursor reversed values next with
  | zero =>
      constructor
      · intro decoded
        have result : (reversed.reverse, cursor) = (values, next) := by
          simpa [readCountedLoop] using decoded
        rcases Prod.mk.inj result with ⟨valuesEq, nextEq⟩
        subst values
        subst next
        exact ⟨[], by simp, Steps.nil cursor⟩
      · rintro ⟨suffix, valuesEq, steps⟩
        cases steps
        simp_all [readCountedLoop]
  | succ count ih =>
      constructor
      · intro decoded
        cases elementDecoded : readElement cursor with
        | error error => simp [readCountedLoop, elementDecoded] at decoded
        | ok result =>
            rcases result with ⟨value, after⟩
            have element := readerIff cursor value after |>.mp elementDecoded
            have loopDecoded :
                readCountedLoop count readElement onError after (value :: reversed) = .ok (values, next) := by
              simpa [readCountedLoop, elementDecoded] using decoded
            rcases ih after (value :: reversed) values next |>.mp loopDecoded with
              ⟨suffix, valuesEq, tail⟩
            refine ⟨value :: suffix, ?_, Steps.cons element tail⟩
            simpa [List.reverse_cons, List.append_assoc] using valuesEq
      · rintro ⟨suffix, valuesEq, steps⟩
        cases steps with
        | @cons _ _ after _ value tailValues element tail =>
            have elementDecoded : readElement cursor = .ok (value, after) :=
              readerIff cursor value after |>.mpr element
            have loopDecoded :
                readCountedLoop count readElement onError after (value :: reversed) = .ok (values, next) :=
              ih after (value :: reversed) values next |>.mpr
                ⟨tailValues, by simpa [List.reverse_cons, List.append_assoc] using valuesEq, tail⟩
            simpa [readCountedLoop, elementDecoded] using loopDecoded

/-- The successful counted-body result retains the exact element count and
establishes the budget, regardless of how errors are reported by the caller. -/
theorem readCountedBody_sound {α ε δ : Type} (minimum budget count : Nat)
    (readElement : Cursor → Except ε (α × Cursor)) (onError : List α → ε → δ)
    (onFieldError : DecodeError → δ) (elementSpec : Cursor → α → Cursor → Prop)
    (readerIff : ∀ cursor value next,
      readElement cursor = .ok (value, next) ↔ elementSpec cursor value next)
    {afterCount next : Cursor} {values : List α}
    (decoded : readCountedBody minimum budget count readElement onError onFieldError afterCount =
      .ok (values, next)) :
    Steps elementSpec count afterCount values next ∧ count ≤ budget := by
  by_cases zero : minimum = 0
  · simp [readCountedBody, zero] at decoded
  by_cases feasible : count * minimum ≤ afterCount.remaining
  · by_cases budgeted : count ≤ budget
    · have loop : readCountedLoop count readElement onError afterCount [] = .ok (values, next) := by
        simpa [readCountedBody, zero, feasible, budgeted] using decoded
      obtain ⟨suffix, eq, steps⟩ :=
        (readCountedLoop_iff count readElement onError elementSpec readerIff _ _ _ _).mp loop
      simp only [List.reverse_nil, List.nil_append] at eq
      exact ⟨eq.symm ▸ steps, budgeted⟩
    · simp [readCountedBody, zero, feasible, budgeted] at decoded
  · simp [readCountedBody, zero, feasible] at decoded

/-- Positive element minima prove feasibility for an already decoded count. -/
theorem readCountedBody_complete {α ε δ : Type} (minimum budget count : Nat)
    (readElement : Cursor → Except ε (α × Cursor)) (onError : List α → ε → δ)
    (onFieldError : DecodeError → δ) (elementSpec : Cursor → α → Cursor → Prop)
    (readerIff : ∀ cursor value next,
      readElement cursor = .ok (value, next) ↔ elementSpec cursor value next)
    (positive : 0 < minimum) (minimumBound : ElementMinimum minimum elementSpec)
    {afterCount next : Cursor} {values : List α} (valid : afterCount.Valid)
    (steps : Steps elementSpec count afterCount values next) (budgeted : count ≤ budget) :
    readCountedBody minimum budget count readElement onError onFieldError afterCount =
      .ok (values, next) := by
  have feasible := steps_minimum_remaining minimumBound valid steps
  have loop := (readCountedLoop_iff count readElement onError elementSpec readerIff
    afterCount [] values next).mpr ⟨values, by simp, steps⟩
  simp [readCountedBody, Nat.ne_of_gt positive, feasible, budgeted, loop]

/-- Successful counted parsing establishes the independent grammar and its operational budget. -/
theorem readCounted_sound {α : Type} (minimum budget : Nat)
    (readElement : Cursor → Except DecodeError (α × Cursor))
    (elementSpec : Cursor → α → Cursor → Prop)
    (readerIff : ∀ cursor value next,
      readElement cursor = .ok (value, next) ↔ elementSpec cursor value next)
    (cursor : Cursor) (values : List α) (next : Cursor)
    (decoded : readCounted minimum budget readElement cursor = .ok (values, next)) :
    CountedSpec elementSpec cursor values next ∧ values.length ≤ budget := by
  cases compactDecoded : readCompactSize64 cursor with
  | error error => simp [readCounted, compactDecoded] at decoded
  | ok compactResult =>
      rcases compactResult with ⟨count, afterCount⟩
      have bodyDecoded :
          readCountedBody minimum budget count readElement (fun _ error => error) id afterCount =
            .ok (values, next) := by
        simpa [readCounted, compactDecoded] using decoded
      obtain ⟨steps, budgeted⟩ := readCountedBody_sound minimum budget count readElement
        (fun _ error => error) id elementSpec readerIff bodyDecoded
      exact ⟨⟨count, afterCount, (readCompactSize64_iff cursor count afterCount).mp compactDecoded,
        steps.length_eq, steps⟩, steps.length_eq ▸ budgeted⟩

/-- Counted parsing is equivalent to its budget-free source grammar under a positive
minimum-width proof and an explicit budget-adequacy hypothesis. -/
theorem readCounted_iff {α : Type} (minimum budget : Nat)
    (readElement : Cursor → Except DecodeError (α × Cursor))
    (elementSpec : Cursor → α → Cursor → Prop)
    (readerIff : ∀ cursor value next,
      readElement cursor = .ok (value, next) ↔ elementSpec cursor value next)
    (minimumPositive : 0 < minimum)
    (minimumBound : ElementMinimum minimum elementSpec)
    (cursor : Cursor) (values : List α) (next : Cursor)
    (budgetAdequate : values.length ≤ budget) :
    readCounted minimum budget readElement cursor = .ok (values, next) ↔
      CountedSpec elementSpec cursor values next := by
  constructor
  · intro decoded
    exact (readCounted_sound minimum budget readElement elementSpec readerIff cursor values next decoded).1
  · rintro ⟨count, afterCount, compactSpec, lengthEq, steps⟩
    have compactDecoded : readCompactSize64 cursor = .ok (count, afterCount) :=
      (readCompactSize64_iff cursor count afterCount).mpr compactSpec
    have bodyDecoded := readCountedBody_complete minimum budget count readElement
      (fun _ error => error) id elementSpec readerIff minimumPositive minimumBound
      (compactSize64Spec_next_valid compactSpec) steps (lengthEq ▸ budgetAdequate)
    simp [readCounted, compactDecoded, bodyDecoded]

/-- A deterministic executable counted parser has one value list and endpoint. -/
theorem readCounted_deterministic {α : Type} {minimum budget : Nat}
    {readElement : Cursor → Except DecodeError (α × Cursor)} {cursor : Cursor}
    {values values' : List α} {next next' : Cursor}
    (left : readCounted minimum budget readElement cursor = .ok (values, next))
    (right : readCounted minimum budget readElement cursor = .ok (values', next')) :
    values = values' ∧ next = next' := by
  have outputs : Except.ok (values, next) = Except.ok (values', next') := left.symm.trans right
  exact Prod.mk.inj (Except.ok.inj outputs)

/-- The checked canonical varbytes writer has the independent source specification at its prefix. -/
theorem appendVarBytes_spec (out bytes : ByteArray) (bounded : bytes.size ≤ maxCompactSize64) :
    VarBytesSpec
      { bytes := appendVarBytes out bytes, position := out.size, limit := (appendVarBytes out bytes).size }
      { start := out.size + compactSizeWidth bytes.size, stop := (appendVarBytes out bytes).size }
      { bytes := appendVarBytes out bytes,
        position := (appendVarBytes out bytes).size, limit := (appendVarBytes out bytes).size } := by
  have compactSpec : CompactSize64Spec
      { bytes := appendVarBytes out bytes, position := out.size, limit := (appendVarBytes out bytes).size }
      bytes.size
      { bytes := appendVarBytes out bytes, position := out.size + compactSizeWidth bytes.size,
        limit := (appendVarBytes out bytes).size } := by
    simpa [appendVarBytes, ByteArray.fastAppend_eq, ByteArray.size_append, appendCompactSize64_size] using
      appendCompactSize64_spec_with_suffix out bytes.size bytes bounded
  have afterValid := compactSize64Spec_next_valid compactSpec
  refine ⟨bytes.size,
    { bytes := appendVarBytes out bytes, position := out.size + compactSizeWidth bytes.size,
      limit := (appendVarBytes out bytes).size },
    compactSpec, ?_⟩
  refine ⟨⟨afterValid, ?_, Nat.le_refl _⟩, rfl, rfl⟩
  simp [Cursor.advance, appendVarBytes, ByteArray.fastAppend_eq, ByteArray.size_append,
    appendCompactSize64_size, Nat.add_assoc]

/-- Bounded canonical varbytes encoding immediately decodes to its exact opaque span. -/
theorem readVarBytes_appendVarBytes (out bytes : ByteArray) (bounded : bytes.size ≤ maxCompactSize64) :
    readVarBytes
      { bytes := appendVarBytes out bytes, position := out.size, limit := (appendVarBytes out bytes).size } =
      .ok
        ({ start := out.size + compactSizeWidth bytes.size, stop := (appendVarBytes out bytes).size },
          { bytes := appendVarBytes out bytes,
            position := (appendVarBytes out bytes).size, limit := (appendVarBytes out bytes).size }) :=
  (readVarBytes_iff
    { bytes := appendVarBytes out bytes, position := out.size, limit := (appendVarBytes out bytes).size }
    { start := out.size + compactSizeWidth bytes.size, stop := (appendVarBytes out bytes).size }
    { bytes := appendVarBytes out bytes,
      position := (appendVarBytes out bytes).size, limit := (appendVarBytes out bytes).size }).mpr
    (appendVarBytes_spec out bytes bounded)
/-- A bounded counted writer immediately decodes under its per-element forward specification. -/
theorem readCounted_appendCounted_with_suffix {α : Type}
    (minimum budget : Nat) (readElement : Cursor → Except DecodeError (α × Cursor))
    (elementSpec : Cursor → α → Cursor → Prop)
    (readerIff : ∀ cursor value next,
      readElement cursor = .ok (value, next) ↔ elementSpec cursor value next)
    (minimumPositive : 0 < minimum)
    (minimumBound : ElementMinimum minimum elementSpec)
    (appendElement : ByteArray → α → ByteArray) (encodeElement : α → ByteArray)
    (appends : AppendElementSpec appendElement encodeElement)
    (elementForward : ∀ (leading suffix : ByteArray) (value : α),
      elementSpec
        { bytes := leading ++ encodeElement value ++ suffix,
          position := leading.size,
          limit := (leading ++ encodeElement value ++ suffix).size }
        value
        { bytes := leading ++ encodeElement value ++ suffix,
          position := leading.size + (encodeElement value).size,
          limit := (leading ++ encodeElement value ++ suffix).size })
    (out : ByteArray) (values : List α) (suffix : ByteArray)
    (bounded : values.length ≤ maxCompactSize64) (budgetAdequate : values.length ≤ budget) :
    readCounted minimum budget readElement
      { bytes := appendCounted out appendElement values ++ suffix,
        position := out.size, limit := (appendCounted out appendElement values ++ suffix).size } =
      .ok
        (values,
          { bytes := appendCounted out appendElement values ++ suffix,
            position := (appendCounted out appendElement values).size,
            limit := (appendCounted out appendElement values ++ suffix).size }) :=
  (readCounted_iff minimum budget readElement elementSpec readerIff minimumPositive minimumBound
    { bytes := appendCounted out appendElement values ++ suffix,
      position := out.size, limit := (appendCounted out appendElement values ++ suffix).size }
    values
    { bytes := appendCounted out appendElement values ++ suffix,
      position := (appendCounted out appendElement values).size,
      limit := (appendCounted out appendElement values ++ suffix).size }
    budgetAdequate).mpr
    (appendCounted_spec_with_suffix elementSpec appendElement encodeElement appends elementForward
      out values suffix bounded)
/-- A varbytes writer extends the accumulator by the canonical length and payload. -/
theorem appendVarBytes_prefix (out bytes : ByteArray) :
    appendVarBytes out bytes = out ++ appendVarBytes ByteArray.empty bytes := by
  change (appendCompactSize64 out bytes.size).fastAppend bytes =
    out ++ (appendCompactSize64 ByteArray.empty bytes.size).fastAppend bytes
  rw [appendCompactSize64_prefix, ByteArray.fastAppend_eq, ByteArray.fastAppend_eq]
  exact ByteArray.append_assoc

theorem appendI64_spec_with_suffix (out : ByteArray) (value : Int)
    (suffix : ByteArray) (bounded : I64InRange value) :
    I64Spec
      { bytes := appendI64 out value ++ suffix
        position := out.size
        limit := (appendI64 out value).size + suffix.size }
      value
      { bytes := appendI64 out value ++ suffix
        position := out.size + 8
        limit := (appendI64 out value).size + suffix.size } := by
  let target : Cursor :=
    { bytes := appendI64 out value ++ suffix
      position := out.size
      limit := (appendI64 out value).size + suffix.size }
  have targetValid : target.Valid := by
    constructor
    · change out.size ≤ (appendI64 out value).size + suffix.size
      rw [appendI64_size]
      omega
    · change (appendI64 out value).size + suffix.size ≤
        (appendI64 out value ++ suffix).size
      rw [ByteArray.size_append]
      exact Nat.le_refl _
  have targetFits : target.position + 8 ≤ target.limit := by
    change out.size + 8 ≤ (appendI64 out value).size + suffix.size
    rw [appendI64_size]
    omega
  have same : ∀ index, index < 8 →
      byteAt (appendI64 out value) (out.size + index) =
        byteAt (appendI64 out value ++ suffix) (out.size + index) := by
    intro index within
    symm
    apply byteAt_append_prefix
    change out.size + index < (appendLE out 8 (i64Bits value)).size
    rw [appendLE_size]
    omega
  simpa [target, Cursor.advance, appendI64, appendLE_size] using
    (I64Spec.relink (appendI64_spec out value bounded) targetValid targetFits same)

theorem appendVarBytes_spec_with_suffix (out payload suffix : ByteArray)
    (bounded : payload.size ≤ maxCompactSize64) :
    let header := appendCompactSize64 out payload.size
    let encoded := appendVarBytes out payload
    let bytes := encoded ++ suffix
    let span : Span := { start := header.size, stop := encoded.size }
    VarBytesSpec
      { bytes, position := out.size, limit := encoded.size + suffix.size }
      span
      { bytes, position := encoded.size, limit := encoded.size + suffix.size } ∧
      span.extract bytes = payload := by
  dsimp
  let header := appendCompactSize64 out payload.size
  have encoded_eq : appendVarBytes out payload = header ++ payload := by
    simp [header, appendVarBytes, ByteArray.fastAppend_eq]
  have header_size : header.size = out.size + compactSizeWidth payload.size := by
    simp [header, appendCompactSize64_size]
  have encoded_size : (appendVarBytes out payload).size = header.size + payload.size := by
    rw [encoded_eq, ByteArray.size_append]
  have compact : CompactSize64Spec
      { bytes := header ++ (payload ++ suffix), position := out.size,
        limit := header.size + (payload ++ suffix).size }
      payload.size
      { bytes := header ++ (payload ++ suffix),
        position := out.size + compactSizeWidth payload.size,
        limit := header.size + (payload ++ suffix).size } := by
    simpa [header, ByteArray.size_append, Nat.add_assoc] using
      (appendCompactSize64_spec_with_suffix out payload.size (payload ++ suffix) bounded)
  refine ⟨?_, ?_⟩
  · refine ⟨payload.size,
      { bytes := appendVarBytes out payload ++ suffix, position := header.size,
        limit := (appendVarBytes out payload).size + suffix.size }, ?_, ?_⟩
    · simpa [encoded_eq, header_size, ByteArray.append_assoc, ByteArray.size_append,
        Nat.add_assoc] using compact
    · refine ⟨?_, rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · change header.size ≤ (appendVarBytes out payload).size + suffix.size
          rw [encoded_size]
          omega
        · change (appendVarBytes out payload).size + suffix.size ≤
            (appendVarBytes out payload ++ suffix).size
          rw [ByteArray.size_append]
          exact Nat.le_refl _
      · simp [Cursor.advance, encoded_size]
      · change (appendVarBytes out payload).size ≤
          (appendVarBytes out payload).size + suffix.size
        omega
  · change (appendVarBytes out payload ++ suffix).extract header.size
      (appendVarBytes out payload).size = payload
    rw [encoded_size, encoded_eq, ByteArray.append_assoc]
    calc
      (header ++ (payload ++ suffix)).extract header.size (header.size + payload.size) =
          (payload ++ suffix).extract 0 payload.size := by
        simpa using ByteArray.extract_append_size_add
          (a := header) (b := payload ++ suffix) (i := 0) (j := payload.size)
      _ = payload := ByteArray.extract_append_eq_left (a := payload) (b := suffix) rfl

private theorem steps_append_extract_with_base {α β : Type}
    (elementSpec : Cursor → α → Cursor → Prop) (minimum : Nat)
    (appendElement : ByteArray → β → ByteArray) (materialize : ByteArray → α → β)
    (base : ByteArray)
    (appends : AppendElementSpec
      (fun out value => appendElement out (materialize base value))
      (fun value => appendElement ByteArray.empty (materialize base value)))
    (elementExtract : ∀ {cursor next value}, elementSpec cursor value next →
      cursor.bytes = base →
      cursor.bytes.extract cursor.position next.position =
        appendElement ByteArray.empty (materialize base value))
    {count : Nat} {cursor next : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum elementSpec)
    (steps : Steps elementSpec count cursor values next)
    (bytesEq : cursor.bytes = base) :
    appendElements (fun out value => appendElement out (materialize base value))
      ByteArray.empty values = cursor.bytes.extract cursor.position next.position := by
  induction steps with
  | nil => simp [appendElements]
  | @cons count cursor after next value values element tail induction =>
      rcases minimumBound element with ⟨_, afterBytes, _, firstBound, _⟩
      have firstOrder : cursor.position ≤ after.position := by omega
      have tailBound := steps_minimum_bound minimumBound tail
      have tailOrder : after.position ≤ next.position := by omega
      have headExtract := elementExtract element bytesEq
      have tailExtract := induction (afterBytes.trans bytesEq)
      calc
        appendElements (fun out value => appendElement out (materialize base value))
            ByteArray.empty (value :: values) =
            appendElements (fun out value => appendElement out (materialize base value))
              (appendElement ByteArray.empty (materialize base value)) values := rfl
        _ = appendElement ByteArray.empty (materialize base value) ++
            appendElements (fun out value => appendElement out (materialize base value))
              ByteArray.empty values :=
          appendElements_prefix
            (fun out value => appendElement out (materialize base value))
            (fun value => appendElement ByteArray.empty (materialize base value))
            appends (appendElement ByteArray.empty (materialize base value)) values
        _ = cursor.bytes.extract cursor.position after.position ++
            after.bytes.extract after.position next.position := by
          rw [← headExtract, tailExtract]
        _ = cursor.bytes.extract cursor.position after.position ++
            cursor.bytes.extract after.position next.position := by rw [afterBytes]
        _ = cursor.bytes.extract cursor.position next.position :=
          (ByteArray.extract_eq_extract_append_extract after.position firstOrder tailOrder).symm

theorem appendCounted_extract_with_base {α β : Type} (out : ByteArray)
    (elementSpec : Cursor → α → Cursor → Prop) (minimum : Nat)
    (appendElement : ByteArray → β → ByteArray) (materialize : ByteArray → α → β)
    (base : ByteArray)
    (appends : AppendElementSpec
      (fun out value => appendElement out (materialize base value))
      (fun value => appendElement ByteArray.empty (materialize base value)))
    (elementExtract : ∀ {cursor next value}, elementSpec cursor value next →
      cursor.bytes = base →
      cursor.bytes.extract cursor.position next.position =
        appendElement ByteArray.empty (materialize base value))
    {cursor next : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum elementSpec)
    (specified : CountedSpec elementSpec cursor values next)
    (bytesEq : cursor.bytes = base) :
    appendCounted out (fun destination value => appendElement destination (materialize base value))
      values = out ++ cursor.bytes.extract cursor.position next.position := by
  rcases specified with ⟨count, afterCount, compactSpec, lengthEq, steps⟩
  rcases compactSpec with ⟨width, canonical, compactConsumes⟩
  have compactExtract :
      cursor.bytes.extract cursor.position afterCount.position =
        appendCompactSize64 ByteArray.empty count :=
    appendCompactSize64_extract_of_spec ⟨width, canonical, compactConsumes⟩
  have afterBytes : afterCount.bytes = cursor.bytes := compactConsumes.bytes_eq
  have firstOrder : cursor.position ≤ afterCount.position := by
    have position := compactConsumes.position_eq
    omega
  have tailBound := steps_minimum_bound minimumBound steps
  have secondOrder : afterCount.position ≤ next.position := by omega
  have elementsExtract :
      appendElements (fun destination value => appendElement destination (materialize base value))
        ByteArray.empty values = cursor.bytes.extract afterCount.position next.position := by
    simpa only [afterBytes] using
      (steps_append_extract_with_base elementSpec minimum appendElement materialize base appends
        elementExtract minimumBound steps (afterBytes.trans bytesEq))
  have sourceSplit :
      cursor.bytes.extract cursor.position next.position =
        cursor.bytes.extract cursor.position afterCount.position ++
          cursor.bytes.extract afterCount.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterCount.position firstOrder secondOrder
  calc
    appendCounted out (fun destination value => appendElement destination (materialize base value))
        values =
        appendElements (fun destination value => appendElement destination (materialize base value))
          (appendCompactSize64 out count) values := by
      rw [appendCounted_eq_elements, lengthEq]
    _ = appendCompactSize64 out count ++
          appendElements (fun destination value => appendElement destination (materialize base value))
            ByteArray.empty values :=
      appendElements_prefix
        (fun destination value => appendElement destination (materialize base value))
        (fun value => appendElement ByteArray.empty (materialize base value))
        appends (appendCompactSize64 out count) values
    _ = (out ++ appendCompactSize64 ByteArray.empty count) ++
          appendElements (fun destination value => appendElement destination (materialize base value))
            ByteArray.empty values := by rw [appendCompactSize64_prefix]
    _ = out ++ (appendCompactSize64 ByteArray.empty count ++
          appendElements (fun destination value => appendElement destination (materialize base value))
            ByteArray.empty values) := ByteArray.append_assoc
    _ = out ++ (cursor.bytes.extract cursor.position afterCount.position ++
          cursor.bytes.extract afterCount.position next.position) := by
      rw [← compactExtract, elementsExtract]
    _ = out ++ cursor.bytes.extract cursor.position next.position := by rw [sourceSplit]

private theorem appendElements_map {α β : Type}
    (appendElement : ByteArray → β → ByteArray) (materialize : α → β)
    (out : ByteArray) (values : List α) :
    appendElements appendElement out (values.map materialize) =
      appendElements (fun destination value => appendElement destination (materialize value))
        out values := by
  induction values generalizing out with
  | nil => rfl
  | cons value values induction =>
      exact induction (appendElement out (materialize value))

theorem appendCounted_map {α β : Type}
    (appendElement : ByteArray → β → ByteArray) (materialize : α → β)
    (out : ByteArray) (values : List α) :
    appendCounted out appendElement (values.map materialize) =
      appendCounted out (fun destination value => appendElement destination (materialize value))
        values := by
  change appendElements appendElement (appendCompactSize64 out (values.map materialize).length)
      (values.map materialize) =
    appendElements (fun destination value => appendElement destination (materialize value))
      (appendCompactSize64 out values.length) values
  rw [List.length_map]
  exact appendElements_map appendElement materialize _ values

theorem steps_member_range {α : Type} {elementSpec : Cursor → α → Cursor → Prop}
    {minimum count : Nat} {cursor next : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum elementSpec)
    (steps : Steps elementSpec count cursor values next) (value : α)
    (member : value ∈ values) :
    ∃ start stop, elementSpec start value stop ∧
      start.bytes = cursor.bytes ∧ start.limit = cursor.limit ∧
      cursor.position ≤ start.position ∧ stop.position ≤ next.position := by
  induction steps generalizing value with
  | nil => simp at member
  | @cons count cursor after next head tailValues element tail induction =>
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · rcases minimumBound element with ⟨_, bytesEq, limitEq, firstBound, _⟩
        have tailBound := steps_minimum_bound minimumBound tail
        refine ⟨cursor, after, element, rfl, rfl, Nat.le_refl _, ?_⟩
        omega
      · rcases induction value member with
          ⟨start, stop, elementSpecified, startBytes, startLimit, startBound, stopBound⟩
        rcases minimumBound element with ⟨_, bytesEq, limitEq, firstBound, _⟩
        exact ⟨start, stop, elementSpecified, startBytes.trans bytesEq, startLimit.trans limitEq,
          by omega, stopBound⟩

/-- Map ordered source steps along a lawful embedding of element grammars. -/
theorem CountedSpec.map_elements {α β : Type} {element : Cursor → α → Cursor → Prop}
    {other : Cursor → β → Cursor → Prop} {cursor next : Cursor} {values : List α}
    (wire : CountedSpec element cursor values next) (embed : α → β)
    (source : ∀ {c n item}, element c item n → other c (embed item) n) :
    CountedSpec other cursor (values.map embed) next := by
  obtain ⟨count, _, field, len, steps⟩ := wire
  refine ⟨count, _, field, by simp [len], ?_⟩
  clear field len
  induction steps with
  | nil => exact .nil _
  | cons head _ rest => exact .cons (source head) rest

private theorem Steps.unmaterialize {α β : Type}
    {element : Cursor → α → Cursor → Prop} {represented : Cursor → β → Cursor → Prop}
    {minimum count : Nat} {cursor next : Cursor} {values : List β}
    (wire : Steps represented count cursor values next) (materialize : ByteArray → α → β)
    (elementMinimum : ElementMinimum minimum element)
    (recover : ∀ {c n value}, represented c value n →
      ∃ view, element c view n ∧ materialize c.bytes view = value) :
    ∃ views, Steps element count cursor views next ∧ views.map (materialize cursor.bytes) = values := by
  induction wire with
  | nil => exact ⟨[], .nil _, rfl⟩
  | cons head _ ih =>
    obtain ⟨view, source, headEq⟩ := recover head
    obtain ⟨views, rest, tailEq⟩ := ih
    rw [(elementMinimum source).2.1] at tailEq
    exact ⟨view :: views, .cons source rest, by simp only [List.map_cons, headEq, tailEq]⟩

/-- Recover source views of materialized elements, all sharing the original
counted cursor's backing bytes. -/
theorem CountedSpec.unmaterialize {α β : Type}
    {element : Cursor → α → Cursor → Prop} {represented : Cursor → β → Cursor → Prop}
    {minimum : Nat} {cursor next : Cursor} {values : List β}
    (wire : CountedSpec represented cursor values next) (materialize : ByteArray → α → β)
    (elementMinimum : ElementMinimum minimum element)
    (recover : ∀ {c n value}, represented c value n →
      ∃ view, element c view n ∧ materialize c.bytes view = value) :
    ∃ views, CountedSpec element cursor views next ∧ views.map (materialize cursor.bytes) = values := by
  obtain ⟨count, _, field, _, steps⟩ := wire
  obtain ⟨width, canonical, consumed⟩ := field
  obtain ⟨views, framed, same⟩ := steps.unmaterialize materialize elementMinimum recover
  rw [consumed.bytes_eq] at same
  exact ⟨views, ⟨count, _, ⟨width, canonical, consumed⟩, framed.length_eq, framed⟩, same⟩

/-- The canonical count occupies its actual minimal width. -/
theorem CompactSize64Spec.position_eq_width {cursor next : Cursor} {value : Nat}
    (field : CompactSize64Spec cursor value next) :
    next.position = cursor.position + compactSizeWidth value := by
  obtain ⟨width, canonical, consumed⟩ := field
  rw [consumed.position_eq, canonical.1]

/-- A length-prefixed opaque field occupies the actual count width and payload length. -/
theorem VarBytesSpec.position_eq_width {cursor next : Cursor} {span : Span}
    (field : VarBytesSpec cursor span next) :
    next.position = cursor.position + compactSizeWidth span.length + span.length := by
  obtain ⟨_, _, count, bytes⟩ := field
  rw [bytes.1.position_eq, count.position_eq_width, bytesSpec_length bytes]

/-- Sum the independent widths of a canonically counted ordered field. -/
theorem CountedSpec.position_eq_width {α : Type} {element : Cursor → α → Cursor → Prop}
    {cursor next : Cursor} {values : List α} (wire : CountedSpec element cursor values next)
    (width : α → Nat)
    (entryWidth : ∀ {c n x}, element c x n → n.position = c.position + width x) :
    next.position = cursor.position + compactSizeWidth values.length + (values.map width).sum := by
  have extent {count : Nat} {c n : Cursor} {items : List α}
      (steps : Steps element count c items n) :
      n.position = c.position + (items.map width).sum := by
    induction steps with
    | nil => simp
    | cons first _ rest =>
      simp only [List.map_cons, List.sum_cons, rest, entryWidth first, Nat.add_assoc]
  obtain ⟨count, _, field, len, steps⟩ := wire
  rw [extent steps, field.position_eq_width, len]

end Zcash.Encoding.Fields
