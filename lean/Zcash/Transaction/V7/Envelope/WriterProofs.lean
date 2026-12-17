module

public import Zcash.Transaction.V7.Envelope.Writer
public import Zcash.Transaction.V7.Envelope.MapProofs
public import Zcash.Transaction.V7.Envelope.Basics
public import Zcash.Encoding.Fields.ReconstructionProofs

@[expose] public section

namespace Zcash.Transaction.V7.Envelope
open Zcash.Encoding.Fields

theorem validValue_iff (v : Value) : validValue v = true ↔ v.WellFormed := by
  simp only [validValue, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    validDelta, validBundle, validKey, checkMaps_iff, Value.WellFormed, FitsMap,
    Key.Bounded, LEValueInRange]
  constructor
  · intro h
    rcases h with ⟨h, canonical⟩
    rcases h with ⟨h, as⟩
    rcases h with ⟨h, ac⟩
    rcases h with ⟨h, es⟩
    rcases h with ⟨h, ec⟩
    rcases h with ⟨h, ds⟩
    rcases h with ⟨hs, dc⟩
    exact ⟨hs.1, hs.2.1, hs.2.2, ⟨dc, fun x hx => ⟨(ds x hx).1, (ds x hx).2.1⟩⟩,
      ⟨ec, es⟩, ⟨ac, as⟩, fun x hx => (ds x hx).2.2, canonical⟩
  · rintro ⟨hs, hb, hx, ⟨dc, ds⟩, ⟨ec, es⟩, ⟨ac, as⟩, nz, canonical⟩
    refine ⟨?_, canonical⟩
    refine ⟨?_, as⟩
    refine ⟨?_, ac⟩
    refine ⟨?_, es⟩
    refine ⟨?_, ec⟩
    refine ⟨?_, fun x h => ⟨(ds x h).1, (ds x h).2, nz x h⟩⟩
    exact ⟨⟨hs, hb, hx⟩, dc⟩

private theorem chain_prefix (f g : ByteArray → ByteArray)
    (hf : ∀ out, f out = out ++ f ByteArray.empty)
    (hg : ∀ out, g out = out ++ g ByteArray.empty) (out : ByteArray) :
    g (f out) = out ++ g (f ByteArray.empty) := by
  rw [hg (f out), hf out, hg (f ByteArray.empty), ByteArray.append_assoc]

theorem appendKey_prefix (out : ByteArray) (k : Key) :
    appendKey out k = out ++ appendKey ByteArray.empty k := by
  exact chain_prefix _ _ (fun o => appendCompactSize64_prefix o k.typeId)
    (fun o => appendCompactSize64_prefix o k.variant) out

theorem appendDelta_prefix (out : ByteArray) (e : Entry Int) :
    appendDelta out e = out ++ appendDelta ByteArray.empty e := by
  exact chain_prefix _ _ (fun o => appendKey_prefix o e.key)
    (fun o => appendI64_prefix o e.body) out

theorem appendBundle_prefix (out : ByteArray) (e : Entry ByteArray) :
    appendBundle out e = out ++ appendBundle ByteArray.empty e := by
  exact chain_prefix _ _ (fun o => appendKey_prefix o e.key)
    (fun o => appendVarBytes_prefix o e.body) out

theorem append_prefix (out : ByteArray) (v : Value) :
    append out v = out ++ append ByteArray.empty v := by
  apply chain_prefix
    (fun o => appendCounted (appendCounted (appendLE (appendLE (appendLE
      (appendLE o 4 v.header.word) 4 v.header.group) 4 v.header.branch)
      4 v.header.expiry) appendDelta v.deltas) appendBundle v.effects)
    (fun o => appendCounted o appendBundle v.auths) ?_ ?_ out
  · intro o
    apply chain_prefix _ _ ?_
      (fun x => appendCounted_prefix appendBundle (appendBundle ByteArray.empty)
        appendBundle_prefix x v.effects) o
    intro x
    apply chain_prefix _ _ ?_
      (fun y => appendCounted_prefix appendDelta (appendDelta ByteArray.empty)
        appendDelta_prefix y v.deltas) x
    intro y
    apply chain_prefix _ _ ?_ (fun z => appendLE_prefix z 4 v.header.expiry) y
    intro z
    apply chain_prefix _ _ ?_ (fun w => appendLE_prefix w 4 v.header.branch) z
    intro w
    exact chain_prefix _ _ (fun p => appendLE_prefix p 4 v.header.word)
      (fun p => appendLE_prefix p 4 v.header.group) w
  · intro o
    exact appendCounted_prefix appendBundle (appendBundle ByteArray.empty)
      appendBundle_prefix o v.auths

private theorem elements_size {α : Type} (f : ByteArray → α → ByteArray) (s : α → Nat)
    (law : ∀ out x, (f out x).size = out.size + s x)
    (xs : List α) (out : ByteArray) :
    (appendElements f out xs).size = xs.foldl (fun n x => n + s x) out.size := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih => simp only [appendElements_cons, List.foldl_cons, ih, law]

private theorem fold_size {α : Type} (s : α → Nat) (xs : List α) (n : Nat) :
    xs.foldl (fun a x => a + s x) n = n + xs.foldl (fun a x => a + s x) 0 := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (n + s x), ih (0 + s x)]
    omega

theorem append_size (out : ByteArray) (v : Value) :
    (append out v).size = out.size + encodedSize v := by
  have d (o : ByteArray) (e : Entry Int) : (appendDelta o e).size = o.size + deltaSize e := by
    simp only [appendDelta, appendKey, deltaSize, keySize, appendI64_size,
      appendCompactSize64_size]
    omega
  have b (o : ByteArray) (e : Entry ByteArray) : (appendBundle o e).size = o.size + bundleSize e := by
    simp only [appendBundle, appendKey, bundleSize, keySize, appendVarBytes_size,
      appendCompactSize64_size]
    omega
  simp only [append, appendCounted_eq_elements, elements_size _ _ d, elements_size _ _ b,
    appendCompactSize64_size, appendLE_size, encodedSize]
  rw [fold_size bundleSize v.auths, fold_size bundleSize v.effects,
    fold_size deltaSize v.deltas]
  omega

theorem append_suffix (out suffix : ByteArray) (v : Value) :
    append out v ++ suffix = out ++ (append ByteArray.empty v ++ suffix) := by
  rw [append_prefix, ByteArray.append_assoc]

theorem encode_eq_ok_iff (v : Value) (bytes : ByteArray) :
    encode v = .ok bytes ↔ v.WellFormed ∧ append ByteArray.empty v = bytes := by
  by_cases h : validValue v = true <;> simp [encode, h, ← validValue_iff]

theorem encodeWithBudget_eq_ok_iff (cap : Nat) (out : ByteArray) (v : Value)
    (bytes : ByteArray) :
    encodeWithBudget cap out v = .ok bytes ↔
      v.WellFormed ∧ out.size + encodedSize v ≤ cap ∧ append out v = bytes := by
  by_cases h : validValue v = true <;>
    by_cases b : out.size + encodedSize v ≤ cap <;>
      simp [encodeWithBudget, h, b, ← validValue_iff]

theorem delta_extract {c n : Cursor} {l : Located Int} (s : DeltaSpec c l n) :
    c.bytes.extract c.position n.position = appendDelta ByteArray.empty l.item := by
  obtain ⟨_, a, b, t, v, body⟩ := s
  have r₁ : AppendReplay c a (appendCompactSize64 ByteArray.empty l.item.key.typeId) :=
    (AppendReplay.initial c).fixed t.consumes (by simp)
      (appendCompactSize64_extract_of_spec t)
  have r₂ : AppendReplay c b (appendCompactSize64
      (appendCompactSize64 ByteArray.empty l.item.key.typeId) l.item.key.variant) :=
    r₁.fixed v.consumes (appendCompactSize64_prefix _ _) (appendCompactSize64_extract_of_spec v)
  have r₃ := r₂.fixed body.1 (appendI64_prefix _ _) (appendI64_extract_of_spec body)
  exact r₃.original.symm

theorem bundle_extract {c n : Cursor} {l : Located Span} (s : BundleSpec c l n) :
    c.bytes.extract c.position n.position =
      appendBundle ByteArray.empty (materializeBundle c.bytes l) := by
  obtain ⟨_, a, b, t, v, body⟩ := s
  have r₁ : AppendReplay c a (appendCompactSize64 ByteArray.empty l.item.key.typeId) :=
    (AppendReplay.initial c).fixed t.consumes (by simp)
      (appendCompactSize64_extract_of_spec t)
  have r₂ : AppendReplay c b (appendCompactSize64
      (appendCompactSize64 ByteArray.empty l.item.key.typeId) l.item.key.variant) :=
    r₁.fixed v.consumes (appendCompactSize64_prefix _ _) (appendCompactSize64_extract_of_spec v)
  have source := appendVarBytes_extract_of_spec ByteArray.empty body
  have r₃ : AppendReplay c n
      (appendVarBytes (appendCompactSize64
        (appendCompactSize64 ByteArray.empty l.item.key.typeId) l.item.key.variant)
        (l.item.body.extract c.bytes)) := r₂.advance body.advances (by
    rw [appendVarBytes_prefix, ← r₂.sameBytes]
    simpa only [ByteArray.empty_append] using congrArg
      (fun x => appendCompactSize64
        (appendCompactSize64 ByteArray.empty l.item.key.typeId) l.item.key.variant ++ x) source)
  exact r₃.original.symm

theorem header_replay {c n : Cursor} {h : Header} (s : HeaderSpec c h n) :
    AppendReplay c n
      (appendLE (appendLE (appendLE (appendLE ByteArray.empty 4 h.word)
        4 h.group) 4 h.branch) 4 h.expiry) := by
  obtain ⟨a, b, d, w, g, _, branch, expiry⟩ := s
  have r₁ : AppendReplay c a (appendLE ByteArray.empty 4 h.word) :=
    (AppendReplay.initial c).fixed w.1 (by simp) (appendLE_extract_of_spec w)
  have r₂ : AppendReplay c b (appendLE (appendLE ByteArray.empty 4 h.word) 4 h.group) :=
    r₁.fixed g.1 (appendLE_prefix _ _ _) (appendLE_extract_of_spec g)
  have r₃ : AppendReplay c d
      (appendLE (appendLE (appendLE ByteArray.empty 4 h.word) 4 h.group) 4 h.branch) :=
    r₂.fixed branch.1 (appendLE_prefix _ _ _) (appendLE_extract_of_spec branch)
  exact r₃.fixed expiry.1 (appendLE_prefix _ _ _) (appendLE_extract_of_spec expiry)

theorem ViewWireSpec.append_reconstruct {c n : Cursor} {v : View}
    (s : ViewWireSpec c v n) :
    append ByteArray.empty v.materialize = c.bytes.extract c.position n.position := by
  obtain ⟨hc, _, ⟨h, d, e, header, ds, _, es, _, auth⟩, _, _⟩ := s
  have r₁ := header_replay header
  have r₂ := r₁.counted ds deltaMinimum (fun _ x => x.item) appendDelta
    appendDelta_prefix (fun source => delta_extract source)
  have r₃ := r₂.counted es bundleMinimum materializeBundle appendBundle
    appendBundle_prefix (fun source => bundle_extract source)
  have r₄ := r₃.counted auth bundleMinimum materializeBundle appendBundle
    appendBundle_prefix (fun source => bundle_extract source)
  simpa only [append, View.materialize, hc] using r₄.original

private theorem counted_members {α : Type} {P : Cursor → α → Cursor → Prop}
    {minimum : Nat} (min : ElementMinimum minimum P) {c n : Cursor} {xs : List α}
    (s : CountedSpec P c xs n) :
    xs.length ≤ maxCompactSize64 ∧
      ∀ x ∈ xs, ∃ a b, P a x b ∧ a.bytes = c.bytes := by
  obtain ⟨count, after, field, len, steps⟩ := s
  refine ⟨?_, ?_⟩
  · rw [len]
    exact CompactSize64Spec_value_range field
  · intro x hx
    obtain ⟨a, b, step, eq, _, _, _⟩ := steps_member_range min steps x hx
    exact ⟨a, b, step, eq.trans field.consumes.bytes_eq⟩

theorem ViewWireSpec.materialize_wellFormed {c n : Cursor} {v : View}
    (s : ViewWireSpec c v n) : v.materialize.WellFormed := by
  obtain ⟨hc, _, ⟨h, d, e, header, ds, _, es, _, auth⟩, nz, canonical⟩ := s
  have headerBytes := header.consumes.bytes_eq
  obtain ⟨_, _, _, _, _, selected, branch, expiry⟩ := header
  obtain ⟨dc, dm⟩ := counted_members deltaMinimum ds
  obtain ⟨ec, em⟩ := counted_members bundleMinimum es
  obtain ⟨ac, am⟩ := counted_members bundleMinimum auth
  have db : ∀ l ∈ v.deltas, l.item.key.Bounded ∧ I64InRange l.item.body := by
    intro l mem
    obtain ⟨a, b, ⟨_, x, y, t, var, body⟩, _⟩ := dm l mem
    exact ⟨⟨CompactSize64Spec_value_range t, CompactSize64Spec_value_range var⟩,
      I64Spec_value_range body⟩
  have bb : ∀ {xs : List (Located Span)} {start stop : Cursor},
      CountedSpec BundleSpec start xs stop →
      ∀ l ∈ xs, l.item.key.Bounded ∧ (l.item.body.extract start.bytes).size ≤ maxCompactSize64 := by
    intro xs start stop wire l mem
    obtain ⟨_, members⟩ := counted_members bundleMinimum wire
    obtain ⟨a, b, ⟨_, x, y, t, var, len, z, size, bytes⟩, same⟩ := members l mem
    have same' : z.bytes = start.bytes := size.consumes.bytes_eq.trans
      (var.consumes.bytes_eq.trans (t.consumes.bytes_eq.trans same))
    have extract := Span.extract_size (bytesSpec_span_valid bytes)
    rw [same', bytesSpec_length bytes] at extract
    exact ⟨⟨CompactSize64Spec_value_range t, CompactSize64Spec_value_range var⟩,
      extract ▸ CompactSize64Spec_value_range size⟩
  have de : d.bytes = c.bytes := (ds.advances deltaMinimum).2.1.trans headerBytes
  have ee : e.bytes = c.bytes := (es.advances bundleMinimum).2.1.trans de
  simp only [View.materialize, hc, Value.WellFormed, FitsMap, List.length_map,
    List.mem_map, keys] at *
  refine ⟨selected, LESpec_value_range branch, LESpec_value_range expiry,
    ⟨dc, ?_⟩, ⟨ec, ?_⟩, ⟨ac, ?_⟩, ?_, ?_⟩
  · rintro x ⟨l, hl, rfl⟩; exact db l hl
  · rintro x ⟨l, hl, rfl⟩
    simpa [materializeBundle, de] using bb es l hl
  · rintro x ⟨l, hl, rfl⟩
    simpa [materializeBundle, ee] using bb auth l hl
  · rintro x ⟨l, hl, rfl⟩; exact nz l hl
  · simpa [List.map_map, Function.comp_def, materializeBundle] using canonical

theorem ViewWireSpec.encode_original {c n : Cursor} {v : View}
    (s : ViewWireSpec c v n) :
    encode v.materialize = .ok (v.span.extract v.cursor.bytes) := by
  apply (encode_eq_ok_iff _ _).2
  refine ⟨s.materialize_wellFormed, ?_⟩
  simpa [View.span, Span.extract, s.1, s.2.1] using s.append_reconstruct

private def DeltaValueSpec (c : Cursor) (v : Entry Int) (n : Cursor) : Prop :=
  ∃ l, DeltaSpec c l n ∧ l.item = v

private def BundleValueSpec (c : Cursor) (v : Entry ByteArray) (n : Cursor) : Prop :=
  ∃ l, BundleSpec c l n ∧ materializeBundle c.bytes l = v

private theorem delta_forward (out suffix : ByteArray) (v : Entry Int)
    (valid : v.key.Bounded ∧ I64InRange v.body) :
    DeltaValueSpec
      ⟨appendDelta out v ++ suffix, out.size, (appendDelta out v ++ suffix).size⟩ v
      ⟨appendDelta out v ++ suffix, (appendDelta out v).size,
        (appendDelta out v ++ suffix).size⟩ := by
  let a := appendCompactSize64 out v.key.typeId
  let b := appendCompactSize64 a v.key.variant
  let bytes := appendDelta out v ++ suffix
  have enc : appendDelta out v = appendI64 b v.body := rfl
  have eq₁ : appendDelta out v ++ suffix =
      a ++ (appendCompactSize64 ByteArray.empty v.key.variant ++
        appendI64 ByteArray.empty v.body ++ suffix) := by
    rw [enc, appendI64_prefix, show b = appendCompactSize64 a v.key.variant from rfl,
      appendCompactSize64_prefix]
    simp only [ByteArray.append_assoc]
  have eq₂ : appendDelta out v ++ suffix = b ++ (appendI64 ByteArray.empty v.body ++ suffix) := by
    rw [enc, appendI64_prefix, ByteArray.append_assoc]
  have t := appendCompactSize64_spec_with_suffix out v.key.typeId
    (appendCompactSize64 ByteArray.empty v.key.variant ++ appendI64 ByteArray.empty v.body ++ suffix)
    valid.1.1
  have u := appendCompactSize64_spec_with_suffix a v.key.variant
    (appendI64 ByteArray.empty v.body ++ suffix) valid.1.2
  have body := appendI64_spec_with_suffix b v.body suffix valid.2
  refine ⟨⟨out.size, v⟩, ⟨rfl, ⟨bytes, a.size, bytes.size⟩,
    ⟨bytes, b.size, bytes.size⟩, ?_, ?_, ?_⟩, rfl⟩
  · simpa [bytes, a, eq₁, ByteArray.size_append, Nat.add_assoc, appendCompactSize64_size] using t
  · simpa [bytes, a, b, eq₂, ByteArray.size_append, Nat.add_assoc, appendCompactSize64_size] using u
  · simpa [bytes, enc, ByteArray.size_append, appendI64_size] using body

private theorem bundle_forward (out suffix : ByteArray) (v : Entry ByteArray)
    (valid : v.key.Bounded ∧ v.body.size ≤ maxCompactSize64) :
    BundleValueSpec
      ⟨appendBundle out v ++ suffix, out.size, (appendBundle out v ++ suffix).size⟩ v
      ⟨appendBundle out v ++ suffix, (appendBundle out v).size,
        (appendBundle out v ++ suffix).size⟩ := by
  let a := appendCompactSize64 out v.key.typeId
  let b := appendCompactSize64 a v.key.variant
  let bytes := appendBundle out v ++ suffix
  let span : Span := ⟨(appendCompactSize64 b v.body.size).size, (appendVarBytes b v.body).size⟩
  have enc : appendBundle out v = appendVarBytes b v.body := rfl
  have eq₁ : appendBundle out v ++ suffix =
      a ++ (appendCompactSize64 ByteArray.empty v.key.variant ++
        appendVarBytes ByteArray.empty v.body ++ suffix) := by
    rw [enc, appendVarBytes_prefix, show b = appendCompactSize64 a v.key.variant from rfl,
      appendCompactSize64_prefix]
    simp only [ByteArray.append_assoc]
  have eq₂ : appendBundle out v ++ suffix = b ++ (appendVarBytes ByteArray.empty v.body ++ suffix) := by
    rw [enc, appendVarBytes_prefix, ByteArray.append_assoc]
  have t := appendCompactSize64_spec_with_suffix out v.key.typeId
    (appendCompactSize64 ByteArray.empty v.key.variant ++ appendVarBytes ByteArray.empty v.body ++ suffix)
    valid.1.1
  have u := appendCompactSize64_spec_with_suffix a v.key.variant
    (appendVarBytes ByteArray.empty v.body ++ suffix) valid.1.2
  have body := appendVarBytes_spec_with_suffix b v.body suffix valid.2
  refine ⟨⟨out.size, ⟨v.key, span⟩⟩, ⟨rfl, ⟨bytes, a.size, bytes.size⟩,
    ⟨bytes, b.size, bytes.size⟩, ?_, ?_, ?_⟩, ?_⟩
  · simpa [bytes, a, eq₁, ByteArray.size_append, Nat.add_assoc, appendCompactSize64_size] using t
  · simpa [bytes, a, b, eq₂, ByteArray.size_append, Nat.add_assoc, appendCompactSize64_size] using u
  · simpa [bytes, enc, span, ByteArray.size_append] using body.1
  · cases v
    simp only [materializeBundle, enc, span]
    exact congrArg (Entry.mk _) body.2

private theorem delta_counted_forward (out suffix : ByteArray) (xs : List (Entry Int))
    (valid : FitsMap I64InRange xs) :
    ∃ views, CountedSpec DeltaSpec
      ⟨appendCounted out appendDelta xs ++ suffix, out.size,
        (appendCounted out appendDelta xs ++ suffix).size⟩ views
      ⟨appendCounted out appendDelta xs ++ suffix, (appendCounted out appendDelta xs).size,
        (appendCounted out appendDelta xs ++ suffix).size⟩ ∧ views.map Located.item = xs := by
  have wire := appendCounted_spec_with_suffix_of_mem DeltaValueSpec appendDelta
    (appendDelta ByteArray.empty) appendDelta_prefix out xs suffix (by
      intro leading trailing value mem
      have result := delta_forward leading trailing value (valid.2 value mem)
      rw [appendDelta_prefix] at result
      simpa [ByteArray.size_append] using result) valid.1
  obtain ⟨views, source, same⟩ := wire.unmaterialize
    (fun (_ : ByteArray) (x : Located Int) => x.item) deltaMinimum (fun h => h)
  exact ⟨views, source, same⟩

private theorem bundle_counted_forward (out suffix : ByteArray) (xs : List (Entry ByteArray))
    (valid : FitsMap (fun b => b.size ≤ maxCompactSize64) xs) :
    ∃ views, CountedSpec BundleSpec
      ⟨appendCounted out appendBundle xs ++ suffix, out.size,
        (appendCounted out appendBundle xs ++ suffix).size⟩ views
      ⟨appendCounted out appendBundle xs ++ suffix, (appendCounted out appendBundle xs).size,
        (appendCounted out appendBundle xs ++ suffix).size⟩ ∧
      views.map (materializeBundle (appendCounted out appendBundle xs ++ suffix)) = xs := by
  have wire := appendCounted_spec_with_suffix_of_mem BundleValueSpec appendBundle
    (appendBundle ByteArray.empty) appendBundle_prefix out xs suffix (by
      intro leading trailing value mem
      have result := bundle_forward leading trailing value (valid.2 value mem)
      rw [appendBundle_prefix] at result
      simpa [ByteArray.size_append] using result) valid.1
  obtain ⟨views, source, same⟩ := wire.unmaterialize
    materializeBundle bundleMinimum (fun h => h)
  exact ⟨views, source, same⟩

private def appendHeader (out : ByteArray) (h : Header) : ByteArray :=
  appendLE (appendLE (appendLE (appendLE out 4 h.word) 4 h.group) 4 h.branch) 4 h.expiry

private theorem header_prefix (out : ByteArray) (h : Header) :
    appendHeader out h = out ++ appendHeader ByteArray.empty h := by
  apply chain_prefix _ _ ?_ (fun x => appendLE_prefix x 4 h.expiry) out
  intro x
  apply chain_prefix _ _ ?_ (fun y => appendLE_prefix y 4 h.branch) x
  intro y
  exact chain_prefix _ _ (fun z => appendLE_prefix z 4 h.word)
    (fun z => appendLE_prefix z 4 h.group) y

private theorem header_forward (out suffix : ByteArray) (h : Header)
    (selected : h.Selected) (branch : LEValueInRange 4 h.branch)
    (expiry : LEValueInRange 4 h.expiry) :
    HeaderSpec
      ⟨appendHeader out h ++ suffix, out.size, (appendHeader out h ++ suffix).size⟩ h
      ⟨appendHeader out h ++ suffix, (appendHeader out h).size,
        (appendHeader out h ++ suffix).size⟩ := by
  let a := appendLE out 4 h.word
  let b := appendLE a 4 h.group
  let d := appendLE b 4 h.branch
  let bytes := appendHeader out h ++ suffix
  have enc : appendHeader out h = appendLE d 4 h.expiry := rfl
  have eq₁ : appendHeader out h ++ suffix =
      a ++ (appendLE ByteArray.empty 4 h.group ++ appendLE ByteArray.empty 4 h.branch ++
        appendLE ByteArray.empty 4 h.expiry ++ suffix) := by
    rw [enc, appendLE_prefix, show d = appendLE b 4 h.branch from rfl, appendLE_prefix,
      show b = appendLE a 4 h.group from rfl, appendLE_prefix]
    simp only [ByteArray.append_assoc]
  have eq₂ : appendHeader out h ++ suffix =
      b ++ (appendLE ByteArray.empty 4 h.branch ++ appendLE ByteArray.empty 4 h.expiry ++ suffix) := by
    rw [enc, appendLE_prefix, show d = appendLE b 4 h.branch from rfl, appendLE_prefix]
    simp only [ByteArray.append_assoc]
  have eq₃ : appendHeader out h ++ suffix =
      d ++ (appendLE ByteArray.empty 4 h.expiry ++ suffix) := by
    rw [enc, appendLE_prefix, ByteArray.append_assoc]
  have wordBound : h.word < 256 ^ 4 := by
    rw [selected.1]; decide
  have groupBound : h.group < 256 ^ 4 := by
    rw [selected.2]; decide
  have w := appendLE_spec_with_suffix out 4 h.word
    (appendLE ByteArray.empty 4 h.group ++ appendLE ByteArray.empty 4 h.branch ++
      appendLE ByteArray.empty 4 h.expiry ++ suffix) wordBound
  have g := appendLE_spec_with_suffix a 4 h.group
    (appendLE ByteArray.empty 4 h.branch ++ appendLE ByteArray.empty 4 h.expiry ++ suffix) groupBound
  have br := appendLE_spec_with_suffix b 4 h.branch (appendLE ByteArray.empty 4 h.expiry ++ suffix) branch
  have ex := appendLE_spec_with_suffix d 4 h.expiry suffix expiry
  refine ⟨⟨bytes, a.size, bytes.size⟩, ⟨bytes, b.size, bytes.size⟩,
    ⟨bytes, d.size, bytes.size⟩, ?_, ?_, selected, ?_, ?_⟩
  · simpa [bytes, a, eq₁, ByteArray.size_append, Nat.add_assoc, appendLE_size] using w
  · simpa [bytes, a, b, eq₂, ByteArray.size_append, Nat.add_assoc, appendLE_size] using g
  · simpa [bytes, b, d, eq₃, ByteArray.size_append, Nat.add_assoc, appendLE_size] using br
  · simpa [bytes, enc, ByteArray.size_append, appendLE_size] using ex

/-- Writing a well-formed value establishes the complete independent wire relation,
including an arbitrary existing prefix and a suffix outside the encoded interval. -/
theorem wireSpec_append_with_suffix (leading suffix : ByteArray) (v : Value)
    (valid : v.WellFormed) :
    let written := append leading v
    let bytes := written ++ suffix
    WireSpec ⟨bytes, leading.size, bytes.size⟩ v ⟨bytes, written.size, bytes.size⟩ := by
  obtain ⟨selected, branch, expiry, dv, ev, av, nz, canonical⟩ := valid
  let front := appendHeader leading v.header
  let d := appendCounted front appendDelta v.deltas
  let e := appendCounted d appendBundle v.effects
  let written := appendCounted e appendBundle v.auths
  let de := appendCounted ByteArray.empty appendDelta v.deltas
  let ef := appendCounted ByteArray.empty appendBundle v.effects
  let au := appendCounted ByteArray.empty appendBundle v.auths
  have dEq : d = front ++ de := appendCounted_prefix appendDelta
    (appendDelta ByteArray.empty) appendDelta_prefix front v.deltas
  have eEq : e = d ++ ef := appendCounted_prefix appendBundle
    (appendBundle ByteArray.empty) appendBundle_prefix d v.effects
  have wEq : written = e ++ au := appendCounted_prefix appendBundle
    (appendBundle ByteArray.empty) appendBundle_prefix e v.auths
  have wholeD : d ++ (ef ++ au ++ suffix) = written ++ suffix := by
    rw [wEq, eEq]; simp [ByteArray.append_assoc]
  have wholeE : e ++ (au ++ suffix) = written ++ suffix := by
    rw [wEq]; simp [ByteArray.append_assoc]
  have wholeH : front ++ (de ++ ef ++ au ++ suffix) = written ++ suffix := by
    rw [wEq, eEq, dEq]; simp [ByteArray.append_assoc]
  have hs := header_forward leading (de ++ ef ++ au ++ suffix) v.header selected branch expiry
  rw [wholeH] at hs
  obtain ⟨ds, dsWire, dsEq⟩ := delta_counted_forward front (ef ++ au ++ suffix) v.deltas dv
  rw [wholeD] at dsWire
  obtain ⟨es, esWire, esEq⟩ := bundle_counted_forward d (au ++ suffix) v.effects ev
  rw [wholeE] at esWire esEq
  obtain ⟨auth, authWire, authEq⟩ := bundle_counted_forward e suffix v.auths av
  let start : Cursor := ⟨written ++ suffix, leading.size, (written ++ suffix).size⟩
  let view : View := ⟨start, v.header, ds, d.size, es, e.size, auth, written.size⟩
  have dk : keys ds = v.deltas.map Entry.key := by
    have x := congrArg (List.map Entry.key) dsEq
    simpa [keys, List.map_map, Function.comp_def] using x
  have ek : keys es = v.effects.map Entry.key := by
    have x := congrArg (List.map Entry.key) esEq
    simpa [keys, List.map_map, Function.comp_def, materializeBundle] using x
  have ak : keys auth = v.auths.map Entry.key := by
    have x := congrArg (List.map Entry.key) authEq
    simpa [keys, List.map_map, Function.comp_def, materializeBundle] using x
  have nonzero : ∀ l ∈ ds, l.item.body ≠ 0 := by
    intro l mem
    apply nz l.item
    rw [← dsEq]
    exact List.mem_map.mpr ⟨l, mem, rfl⟩
  have can : Canonical (keys ds) (keys es) (keys auth) := by
    rw [dk, ek, ak]
    exact canonical
  refine ⟨view, ?_, ?_⟩
  · refine ⟨rfl, rfl, ⟨_, _, _, hs, dsWire, rfl, esWire, rfl, authWire⟩, nonzero, can⟩
  · change (⟨v.header, ds.map Located.item,
      es.map (materializeBundle (written ++ suffix)),
      auth.map (materializeBundle (written ++ suffix))⟩ : Value) = v
    rw [dsEq, esEq, authEq]

theorem wireSpec_of_encodeWithBudget {cap : Nat} {out bytes : ByteArray} {v : Value}
    (encoded : encodeWithBudget cap out v = .ok bytes) (suffix : ByteArray) :
    WireSpec ⟨bytes ++ suffix, out.size, (bytes ++ suffix).size⟩ v
      ⟨bytes ++ suffix, bytes.size, (bytes ++ suffix).size⟩ := by
  obtain ⟨valid, _, eq⟩ := (encodeWithBudget_eq_ok_iff _ _ _ _).1 encoded
  subst bytes
  exact wireSpec_append_with_suffix out suffix v valid

theorem wireSpec_of_encode {bytes : ByteArray} {v : Value}
    (encoded : encode v = .ok bytes) :
    WireSpec ⟨bytes, 0, bytes.size⟩ v ⟨bytes, bytes.size, bytes.size⟩ := by
  obtain ⟨valid, eq⟩ := (encode_eq_ok_iff _ _).1 encoded
  subst bytes
  simpa only [ByteArray.append_empty, ByteArray.size_empty] using
    wireSpec_append_with_suffix ByteArray.empty ByteArray.empty v valid

theorem encode_of_wellFormed (v : Value) (valid : v.WellFormed) :
    encode v = .ok (append ByteArray.empty v) :=
  (encode_eq_ok_iff _ _).2 ⟨valid, rfl⟩

theorem encodeWithBudget_of_wellFormed (cap : Nat) (out : ByteArray) (v : Value)
    (valid : v.WellFormed) (budget : out.size + encodedSize v ≤ cap) :
    encodeWithBudget cap out v = .ok (append out v) :=
  (encodeWithBudget_eq_ok_iff _ _ _ _).2 ⟨valid, budget, rfl⟩

theorem encodeWithBudget_size_le {cap : Nat} {out bytes : ByteArray} {v : Value}
    (encoded : encodeWithBudget cap out v = .ok bytes) : bytes.size ≤ cap := by
  obtain ⟨_, budget, eq⟩ := (encodeWithBudget_eq_ok_iff _ _ _ _).1 encoded
  rw [← eq, append_size]
  exact budget

end Zcash.Transaction.V7.Envelope
