module

public import Zcash.Transaction.V7.Shielded.Spec
public import Zcash.Pools.Sapling.WireV5.LocalityProofs
public import Zcash.Pools.Orchard.WireV5.Proofs

@[expose] public section

namespace Zcash.Transaction.V7.Shielded
open Zcash.Encoding.Fields

variable {c n d : Cursor} {r : Record}

theorem SignatureSpec.advances (s : SignatureSpec c r n) : c.AdvancesAtLeast n 0 := by
  obtain ⟨_, info, sig⟩ := s
  have a := info.advances
  have b := sig.1.advances
  exact ⟨a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
    by simpa using Nat.le_trans a.position_le b.position_le,
    by rw [← a.2.2.1]; exact b.2.2.2.2⟩

theorem SignatureSpec.replace_source (s : SignatureSpec c r n) (f : c.Replacement n d) :
    SignatureSpec d r {d with position := n.position} := by
  obtain ⟨_, info, sig⟩ := s
  obtain ⟨fi, fs⟩ := f.split info.advances sig.1.advances.position_le
  exact ⟨_, info.replace_source fi, sig.replace_source fs⟩

theorem SignatureSpec.first_byte_replace (s : SignatureSpec c r n) (f : c.Replacement n d)
    (positive : 0 < r.info.length) : r.variant d.bytes = r.variant c.bytes := by
  obtain ⟨_, ⟨_, _, count, info⟩, sig⟩ := s
  have pre := count.consumes.advances
  have bound := info.1.advances.position_le
  have endBound := sig.1.advances.position_le
  have h := f.agrees r.info.start (by rw [info.2.1]; exact pre.position_le) (by
    have len := info.2.1
    have pos := info.1.position_eq
    have width := info.2.2
    simp only [Span.length] at positive
    change r.info.start < n.position
    omega)
  exact h.symm

theorem RecordSpec.advances (s : RecordSpec c r n) : c.AdvancesAtLeast n 0 :=
  s.1.advances

theorem RecordSpec.replace_source (s : RecordSpec c r n) (f : c.Replacement n d) :
    RecordSpec d r {d with position := n.position} := by
  refine ⟨s.1.replace_source f, ?_⟩
  unfold Wrapper at *
  exact ⟨s.2.1, by rw [s.1.first_byte_replace f s.2.1]; exact s.2.2⟩

private theorem stepsAdvance {α} {R : Cursor → α → Cursor → Prop} {k count : Nat}
    {c n : Cursor} {xs : List α} (s : Steps R count c xs n)
    (bound : ElementMinimum k R) (valid : c.Valid) : c.AdvancesAtLeast n 0 := by
  obtain ⟨bytes, limit, order⟩ := steps_preserve_view bound s
  exact ⟨valid, bytes, limit, by simpa using order, steps_endpoint_within bound s valid⟩

private theorem bytesMin (w : Nat) : ElementMinimum w (BytesSpec w) :=
  fun s => s.1.advances

private theorem recordMin : ElementMinimum 0 RecordSpec := fun s => s.advances

private theorem stepsValid {α} {R : Cursor → α → Cursor → Prop} {k count : Nat}
    {c n : Cursor} {xs : List α} (s : Steps R count c xs n)
    (bound : ElementMinimum k R) (valid : n.Valid) : c.Valid := by
  cases s with
  | nil => exact valid
  | cons first _ => exact (bound first).1

private theorem bytesExtract {w : Nat} {s : Span} (wire : BytesSpec w c s n)
    (f : c.Replacement n d) : s.extract d.bytes = s.extract c.bytes :=
  f.extract_eq (bytesSpec_span_valid wire) (by simp [wire.2.1]) (by simp [wire.2.2])

private theorem enclosedExtract {w : Nat} {s : Span} {first last : Cursor}
    (wire : BytesSpec w first s last) (f : c.Replacement n d)
    (bytes : first.bytes = c.bytes) (lower : c.position ≤ first.position)
    (upper : last.position ≤ n.position) : s.extract d.bytes = s.extract c.bytes := by
  have valid := bytesSpec_span_valid wire
  rw [bytes] at valid
  exact f.extract_eq valid (by simpa [wire.2.1]) (by simpa [wire.2.2])

private theorem varExtract {s : Span} (wire : VarBytesSpec c s n)
    (f : c.Replacement n d) : s.extract d.bytes = s.extract c.bytes := by
  obtain ⟨_, _, count, bytes⟩ := wire
  obtain ⟨_, bf⟩ := f.split count.consumes.advances bytes.1.advances.position_le
  have eq := bytesExtract bytes bf
  simpa only [count.consumes.bytes_eq] using eq

theorem SignatureSpec.materialize_replace_source (s : SignatureSpec c r n)
    (f : c.Replacement n d) : r.materialize d.bytes = r.materialize c.bytes := by
  obtain ⟨_, info, sig⟩ := s
  obtain ⟨fi, fs⟩ := f.split info.advances sig.1.advances.position_le
  have i := varExtract info fi
  have x := bytesExtract sig fs
  simp only [info.advances.2.1] at x
  simp only [Signature.materialize, i, x]

private theorem stepsMaterialize {α β} {R : Cursor → α → Cursor → Prop} {k count : Nat}
    {xs : List α} (s : Steps R count c xs n) (bound : ElementMinimum k R)
    (mat : ByteArray → α → β)
    (locality : ∀ {c n d x}, R c x n → c.Replacement n d → mat d.bytes x = mat c.bytes x)
    (f : c.Replacement n d) :
    xs.map (mat d.bytes) = xs.map (mat c.bytes) := by
  apply List.map_congr_left
  intro x mem
  obtain ⟨first, last, wire, bytes, _, lower, upper⟩ := steps_member_range bound s x mem
  have fit := Nat.le_trans upper f.fits
  have startFit := Nat.le_trans (bound wire).position_le fit
  let repl := {d with position := first.position}
  have localFrame : first.Replacement last repl := by
    refine ⟨⟨startFit, f.valid.2⟩, rfl, fit, ?_⟩
    change (⟨first.position, last.position⟩ : Span).Agrees first.bytes d.bytes
    rw [bytes]
    exact f.agrees.subspan ⟨lower, upper⟩
  simpa only [repl, bytes] using locality wire localFrame

namespace Sapling
open Zcash.Pools.Sapling.WireV5

private theorem spendMaterialize {v : Spend.View} (_s : Spend.ViewWireSpec c v n)
    (_f : c.Replacement n d) : v.materialize d.bytes = v.materialize c.bytes := by
  rfl

private theorem outputMaterialize {v : Output.View} (s : Output.ViewWireSpec c v n)
    (f : c.Replacement n d) : v.materialize d.bytes = v.materialize c.bytes := by
  obtain ⟨_, _, _, _, _, _, cv, cmu, ep, enc, out⟩ := s
  obtain ⟨_, cv, _⟩ := cv
  obtain ⟨_, cmu, _⟩ := cmu
  obtain ⟨_, ep, _⟩ := ep
  have pre := (cv.1.trans cmu.1).trans ep.1
  have ef := enclosedExtract enc f pre.bytes_eq pre.advances.position_le out.1.advances.position_le
  have full := pre.trans enc.1
  have ofr := enclosedExtract out f full.bytes_eq full.advances.position_le (Nat.le_refl _)
  simp only [Output.View.materialize, ef, ofr]

theorem EffectsSpec.replace_source {e : Effects} (s : EffectsSpec c e n)
    (f : c.Replacement n d) : EffectsSpec d e {d with position := n.position} := by
  obtain ⟨_, spends, outputs⟩ := s
  obtain ⟨sf, ofr⟩ := f.split (spends.advances Spend.elementMinimum)
    (outputs.advances Output.elementMinimum).position_le
  exact ⟨_, spends.replace_source Spend.elementMinimum Spend.ViewWireSpec.replace_source sf,
    outputs.replace_source Output.elementMinimum Output.ViewWireSpec.replace_source ofr⟩

theorem AnchorSpec.advances {k : Nat} {anchor : Option Span}
    (s : AnchorSpec k c anchor n) (valid : c.Valid) : c.AdvancesAtLeast n 0 := by
  by_cases h : k = 0
  · simp only [AnchorSpec, h, ↓reduceIte] at s
    rcases s with ⟨_, rfl⟩
    exact ⟨valid, rfl, rfl, by simp, valid.1⟩
  · simp only [AnchorSpec, h, ↓reduceIte] at s
    obtain ⟨_, _, wire⟩ := s
    have a := wire.1.advances
    exact ⟨a.1, a.2.1, a.2.2.1, by have := a.position_le; omega, a.2.2.2.2⟩

theorem AnchorSpec.replace_source {k : Nat} {anchor : Option Span}
    (s : AnchorSpec k c anchor n) (f : c.Replacement n d) :
    AnchorSpec k d anchor {d with position := n.position} := by
  by_cases h : k = 0
  · simp only [AnchorSpec, h, ↓reduceIte] at s ⊢
    obtain ⟨ha, rfl⟩ := s
    have eq := f.start_eq
    exact ⟨ha, by cases d; simp_all⟩
  · simp only [AnchorSpec, h, ↓reduceIte] at s ⊢
    obtain ⟨_, ha, wire⟩ := s
    exact ⟨_, ha, wire.replace_source f⟩

theorem AuthSpec.replace_source {spends outputs : Nat} {a : Auth Span}
    (s : AuthSpec spends outputs c a n) (valid : c.Valid) (f : c.Replacement n d) :
    AuthSpec spends outputs d a {d with position := n.position} := by
  obtain ⟨p, q, r, t, anchor, proofs, sigs, out, binding⟩ := s
  have ap := anchor.advances valid
  have pp := stepsAdvance proofs (bytesMin 192) (ap.nextValid valid)
  have sp := stepsAdvance sigs recordMin (pp.nextValid (ap.nextValid valid))
  have op := stepsAdvance out (bytesMin 192) (sp.nextValid (pp.nextValid (ap.nextValid valid)))
  have bp := binding.advances
  obtain ⟨af, f⟩ := f.split ap (Nat.le_trans pp.position_le (Nat.le_trans sp.position_le
    (Nat.le_trans op.position_le bp.position_le)))
  obtain ⟨pf, f⟩ := f.split pp (Nat.le_trans sp.position_le (Nat.le_trans op.position_le bp.position_le))
  obtain ⟨sf, f⟩ := f.split sp (Nat.le_trans op.position_le bp.position_le)
  obtain ⟨ofr, bf⟩ := f.split op bp.position_le
  exact ⟨_, _, _, _, anchor.replace_source af,
    proofs.replace_source (bytesMin 192) BytesSpec.replace_source pf,
    sigs.replace_source recordMin RecordSpec.replace_source sf,
    out.replace_source (bytesMin 192) BytesSpec.replace_source ofr, binding.replace_source bf⟩

theorem EffectsSpec.materialize_replace_source {e : Effects} (s : EffectsSpec c e n)
    (f : c.Replacement n d) :
    e.spends.map (Spend.View.materialize d.bytes) = e.spends.map (Spend.View.materialize c.bytes) ∧
    e.outputs.map (Output.View.materialize d.bytes) = e.outputs.map (Output.View.materialize c.bytes) := by
  obtain ⟨_, spends, outputs⟩ := s
  obtain ⟨sf, ofr⟩ := f.split (spends.advances Spend.elementMinimum)
    (outputs.advances Output.elementMinimum).position_le
  have x := spends.materialize_replace_source Spend.elementMinimum Spend.View.materialize spendMaterialize sf
  have y := outputs.materialize_replace_source Output.elementMinimum Output.View.materialize outputMaterialize ofr
  simp only [(spends.advances Spend.elementMinimum).2.1] at y
  exact ⟨x, y⟩

private theorem anchorMaterialize {k : Nat} {anchor : Option Span}
    (s : AnchorSpec k c anchor n) (f : c.Replacement n d) :
    anchor.map (·.extract d.bytes) = anchor.map (·.extract c.bytes) := by
  by_cases h : k = 0
  · simp only [AnchorSpec, h, ↓reduceIte] at s
    simp [s.1]
  · simp only [AnchorSpec, h, ↓reduceIte] at s
    obtain ⟨_, ha, wire⟩ := s
    simp [ha, bytesExtract wire f]

theorem AuthSpec.valid {spends outputs : Nat} {a : Auth Span}
    (s : AuthSpec spends outputs c a n) : c.Valid := by
  obtain ⟨p, q, r, t, anchor, proofs, sigs, out, binding⟩ := s
  have v := binding.advances.1
  have v := stepsValid out (bytesMin 192) v
  have v := stepsValid sigs recordMin v
  have v := stepsValid proofs (bytesMin 192) v
  by_cases h : spends = 0
  · simp only [AnchorSpec, h, ↓reduceIte] at anchor
    simpa [anchor.2] using v
  · simp only [AnchorSpec, h, ↓reduceIte] at anchor
    obtain ⟨_, _, wire⟩ := anchor
    exact wire.1.1

theorem AuthSpec.materialize_replace_source {spends outputs : Nat} {a : Auth Span}
    (s : AuthSpec spends outputs c a n) (valid : c.Valid) (f : c.Replacement n d) :
    a.materialize d.bytes = a.materialize c.bytes := by
  obtain ⟨p, q, r, t, anchor, proofs, sigs, out, binding⟩ := s
  have ap := anchor.advances valid
  have pp := stepsAdvance proofs (bytesMin 192) (ap.nextValid valid)
  have sp := stepsAdvance sigs recordMin (pp.nextValid (ap.nextValid valid))
  have op := stepsAdvance out (bytesMin 192) (sp.nextValid (pp.nextValid (ap.nextValid valid)))
  have bp := binding.advances
  obtain ⟨af, f⟩ := f.split ap (Nat.le_trans pp.position_le (Nat.le_trans sp.position_le
    (Nat.le_trans op.position_le bp.position_le)))
  obtain ⟨pf, f⟩ := f.split pp (Nat.le_trans sp.position_le (Nat.le_trans op.position_le bp.position_le))
  obtain ⟨sf, f⟩ := f.split sp (Nat.le_trans op.position_le bp.position_le)
  obtain ⟨ofr, bf⟩ := f.split op bp.position_le
  have x := anchorMaterialize anchor af
  have y := stepsMaterialize proofs (bytesMin 192) (fun b s => s.extract b) (fun w f => bytesExtract w f) pf
  have z := stepsMaterialize sigs recordMin Signature.materialize (fun w f => w.1.materialize_replace_source f) sf
  have u := stepsMaterialize out (bytesMin 192) (fun b s => s.extract b) (fun w f => bytesExtract w f) ofr
  have v := binding.1.materialize_replace_source bf
  simp only [ap.2.1, pp.2.1, sp.2.1, op.2.1] at y z u v
  simp only [Auth.materialize, x, y, z, u, v]

theorem BodySpec.replace_source {e a e' a' : Cursor} {v : View}
    (s : BodySpec e a v)
    (he : e.Replacement {e with position := e.limit} e')
    (ha : a.Replacement {a with position := a.limit} a')
    (le : e'.limit = e.limit) (la : a'.limit = a.limit) :
    BodySpec e' a' v ∧ v.materialize e'.bytes a'.bytes = v.materialize e.bytes a.bytes := by
  obtain ⟨eff, present, auth⟩ := s
  have ee := eff.replace_source he
  have aa := auth.replace_source auth.valid ha
  have em := eff.materialize_replace_source he
  have am := auth.materialize_replace_source auth.valid ha
  constructor
  · exact ⟨by simpa [Exact, le] using ee, present, by simpa [Exact, la] using aa⟩
  · simp only [View.materialize, em.1, em.2, am]

end Sapling

namespace Protocol
open Zcash.Pools.Orchard.WireV5
open Zcash.Encoding.Words

private theorem hashAdvance {c n : Cursor} {h : Zcash.Types.Hash32}
    (s : Hash32WireSpec c h n) : c.AdvancesAtLeast n 32 := by
  obtain ⟨_, wire, _⟩ := s
  exact wire.1.advances

theorem Action.ViewWireSpec.replace_source {v : Action.View}
    (s : Action.ViewWireSpec c v n) (f : c.Replacement n d) :
    Action.ViewWireSpec d v {d with position := n.position} := by
  obtain ⟨first, last, _, _, _, _, _, _, cv, nf, rk, cm, ep, enc, out⟩ := s
  have o := out.1.advances.position_le
  have e := Nat.le_trans enc.1.advances.position_le o
  have p := Nat.le_trans (hashAdvance ep).position_le e
  have m := Nat.le_trans (hashAdvance cm).position_le p
  have k := Nat.le_trans (hashAdvance rk).position_le m
  have z := Nat.le_trans (hashAdvance nf).position_le k
  obtain ⟨fc, f⟩ := f.split (hashAdvance cv) z
  obtain ⟨fn, f⟩ := f.split (hashAdvance nf) k
  obtain ⟨fr, f⟩ := f.split (hashAdvance rk) m
  obtain ⟨fm, f⟩ := f.split (hashAdvance cm) p
  obtain ⟨fp, f⟩ := f.split (hashAdvance ep) e
  obtain ⟨fe, fo⟩ := f.split enc.1.advances o
  exact ⟨first.trans fc.start_eq.symm, last, _, _, _, _, _, _,
    cv.replace_source fc, nf.replace_source fn, rk.replace_source fr, cm.replace_source fm,
    ep.replace_source fp, enc.replace_source fe, out.replace_source fo⟩

private theorem actionMaterialize {v : Action.View} (s : Action.ViewWireSpec c v n)
    (f : c.Replacement n d) : v.materialize d.bytes = v.materialize c.bytes := by
  obtain ⟨_, _, _, _, _, _, _, _, cv, nf, rk, cm, ep, enc, out⟩ := s
  obtain ⟨_, cv, _⟩ := cv
  obtain ⟨_, nf, _⟩ := nf
  obtain ⟨_, rk, _⟩ := rk
  obtain ⟨_, cm, _⟩ := cm
  obtain ⟨_, ep, _⟩ := ep
  have pre := ((((cv.1.trans nf.1).trans rk.1).trans cm.1).trans ep.1)
  have ef := enclosedExtract enc f pre.bytes_eq pre.advances.position_le out.1.advances.position_le
  have full := pre.trans enc.1
  have ofr := enclosedExtract out f full.bytes_eq full.advances.position_le (Nat.le_refl _)
  simp only [Action.View.materialize, ef, ofr]

theorem FlagsSpec.advances {count : Nat} {flags : Option UInt8}
    (s : FlagsSpec count c flags n) (valid : c.Valid) : c.AdvancesAtLeast n 0 := by
  by_cases h : count = 0
  · simp only [FlagsSpec, h, ↓reduceIte] at s
    rcases s with ⟨_, rfl⟩
    exact ⟨valid, rfl, rfl, by simp, valid.1⟩
  · simp only [FlagsSpec, h, ↓reduceIte] at s
    obtain ⟨_, _, wire⟩ := s
    have a := wire.1.advances
    exact ⟨a.1, a.2.1, a.2.2.1, by have := a.position_le; omega, a.2.2.2.2⟩

theorem FlagsSpec.replace_source {count : Nat} {flags : Option UInt8}
    (s : FlagsSpec count c flags n) (f : c.Replacement n d) :
    FlagsSpec count d flags {d with position := n.position} := by
  by_cases h : count = 0
  · simp only [FlagsSpec, h, ↓reduceIte] at s ⊢
    obtain ⟨ha, rfl⟩ := s
    have eq := f.start_eq
    exact ⟨ha, by cases d; simp_all⟩
  · simp only [FlagsSpec, h, ↓reduceIte] at s ⊢
    obtain ⟨_, ha, wire⟩ := s
    exact ⟨_, ha, wire.replace_source f⟩

theorem EffectsSpec.replace_source {e : Effects} (s : EffectsSpec c e n)
    (f : c.Replacement n d) : EffectsSpec d e {d with position := n.position} := by
  obtain ⟨_, actions, flags⟩ := s
  have ap := actions.advances Action.elementMinimum
  obtain ⟨af, ff⟩ := f.split ap (flags.advances (ap.nextValid ap.1)).position_le
  exact ⟨_, actions.replace_source Action.elementMinimum Action.ViewWireSpec.replace_source af,
    flags.replace_source ff⟩

theorem AuthSpec.replace_source {count : Nat} {a : Auth Span}
    (s : AuthSpec count c a n) (f : c.Replacement n d) :
    AuthSpec count d a {d with position := n.position} := by
  obtain ⟨p, q, t, anchor, proof, sigs, binding⟩ := s
  have ap := anchor.1.advances
  have pp := proof.advances
  have sp := stepsAdvance sigs recordMin (pp.nextValid (ap.nextValid ap.1))
  have bp := binding.advances
  obtain ⟨af, f⟩ := f.split ap (Nat.le_trans pp.position_le (Nat.le_trans sp.position_le bp.position_le))
  obtain ⟨pf, f⟩ := f.split pp (Nat.le_trans sp.position_le bp.position_le)
  obtain ⟨sf, bf⟩ := f.split sp bp.position_le
  exact ⟨_, _, _, anchor.replace_source af, proof.replace_source pf,
    sigs.replace_source recordMin RecordSpec.replace_source sf, binding.replace_source bf⟩

theorem EffectsSpec.materialize_replace_source {e : Effects} (s : EffectsSpec c e n)
    (f : c.Replacement n d) :
    e.actions.map (Action.View.materialize d.bytes) = e.actions.map (Action.View.materialize c.bytes) := by
  obtain ⟨_, actions, flags⟩ := s
  have ap := actions.advances Action.elementMinimum
  obtain ⟨af, _⟩ := f.split ap (flags.advances (ap.nextValid ap.1)).position_le
  exact actions.materialize_replace_source Action.elementMinimum Action.View.materialize actionMaterialize af

theorem AuthSpec.materialize_replace_source {count : Nat} {a : Auth Span}
    (s : AuthSpec count c a n) (f : c.Replacement n d) :
    a.materialize d.bytes = a.materialize c.bytes := by
  obtain ⟨p, q, t, anchor, proof, sigs, binding⟩ := s
  have ap := anchor.1.advances
  have pp := proof.advances
  have sp := stepsAdvance sigs recordMin (pp.nextValid (ap.nextValid ap.1))
  have bp := binding.advances
  obtain ⟨af, f⟩ := f.split ap (Nat.le_trans pp.position_le (Nat.le_trans sp.position_le bp.position_le))
  obtain ⟨pf, f⟩ := f.split pp (Nat.le_trans sp.position_le bp.position_le)
  obtain ⟨sf, bf⟩ := f.split sp bp.position_le
  have x := bytesExtract anchor af
  have y := varExtract proof pf
  have z := stepsMaterialize sigs recordMin Signature.materialize (fun w f => w.1.materialize_replace_source f) sf
  have v := binding.1.materialize_replace_source bf
  simp only [ap.2.1, pp.2.1, sp.2.1] at y z v
  simp only [Auth.materialize, x, y, z, v]

theorem BodySpec.replace_source {pool : Pool} {e a e' a' : Cursor} {v : View}
    (s : BodySpec pool e a v)
    (he : e.Replacement {e with position := e.limit} e')
    (ha : a.Replacement {a with position := a.limit} a')
    (le : e'.limit = e.limit) (la : a'.limit = a.limit) :
    BodySpec pool e' a' v ∧ v.materialize e'.bytes a'.bytes = v.materialize e.bytes a.bytes := by
  obtain ⟨eff, present, auth, size⟩ := s
  have ee := eff.replace_source he
  have aa := auth.replace_source ha
  have em := eff.materialize_replace_source he
  have am := auth.materialize_replace_source ha
  constructor
  · exact ⟨by simpa [Exact, le] using ee, present, by simpa [Exact, la] using aa, size⟩
  · simp only [View.materialize, em, am]

end Protocol
end Zcash.Transaction.V7.Shielded
