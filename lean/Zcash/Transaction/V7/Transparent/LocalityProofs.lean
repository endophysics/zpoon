module

public import Zcash.Transaction.V7.Transparent.ReaderProofs
public import Zcash.Transaction.Transparent.Wire.LocalityProofs

@[expose] public section

namespace Zcash.Transaction.V7.Transparent
open Zcash.Encoding.Fields Zcash.Encoding.Words

variable {c n d : Cursor}

theorem InputSpec.replace_source {v : InputView} (s : InputSpec c v n)
    (f : c.Replacement n d) : InputSpec d v {d with position := n.position} := by
  obtain ⟨start,a,b,h,i,q⟩ := s
  obtain ⟨_,hw,_⟩ := h
  obtain ⟨_,iw,_⟩ := i
  obtain ⟨_,qw,_⟩ := q
  have qo := qw.1.advances.position_le
  have io := Nat.le_trans iw.1.advances.position_le qo
  obtain ⟨hf,f⟩ := f.split hw.1.advances io
  obtain ⟨if',qf⟩ := f.split iw.1.advances qo
  exact ⟨start.trans hf.start_eq.symm, _, _, ⟨_, hw.replace_source hf, by assumption⟩,
    ⟨_, iw.replace_source if', by assumption⟩, ⟨_, qw.replace_source qf, by assumption⟩⟩

theorem PQSpec.replace_source {v : PQView} (s : PQSpec c v n)
    (f : c.Replacement n d) : PQSpec d v {d with position := n.position} := by
  obtain ⟨start,a,b,k,h,i,j,q⟩ := s
  obtain ⟨_,qw,_⟩ := q
  have qo := qw.1.advances.position_le
  have jo := Nat.le_trans j.1.advances.position_le qo
  have io := Nat.le_trans i.1.advances.position_le jo
  obtain ⟨hf,f⟩ := f.split h.1.advances io
  obtain ⟨if',f⟩ := f.split i.1.advances jo
  obtain ⟨jf,qf⟩ := f.split j.1.advances qo
  exact ⟨start.trans hf.start_eq.symm, _, _, _, h.replace_source hf,
    i.replace_source if', j.replace_source jf, ⟨_,qw.replace_source qf,by assumption⟩⟩

theorem RawRecordSpec.advances {r : AuthView} (s : RawRecordSpec c r n) :
    c.AdvancesAtLeast n 0 := by
  obtain ⟨a,i,x⟩ := s
  have p := i.advances
  have q := x.advances
  exact ⟨p.1,q.2.1.trans p.2.1,q.2.2.1.trans p.2.2.1,
    by simpa using Nat.le_trans p.position_le q.position_le,
    by rw [← p.2.2.1]; exact q.2.2.2.2⟩

theorem RawRecordSpec.replace_source {r : AuthView} (s : RawRecordSpec c r n)
    (f : c.Replacement n d) : RawRecordSpec d r {d with position := n.position} := by
  obtain ⟨a,i,x⟩ := s
  obtain ⟨fi,fx⟩ := f.split i.advances x.advances.position_le
  exact ⟨_,i.replace_source fi,x.replace_source fx⟩

theorem RawRecordSpec.first_byte_replace {r : AuthView} (s : RawRecordSpec c r n)
    (f : c.Replacement n d) (positive : 0 < r.info.length) :
    r.variant d.bytes = r.variant c.bytes := by
  obtain ⟨_,⟨_,_,count,info⟩,script⟩ := s
  have pre := count.consumes.advances
  have bound := info.1.advances.position_le
  have endBound := script.advances.position_le
  have h := f.agrees r.info.start (by rw [info.2.1]; exact pre.position_le) (by
    have pos := info.1.position_eq
    have width := info.2.2
    simp only [Span.length] at positive
    change r.info.start < n.position
    omega)
  exact h.symm

theorem RecordSpec.replace_source {r : AuthView} (s : RecordSpec c r n)
    (f : c.Replacement n d) : RecordSpec d r {d with position := n.position} := by
  refine ⟨s.1.replace_source f, s.2.1, ?_⟩
  rw [s.1.first_byte_replace f s.2.1]
  exact s.2.2

private theorem varExtract {s : Span} (wire : VarBytesSpec c s n)
    (f : c.Replacement n d) : s.extract d.bytes = s.extract c.bytes := by
  obtain ⟨_,_,count,bytes⟩ := wire
  obtain ⟨_,bf⟩ := f.split count.consumes.advances bytes.1.advances.position_le
  have eq := bf.extract_eq (bytesSpec_span_valid bytes) (by simp [bytes.2.1]) (by simp [bytes.2.2])
  simpa only [count.consumes.bytes_eq] using eq

theorem RawRecordSpec.materialize_replace_source {r : AuthView} (s : RawRecordSpec c r n)
    (f : c.Replacement n d) : r.materialize d.bytes = r.materialize c.bytes := by
  obtain ⟨_,i,x⟩ := s
  obtain ⟨fi,fx⟩ := f.split i.advances x.advances.position_le
  have a := varExtract i fi
  have b := varExtract x fx
  simp only [i.advances.2.1] at b
  simp [Record.materialize, a, b]

private theorem stepsAdvance {α} {R : Cursor → α → Cursor → Prop} {k count : Nat}
    {c n : Cursor} {xs : List α} (s : Steps R count c xs n)
    (bound : ElementMinimum k R) (valid : c.Valid) : c.AdvancesAtLeast n 0 := by
  obtain ⟨bytes,limit,order⟩ := steps_preserve_view bound s
  exact ⟨valid,bytes,limit,by simpa using order,steps_endpoint_within bound s valid⟩

private theorem stepsMaterialize {α β} {R : Cursor → α → Cursor → Prop} {k count : Nat}
    {xs : List α} (s : Steps R count c xs n) (bound : ElementMinimum k R)
    (mat : ByteArray → α → β)
    (locality : ∀ {c n d x}, R c x n → c.Replacement n d → mat d.bytes x = mat c.bytes x)
    (f : c.Replacement n d) : xs.map (mat d.bytes) = xs.map (mat c.bytes) := by
  apply List.map_congr_left
  intro x mem
  obtain ⟨first,last,wire,bytes,_,lower,upper⟩ := steps_member_range bound s x mem
  have fit := Nat.le_trans upper f.fits
  have startFit := Nat.le_trans (bound wire).position_le fit
  let repl := {d with position := first.position}
  have localFrame : first.Replacement last repl := by
    refine ⟨⟨startFit,f.valid.2⟩,rfl,fit,?_⟩
    change (⟨first.position,last.position⟩ : Span).Agrees first.bytes d.bytes
    rw [bytes]
    exact f.agrees.subspan ⟨lower,upper⟩
  simpa only [repl,bytes] using locality wire localFrame

theorem LockSpec.advances {count : Nat} {lock : Option UInt32}
    (s : LockSpec count c lock n) (valid : c.Valid) : c.AdvancesAtLeast n 0 := by
  by_cases h : count = 0
  · simp only [LockSpec,h,↓reduceIte] at s
    obtain ⟨_,rfl⟩ := s
    exact ⟨valid,rfl,rfl,by simp,valid.1⟩
  · simp only [LockSpec,h,↓reduceIte] at s
    obtain ⟨_,_,_,wire,_⟩ := s
    have a := wire.1.advances
    exact ⟨a.1,a.2.1,a.2.2.1,by have := a.position_le; omega,a.2.2.2.2⟩

theorem LockSpec.replace_source {count : Nat} {lock : Option UInt32}
    (s : LockSpec count c lock n) (f : c.Replacement n d) :
    LockSpec count d lock {d with position := n.position} := by
  by_cases h : count = 0
  · simp only [LockSpec,h,↓reduceIte] at s ⊢
    obtain ⟨hl,rfl⟩ := s
    have eq := f.start_eq
    exact ⟨hl, by cases d; simp_all⟩
  · simp only [LockSpec,h,↓reduceIte] at s ⊢
    obtain ⟨t,hl,wire⟩ := s
    exact ⟨t,hl,wire.replace_source f⟩

theorem EffectsSpec.replace_source {e : Effects} (s : EffectsSpec c e n)
    (f : c.Replacement n d) : EffectsSpec d e {d with position := n.position} := by
  obtain ⟨a,b,k,z,i,o,pi,po,l⟩ := s
  have ia := i.advances inputMinimum
  have oa := o.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum
  have pa := pi.advances inputMinimum
  have qa := po.advances pqMinimum
  have la := l.advances (qa.nextValid (pa.nextValid (oa.nextValid (ia.nextValid ia.1))))
  obtain ⟨fi,f⟩ := f.split ia (Nat.le_trans oa.position_le (Nat.le_trans pa.position_le (Nat.le_trans qa.position_le la.position_le)))
  obtain ⟨fo,f⟩ := f.split oa (Nat.le_trans pa.position_le (Nat.le_trans qa.position_le la.position_le))
  obtain ⟨fp,f⟩ := f.split pa (Nat.le_trans qa.position_le la.position_le)
  obtain ⟨fq,fl⟩ := f.split qa la.position_le
  exact ⟨_,_,_,_, i.replace_source inputMinimum InputSpec.replace_source fi,
    o.replace_source Zcash.Transaction.Transparent.Wire.outputWireMinimum
      Zcash.Transaction.Transparent.Wire.OutputWireSpec.replace_source fo,
    pi.replace_source inputMinimum InputSpec.replace_source fp,
    po.replace_source pqMinimum PQSpec.replace_source fq, l.replace_source fl⟩

theorem EffectsSpec.materialize_replace_source {e : Effects} (s : EffectsSpec c e n)
    (f : c.Replacement n d) :
    e.outputs.map (fun x => x.materialize d.bytes) =
      e.outputs.map (fun x => x.materialize c.bytes) := by
  obtain ⟨a,b,k,z,i,o,pi,po,l⟩ := s
  have ia := i.advances inputMinimum
  have oa := o.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum
  have pa := pi.advances inputMinimum
  have qa := po.advances pqMinimum
  have la := l.advances (qa.nextValid (pa.nextValid (oa.nextValid (ia.nextValid ia.1))))
  obtain ⟨_,f⟩ := f.split ia (Nat.le_trans oa.position_le (Nat.le_trans pa.position_le (Nat.le_trans qa.position_le la.position_le)))
  obtain ⟨fo,_⟩ := f.split oa (Nat.le_trans pa.position_le (Nat.le_trans qa.position_le la.position_le))
  have eq := o.materialize_replace_source Zcash.Transaction.Transparent.Wire.outputWireMinimum
    (fun b x => x.materialize b) (fun w f => Zcash.Transaction.Transparent.Wire.OutputWireSpec.materialize_replace_source w f) fo
  simpa only [ia.2.1] using eq

theorem AuthSpec.replace_source {legacy pq : Nat} {a : Auth Span}
    (s : AuthSpec legacy pq c a n) (valid : c.Valid) (f : c.Replacement n d) :
    AuthSpec legacy pq d a {d with position := n.position} := by
  obtain ⟨p,x,y⟩ := s
  have xa := stepsAdvance x recordMinimum valid
  have ya := stepsAdvance y recordMinimum (xa.nextValid valid)
  obtain ⟨fx,fy⟩ := f.split xa ya.position_le
  exact ⟨_,x.replace_source recordMinimum RecordSpec.replace_source fx,
    y.replace_source recordMinimum RecordSpec.replace_source fy⟩

theorem AuthSpec.materialize_replace_source {legacy pq : Nat} {a : Auth Span}
    (s : AuthSpec legacy pq c a n) (valid : c.Valid) (f : c.Replacement n d) :
    a.materialize d.bytes = a.materialize c.bytes := by
  obtain ⟨p,x,y⟩ := s
  have xa := stepsAdvance x recordMinimum valid
  have ya := stepsAdvance y recordMinimum (xa.nextValid valid)
  obtain ⟨fx,fy⟩ := f.split xa ya.position_le
  have ex := stepsMaterialize x recordMinimum Record.materialize (fun w f => w.1.materialize_replace_source f) fx
  have ey := stepsMaterialize y recordMinimum Record.materialize (fun w f => w.1.materialize_replace_source f) fy
  simp only [xa.2.1] at ey
  simp [Auth.materialize,ex,ey]

theorem AuthSpec.valid_of_nonzero {legacy pq : Nat} {a : Auth Span}
    (s : AuthSpec legacy pq c a n) (nonzero : legacy + pq ≠ 0) : c.Valid := by
  cases a
  obtain ⟨mid,x,y⟩ := s
  cases x with
  | nil =>
    cases y with
    | nil => simp at nonzero
    | cons first _ => exact (recordMinimum first).1
  | cons first _ => exact (recordMinimum first).1

/-- Authorization presence is unchanged; present payloads agree only on their
own original interval. -/
inductive AuthReplacement : Option Cursor → Option Cursor → Prop where
  | none : AuthReplacement none none
  | some {a a' : Cursor}
      (frame : a.Replacement {a with position := a.limit} a')
      (limit : a'.limit = a.limit) : AuthReplacement (some a) (some a')

theorem PairSpec.replace_source {legacy pq : Nat} {a a' : Option Cursor}
    {x : Option (Auth Span)} (s : PairSpec legacy pq a x)
    (f : AuthReplacement a a') :
    PairSpec legacy pq a' x ∧
      x.map (Auth.materialize (a'.elim .empty Cursor.bytes)) =
        x.map (Auth.materialize (a.elim .empty Cursor.bytes)) := by
  cases f with
  | none => exact ⟨s,rfl⟩
  | @some a a' frame limit =>
    by_cases h : legacy + pq = 0
    · simp [PairSpec,h] at s
    · simp only [PairSpec,h,↓reduceIte,Option.some.injEq] at s ⊢
      obtain ⟨c,v,rfl,rfl,wire⟩ := s
      have valid := wire.valid_of_nonzero h
      have transported := wire.replace_source valid frame
      have materialized := wire.materialize_replace_source valid frame
      constructor
      · exact ⟨a',v,rfl,rfl,by simpa [Exact,limit] using transported⟩
      · simpa using materialized

/-- Both payloads may change outside their own intervals independently.
No equality of the surrounding buffers is required. -/
theorem BodySpec.replace_source {e e' : Cursor} {a a' : Option Cursor} {v : View}
    (s : BodySpec e a v)
    (effectFrame : e.Replacement {e with position := e.limit} e')
    (effectLimit : e'.limit = e.limit) (authFrame : AuthReplacement a a') :
    BodySpec e' a' v ∧
      v.materialize e'.bytes (a'.elim .empty Cursor.bytes) =
        v.materialize e.bytes (a.elim .empty Cursor.bytes) := by
  obtain ⟨eff,present,auth⟩ := s
  have ee := eff.replace_source effectFrame
  have em := eff.materialize_replace_source effectFrame
  obtain ⟨aa,am⟩ := auth.replace_source authFrame
  constructor
  · exact ⟨by simpa [Exact,effectLimit] using ee,present,aa⟩
  · simp only [View.materialize,em,am]

/-- Successful bounded decoding is local to both original framed intervals,
including the materialized opaque fields. -/
theorem decode_replace_source {cap : Nat} {e e' : Cursor} {a a' : Option Cursor} {v : View}
    (decoded : decode cap e a = .ok v)
    (effectFrame : e.Replacement {e with position := e.limit} e')
    (effectLimit : e'.limit = e.limit) (authFrame : AuthReplacement a a') :
    decode cap e' a' = .ok v ∧
      v.materialize e'.bytes (a'.elim .empty Cursor.bytes) =
        v.materialize e.bytes (a.elim .empty Cursor.bytes) := by
  obtain ⟨body,budget⟩ := (decode_iff cap e a v).mp decoded
  obtain ⟨body',same⟩ := body.replace_source effectFrame effectLimit authFrame
  exact ⟨(decode_iff cap e' a' v).mpr ⟨body',budget⟩,same⟩

end Zcash.Transaction.V7.Transparent
