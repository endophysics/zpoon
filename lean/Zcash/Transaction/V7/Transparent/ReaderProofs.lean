module

public import Zcash.Transaction.V7.Transparent.Exec
public import Zcash.Transaction.V7.Shielded.ReaderProofs
public import Zcash.Transaction.Transparent.Wire.Proofs

@[expose] public section

namespace Zcash.Transaction.V7.Transparent
open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types
open Zcash.Transaction.V7.Shielded.Laws
open Zcash.Transaction.V7.Shielded (Reader)

theorem readInput_iff (c : Cursor) (v : InputView) (n : Cursor) :
    readInput c = .ok (v,n) ↔ InputSpec c v n := by
  rcases v with ⟨start, ⟨⟨hash, index⟩, sequence⟩⟩
  simp only [readInput, bind_ok, Prod.exists, pure_ok, Prod.mk.injEq, Located.mk.injEq,
    Input.mk.injEq, OutPoint.mk.injEq, readHash32_iff, readUInt32_iff, InputSpec]
  constructor
  · rintro ⟨_, a, h, _, b, i, _, _, s, ⟨rfl,⟨rfl,rfl⟩,rfl⟩, rfl⟩
    exact ⟨rfl,a,b,h,i,s⟩
  · rintro ⟨rfl,a,b,h,i,s⟩
    exact ⟨_,a,h,_,b,i,_,n,s,⟨rfl,⟨rfl,rfl⟩,rfl⟩,rfl⟩

theorem readPQ_iff (c : Cursor) (v : PQView) (n : Cursor) :
    readPQ c = .ok (v,n) ↔ PQSpec c v n := by
  rcases v with ⟨start, ⟨value, format, scheme, commitment⟩⟩
  simp only [readPQ, bind_ok, Prod.exists, pure_ok, Prod.mk.injEq, Located.mk.injEq,
    PQOutput.mk.injEq, readI64_iff, readLE_iff, readHash32_iff, PQSpec]
  constructor
  · rintro ⟨_, a, h, f, b, hf, g, d, hg, _, _, hh, ⟨rfl,rfl,rfl,rfl,rfl⟩, rfl⟩
    have sf := LESpec_value_range hf
    have sg := LESpec_value_range hg
    exact ⟨rfl,a,b,d,h,by simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt sf] using hf,
      by simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt sg] using hg,hh⟩
  · rintro ⟨rfl,a,b,d,h,hf,hg,hh⟩
    exact ⟨_,a,h,format.toNat,b,hf,scheme.toNat,d,hg,_,n,hh,by simp,rfl⟩

theorem readRawRecord_iff (c : Cursor) (r : AuthView) (n : Cursor) :
    readRawRecord c = .ok (r,n) ↔ RawRecordSpec c r n := by
  cases r
  simp only [readRawRecord, bind_ok, Prod.exists, pure_ok, Prod.mk.injEq, Record.mk.injEq,
    readVarBytes_iff, RawRecordSpec]
  constructor
  · rintro ⟨_,a,h,_,_,s,⟨rfl,rfl⟩,rfl⟩; exact ⟨a,h,s⟩
  · rintro ⟨a,h,s⟩; exact ⟨_,a,h,_,n,s,⟨rfl,rfl⟩,rfl⟩

theorem readRecord_iff (c : Cursor) (r : AuthView) (n : Cursor) :
    readRecord c = .ok (r,n) ↔ RecordSpec c r n := by
  simp only [readRecord, bind_ok, Prod.exists, guard_ok, Except.ok.injEq, Prod.mk.injEq,
    readRawRecord_iff, RecordSpec]
  constructor
  · rintro ⟨_,_,h,m,rfl,rfl⟩; exact ⟨h,m⟩
  · exact fun h => ⟨_,_,h.1,h.2,rfl,rfl⟩

theorem inputMinimum : ElementMinimum 40 InputSpec := by
  rintro c v n ⟨_,a,b,⟨_,h,_⟩,⟨_,i,_⟩,⟨_,s,_⟩⟩
  have t := (h.1.trans i.1).trans s.1
  simpa using t.advances

theorem pqMinimum : ElementMinimum 42 PQSpec := by
  rintro c v n ⟨_,a,b,d,h,f,g,⟨_,q,_⟩⟩
  have t := ((h.1.trans f.1).trans g.1).trans q.1
  simpa using t.advances

theorem recordMinimum : ElementMinimum 3 RecordSpec := by
  rintro c r n ⟨⟨a,⟨k,b,count,info⟩,⟨j,d,count2,script⟩⟩,positive,_⟩
  have w := compactSizeWidth_positive k
  have w2 := compactSizeWidth_positive j
  rw [bytesSpec_length info] at positive
  have p := count.consumes.position_eq
  have q := info.1.position_eq
  have t := count2.consumes.position_eq
  have u := script.1.position_eq
  refine ⟨count.consumes.1, ?_, ?_, by omega, ?_⟩
  · rw [script.1.bytes_eq, count2.consumes.bytes_eq, info.1.bytes_eq, count.consumes.bytes_eq]
  · rw [script.1.limit_eq, count2.consumes.limit_eq, info.1.limit_eq, count.consumes.limit_eq]
  · simpa only [count2.consumes.limit_eq, info.1.limit_eq, count.consumes.limit_eq] using script.1.2.2

private theorem series_iff {α width} {read : Reader α} {R : Cursor → α → Cursor → Prop}
    (law : ∀ c v n, read c = .ok (v,n) ↔ R c v n) (pos : 0 < width)
    (lower : ElementMinimum width R) (k : Nat) (c : Cursor) (xs : List α) (n : Cursor) :
    Shielded.readSeries width k read c = .ok (xs,n) ↔ Steps R k c xs n := by
  constructor
  · exact fun h => (readCountedBody_sound _ _ _ _ _ _ R law h).1
  · intro s
    cases s with
    | nil => simp [Shielded.readSeries, readCountedBody, Nat.ne_of_gt pos, readCountedLoop]
    | cons h t =>
      exact readCountedBody_complete _ _ _ _ _ _ R law pos lower
        (lower h).1 (.cons h t) (Nat.le_refl _)

private theorem counted_iff {α width} {read : Reader α} {R : Cursor → α → Cursor → Prop}
    (law : ∀ c v n, read c = .ok (v,n) ↔ R c v n) (pos : 0 < width)
    (lower : ElementMinimum width R) (cap : Nat) (c : Cursor) (xs : List α) (n : Cursor) :
    readCounted width cap read c = .ok (xs,n) ↔ CountedSpec R c xs n ∧ xs.length ≤ cap :=
  ⟨readCounted_sound _ _ _ _ law c xs n, fun h =>
    (readCounted_iff _ _ _ _ law pos lower c xs n h.2).mpr h.1⟩

theorem readLock_iff (count : Nat) (c : Cursor) (lock : Option UInt32) (n : Cursor) :
    readLock count c = .ok (lock,n) ↔ LockSpec count c lock n := by
  by_cases h : count = 0
  · simp [readLock, LockSpec, h, eq_comm]
  · simp only [readLock, LockSpec, ite_eq_right h, bind_ok, Prod.exists, pure_ok,
      Prod.mk.injEq, readUInt32_iff]
    constructor
    · rintro ⟨z,_,s,rfl,rfl⟩; exact ⟨z,rfl,s⟩
    · rintro ⟨z,rfl,s⟩; exact ⟨z,n,s,rfl,rfl⟩

theorem readEffects_iff (cap : Nat) (c : Cursor) (e : Effects) (n : Cursor) :
    readEffects cap c = .ok (e,n) ↔ EffectsSpec c e n ∧ e.cost ≤ cap := by
  rcases e with ⟨ins,outs,pins,pouts,lock⟩
  simp only [readEffects, bind_ok, Prod.exists, pure_ok, Prod.mk.injEq, Effects.mk.injEq,
    counted_iff readInput_iff (by decide : 0 < 40) inputMinimum,
    counted_iff Zcash.Transaction.Transparent.Wire.readOutput_iff (by decide : 0 < 9)
      Zcash.Transaction.Transparent.Wire.outputWireMinimum,
    counted_iff readPQ_iff (by decide : 0 < 42) pqMinimum, readLock_iff, EffectsSpec, Effects.cost]
  constructor
  · rintro ⟨_,a,⟨i,bi⟩,_,b,⟨o,bo⟩,_,d,⟨pi,bpi⟩,_,f,⟨po,bpo⟩,_,_,l,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    exact ⟨⟨a,b,d,f,i,o,pi,po,l⟩,by omega⟩
  · rintro ⟨⟨a,b,d,f,i,o,pi,po,l⟩,bound⟩
    exact ⟨ins,a,⟨i,by omega⟩,outs,b,⟨o,by omega⟩,pins,d,⟨pi,by omega⟩,
      pouts,f,⟨po,by omega⟩,lock,n,l,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem readAuth_iff (legacy pq : Nat) (c : Cursor) (a : Auth Span) (n : Cursor) :
    readAuth legacy pq c = .ok (a,n) ↔ AuthSpec legacy pq c a n := by
  cases a
  simp only [readAuth, bind_ok, Prod.exists, pure_ok, Prod.mk.injEq, Auth.mk.injEq,
    series_iff readRecord_iff (by decide :  0 < 3) recordMinimum, AuthSpec]
  constructor
  · rintro ⟨_,p,x,_,_,y,⟨rfl,rfl⟩,rfl⟩; exact ⟨p,x,y⟩
  · rintro ⟨p,x,y⟩; exact ⟨_,p,x,_,n,y,⟨rfl,rfl⟩,rfl⟩

theorem readPair_iff (legacy pq : Nat) (a : Option Cursor) (x : Option (Auth Span)) :
    readPair legacy pq a = .ok x ↔ PairSpec legacy pq a x := by
  by_cases h : legacy + pq = 0
  · cases a <;> cases x <;> simp [readPair, PairSpec, h]
  · have hn : ¬ (legacy = 0 ∧ pq = 0) := by omega
    cases a with
    | none => simp [readPair, PairSpec, hn]
    | some c =>
      have law (v : Auth Span) :
          Shielded.readExact (readAuth legacy pq) c = .ok v ↔ Exact (AuthSpec legacy pq) c v := by
        simp [Shielded.readExact_iff, readAuth_iff, Exact]
      cases hr : Shielded.readExact (readAuth legacy pq) c with
      | error err =>
        have bad (v : Auth Span) : ¬ Exact (AuthSpec legacy pq) c v := by
          intro s
          have := (law v).mpr s
          simp [hr] at this
        cases x <;> simp [readPair, PairSpec, hn, hr, bad, Functor.map, Except.map, Except.mapError]
      | ok v =>
        have equiv (w : Auth Span) : Exact (AuthSpec legacy pq) c w ↔ v = w := by
          rw [← law, hr]
          simp
        cases x <;> simp [readPair, PairSpec, hn, hr, equiv, Functor.map, Except.map, Except.mapError]

theorem decode_iff (cap : Nat) (e : Cursor) (a : Option Cursor) (v : View) :
    decode cap e a = .ok v ↔ BodySpec e a v ∧ v.effects.cost ≤ cap := by
  cases v
  simp only [decode, bind_ok, map_ok, guard_ok, pure_ok, View.mk.injEq,
    Shielded.readExact_iff, readEffects_iff, readPair_iff, BodySpec, Exact]
  constructor
  · rintro ⟨_,⟨s,b⟩,p,_,t,rfl,rfl⟩; exact ⟨⟨s,p,t⟩,b⟩
  · rintro ⟨⟨s,p,t⟩,b⟩; exact ⟨_,⟨s,b⟩,p,_,t,rfl,rfl⟩

/-- Each counted sequence is charged against the same decreasing cap. -/
theorem readEffects_budget_bounds {cap : Nat} {c n : Cursor} {e : Effects}
    (h : readEffects cap c = .ok (e,n)) :
    e.inputs.length ≤ cap ∧ e.outputs.length ≤ cap - e.inputs.length ∧
    e.pqInputs.length ≤ cap - e.inputs.length - e.outputs.length ∧
    e.pqOutputs.length ≤ cap - e.inputs.length - e.outputs.length - e.pqInputs.length := by
  have bound := ((readEffects_iff cap c e n).mp h).2
  simp only [Effects.cost] at bound
  omega

/-- Raising the single shared element budget preserves the entire decoded view. -/
theorem decode_mono {small large : Nat} {e : Cursor} {a : Option Cursor} {v : View}
    (h : decode small e a = .ok v) (bound : small ≤ large) :
    decode large e a = .ok v :=
  (decode_iff large e a v).2 ⟨((decode_iff small e a v).1 h).1,
    Nat.le_trans ((decode_iff small e a v).1 h).2 bound⟩

/-- Authorization sequences have exactly the two independently supplied counts. -/
theorem AuthSpec.cardinality {legacy pq : Nat} {c n : Cursor} {a : Auth Span}
    (s : AuthSpec legacy pq c a n) :
    a.legacy.length = legacy ∧ a.pq.length = pq := by
  obtain ⟨_,x,y⟩ := s
  exact ⟨x.length_eq,y.length_eq⟩

/-- Each kind has a source step at its local index, without flattening the two lists. -/
theorem AuthSpec.legacy_at_index {legacy pq index : Nat} {c n : Cursor} {a : Auth Span}
    {r : AuthView} (s : AuthSpec legacy pq c a n) (atIndex : a.legacy[index]? = some r) :
    ∃ first last, RecordSpec first r last ∧ first.bytes = c.bytes ∧ first.limit = c.limit ∧
      c.position ≤ first.position ∧ last.position ≤ n.position := by
  obtain ⟨mid,x,y⟩ := s
  obtain ⟨first,last,w,bytes,limit,lower,upper⟩ := x.at_index recordMinimum atIndex
  exact ⟨first,last,w,bytes,limit,lower,
    Nat.le_trans upper (steps_preserve_view recordMinimum y).2.2⟩

theorem AuthSpec.pq_at_index {legacy pq index : Nat} {c n : Cursor} {a : Auth Span}
    {r : AuthView} (s : AuthSpec legacy pq c a n) (atIndex : a.pq[index]? = some r) :
    ∃ first last, RecordSpec first r last ∧ first.bytes = c.bytes ∧ first.limit = c.limit ∧
      c.position ≤ first.position ∧ last.position ≤ n.position := by
  obtain ⟨mid,x,y⟩ := s
  obtain ⟨first,last,w,bytes,limit,lower,upper⟩ := y.at_index recordMinimum atIndex
  obtain ⟨xb,xl,xo⟩ := steps_preserve_view recordMinimum x
  exact ⟨first,last,w,bytes.trans xb,limit.trans xl,Nat.le_trans xo lower,upper⟩

/-- Nonempty input inventories determine the present authorization interval and
the independently counted legacy and PQ record sequences. -/
theorem BodySpec.auth_of_inputs {e : Cursor} {a : Option Cursor} {v : View}
    (s : BodySpec e a v) (nonzero : v.effects.inputs.length + v.effects.pqInputs.length ≠ 0) :
    ∃ c auth, a = some c ∧ v.auth = some auth ∧
      Exact (AuthSpec v.effects.inputs.length v.effects.pqInputs.length) c auth := by
  simpa only [BodySpec,PairSpec,nonzero,↓reduceIte] using s.2.2

/-- A legacy input at local index `i` has exactly its corresponding legacy
authorization record at the same index, with a source step in the auth interval. -/
theorem BodySpec.legacy_pair {e : Cursor} {a : Option Cursor} {v : View}
    {i : Nat} {input : InputView} (s : BodySpec e a v)
    (idx : v.effects.inputs[i]? = some input) :
    ∃ c auth r first last, a = some c ∧ v.auth = some auth ∧ auth.legacy[i]? = some r ∧
      RecordSpec first r last ∧ first.bytes = c.bytes ∧ first.limit = c.limit ∧
      c.position ≤ first.position ∧ last.position ≤ c.limit := by
  have bound := (List.getElem?_eq_some_iff.mp idx).1
  have nonzero : v.effects.inputs.length + v.effects.pqInputs.length ≠ 0 := by omega
  obtain ⟨c,auth,ha,hv,wire⟩ := s.auth_of_inputs nonzero
  have count := wire.cardinality
  have inBounds : i < auth.legacy.length := by omega
  let r := auth.legacy[i]
  have selected : auth.legacy[i]? = some r := by simp [r]
  obtain ⟨first,last,rec,hb,hl,lo,hi⟩ := wire.legacy_at_index selected
  exact ⟨c,auth,r,first,last,ha,hv,selected,rec,hb,hl,lo,hi⟩

/-- PQ input indices are local to the PQ list, not offset by legacy inputs. -/
theorem BodySpec.pq_pair {e : Cursor} {a : Option Cursor} {v : View}
    {i : Nat} {input : InputView} (s : BodySpec e a v)
    (idx : v.effects.pqInputs[i]? = some input) :
    ∃ c auth r first last, a = some c ∧ v.auth = some auth ∧ auth.pq[i]? = some r ∧
      RecordSpec first r last ∧ first.bytes = c.bytes ∧ first.limit = c.limit ∧
      c.position ≤ first.position ∧ last.position ≤ c.limit := by
  have bound := (List.getElem?_eq_some_iff.mp idx).1
  have nonzero : v.effects.inputs.length + v.effects.pqInputs.length ≠ 0 := by omega
  obtain ⟨c,auth,ha,hv,wire⟩ := s.auth_of_inputs nonzero
  have count := wire.cardinality
  have inBounds : i < auth.pq.length := by omega
  let r := auth.pq[i]
  have selected : auth.pq[i]? = some r := by simp [r]
  obtain ⟨first,last,rec,hb,hl,lo,hi⟩ := wire.pq_at_index selected
  exact ⟨c,auth,r,first,last,ha,hv,selected,rec,hb,hl,lo,hi⟩

end Zcash.Transaction.V7.Transparent
