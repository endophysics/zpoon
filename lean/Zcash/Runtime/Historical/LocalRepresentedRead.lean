import Zcash.Runtime.Historical.LocalOriginalGatesActionCodec

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Snark
open Zcash.Arithmetic (Fp)

/-- Invert a vector one slot at a time, retaining the actual field reader
and the exact returned value. The sub-reader need not consume a fixed size. -/
private theorem atSlot {α : Type} {n : Nat} {reader : Fin n → ProofReader α}
    {f : Fin n → α} {bs tail : List UInt8}
    (ok : (readVec n reader).run bs = some (f, tail)) (i : Fin n) :
    ∃ src rest, (reader i).run src = some (f i, rest) := by
  induction n generalizing bs tail with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [readVec, readCons_eq, StateT.run_bind, Option.bind_eq_bind] at ok
    obtain ⟨⟨x, mid⟩, first, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨xs, rest⟩, next, done⟩ := Option.bind_eq_some_iff.mp more
    simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl,rfl⟩ := done
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using
        (show ∃ src dst, (reader 0).run src = some (x, dst) from ⟨bs, mid, first⟩)
    | succ i =>
      rw [Fin.cons_succ]
      exact ih (reader := fun j => reader j.succ) (f := xs) (bs := mid) (tail := rest) next i

private theorem atGrid {α : Type} {m n : Nat} {reader : ProofReader α}
    {f : Fin m → Fin n → α} {bs tail : List UInt8}
    (ok : (readGrid m n reader).run bs = some (f, tail)) (i : Fin m) (j : Fin n) :
    ∃ src rest, reader.run src = some (f i j, rest) := by
  unfold readGrid at ok
  obtain ⟨_,_,row⟩ := atSlot ok i
  exact atSlot row j

private theorem pairNonzero {p : VestaG × VestaG}
    (read : ∃ src rest, pointPairReader.run src = some (p, rest)) : p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  obtain ⟨_,_,ok⟩ := read
  simp only [pointPairReader, StateT.run_bind, Option.bind_eq_bind] at ok
  obtain ⟨⟨a,u⟩,ha,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨b,v⟩,hb,done⟩ := Option.bind_eq_some_iff.mp h
  simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at done
  rw [← done.1]
  exact ⟨(pointReader_eq_some_iff.mp ha).1, (pointReader_eq_some_iff.mp hb).1⟩

private theorem pointNonzero {p : VestaG} (read : ∃ src rest, pointReader.run src = some (p, rest)) : p ≠ 0 := by
  obtain ⟨_,_,ok⟩ := read
  exact (pointReader_eq_some_iff.mp ok).1

private theorem lastSlot {flag : Bool} {v : PermSetEval Fp} {bs tail : List UInt8}
    (ok : (permSetReader flag).run bs = some (v, tail)) : v.lastEval.isSome = flag := by
  cases flag <;> simp only [permSetReader, StateT.run_bind, Option.bind_eq_bind,
    Bool.false_eq_true, ite_false, ite_true] at ok <;>
    obtain ⟨⟨_,_⟩,_,next⟩ := Option.bind_eq_some_iff.mp ok <;>
    obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp next
  · simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at done
    rw [← done.1]; rfl
  · obtain ⟨⟨_,_⟩,_,pureLast⟩ := Option.bind_eq_some_iff.mp done
    simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at pureLast
    rw [← pureLast.1]; rfl

/-- Successful deployed decoding proves the independent representation
conditions, including both coordinates of each pair and the last-set rule.
This does not infer a witness from the decoded or verified proof. -/
theorem actionReaderSound (shape : Shape) (bytes tail : List UInt8) (proof : ProofString shape Fp VestaG)
    (ok : (readProof? shape).run bytes = some (proof, tail)) : LocalOriginalGates.RepresentedProof proof := by
  unfold readProof? at ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨adv,t0⟩,hadv,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨pair,t1⟩,hpair,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨permutation,t2⟩,hpermutation,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨lookup,t3⟩,hlookup,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨random,t4⟩,hrandom,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨pieces,t5⟩,hpieces,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨inst,t6⟩,hinst,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨advEval,t7⟩,hadvEval,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨fixed,t8⟩,hfixed,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨vanish,t9⟩,hvanish,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨common,t10⟩,hcommon,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨perm,t11⟩,hperm,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨lookupEval,t12⟩,hlookupEval,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨q,t13⟩,hq,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨u,t14⟩,hu,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨s,t15⟩,hs,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨rounds,t16⟩,hrounds,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨c,t17⟩,hc,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨f,t18⟩,hf,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ok
  rw [← ok.1]
  refine ⟨fun i j => pointNonzero (atGrid hadv i j),
    fun i j => (pairNonzero (atGrid hpair i j)).1,
    fun i j => (pairNonzero (atGrid hpair i j)).2,
    fun i j => pointNonzero (atGrid hpermutation i j),
    fun i j => pointNonzero (atGrid hlookup i j),
    (pointReader_eq_some_iff.mp hrandom).1,
    fun i => pointNonzero (atSlot hpieces i), ?_,
    (pointReader_eq_some_iff.mp hq).1, (pointReader_eq_some_iff.mp hs).1,
    fun i => pairNonzero (atSlot hrounds i)⟩
  intro i j
  obtain ⟨_,_,row⟩ := atSlot hperm i
  obtain ⟨_,_,slot⟩ := atSlot row j
  exact lastSlot slot

end Zcash.Runtime.Historical.BranchProbe.LocalSource
