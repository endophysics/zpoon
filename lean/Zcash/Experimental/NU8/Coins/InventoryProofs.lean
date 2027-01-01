module

public import Zcash.Experimental.NU8.Coins.InventoryExec
import Zcash.Experimental.NU8.Fees.BatchProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Coins
open Zcash.Types Zcash.Network.Historical

theorem bind_success (x : Except ε α) (f : α → Except ε β) (z : β) :
    (x >>= f) = .ok z ↔ ∃ y, x = .ok y ∧ f y = .ok z := by
  cases x <;> simp [bind, Except.bind]

theorem guard_success (p : Prop) [Decidable p] (e : ε) (u : Unit) :
    Fees.enforce p e = .ok u ↔ p := by cases u; by_cases h : p <;> simp [Fees.enforce,h]

private theorem need_success (e : ε) (x : Option α) (y : α) :
    Fees.need e x = .ok y ↔ x = some y := by cases x <;> simp [Fees.need]

theorem unit_exists (p : Prop) : (∃ _ : Unit, p) ↔ p := ⟨fun ⟨_,h⟩ => h, fun h => ⟨(),h⟩⟩

theorem load_iff (co cut xs t) : load co cut xs = .ok t ↔ Imported co cut xs t := by
  induction xs generalizing t with
  | nil => constructor <;> intro ok <;> cases ok <;> constructor
  | cons pair xs ih =>
    rcases pair with ⟨k,c⟩
    simp only [load]
    constructor
    · split
      · rename_i valid
        rw [bind_success]
        rintro ⟨u,a,b⟩
        split at b
        · cases b; exact .cons valid ((ih u).mp a) (by assumption)
        · contradiction
      · intro bad; contradiction
    · intro a; cases a with
      | cons valid tail free =>
        rw [ite_eq_left valid, bind_success]
        exact ⟨_,(ih _).mpr tail,ite_eq_left free⟩

theorem Imported.lookup {co cut xs t} (a : Imported co cut xs t) (k : OutPoint) (c : Coin) :
    t[k]? = some c ↔ (k,c) ∈ xs := by
  induction a with
  | nil => simp
  | @cons key value xs t _ _ free ih =>
    by_cases e : key = k
    · subst k; simp [← ih, free, eq_comm]
    · simp [Std.TreeMap.getElem?_insert, e, Ne.symm e, ih]

theorem Imported.valid {co cut xs t} (a : Imported co cut xs t) {k c}
    (entry : t[k]? = some c) : LocalEntry co cut k c := by
  have mem := (a.lookup k c).mp entry
  clear entry
  induction a with
  | nil => contradiction
  | cons valid _ _ ih =>
    rcases List.mem_cons.mp mem with e | mem
    · cases e; exact valid
    · exact ih mem

theorem consume_iff (co h tx index t is u cs) : consume co h tx index t is = .ok (u,cs) ↔
    Consumption co h t is u cs := by
  induction is generalizing index t u cs with
  | nil =>
    constructor
    · intro ok; cases ok; exact .nil _
    · intro ok; cases ok; rfl
  | cons i is ih =>
    simp only [consume, bind_success, guard_success, need_success, Prod.exists, ih, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq, unit_exists]
    constructor
    · rintro ⟨nonNull,c,lookup,matched,mature,v,rest,tail,rfl,rfl⟩
      exact .cons lookup nonNull matched mature tail
    · intro a; cases a with
      | cons lookup nonNull matched mature tail => exact ⟨nonNull,_,lookup,matched,mature,_,_,tail,rfl,rfl⟩

theorem install_iff (h f i os t u) : install h f i os t = .ok u ↔ Installation h f i os t u := by
  induction os generalizing i t with
  | nil => constructor <;> intro a <;> cases a <;> constructor
  | cons o os ih =>
    rw [install]
    constructor
    · split
      · rename_i keep
        split
        · rename_i fits; exact fun ok => .put fits keep ((ih ..).mp ok)
        · intro ok; contradiction
      · rename_i skip; exact fun ok => .skip skip ((ih ..).mp ok)
    · intro a; cases a with
      | skip skip rest => rw [ite_eq_right skip]; exact (ih ..).mpr rest
      | put fits keep rest => rw [ite_eq_left keep, dite_eq_left fits]; exact (ih ..).mpr rest

/-- The order-independent identity and all metadata of every eligible output,
including those spent later in the same batch. -/
theorem creations_iff (h f c) : c ∈ creations h f ↔ Created h f c := by
  unfold creations
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨o,i⟩,atIndex,found⟩
    have atSlot := List.mk_mem_zipIdx_iff_getElem?.mp atIndex
    dsimp only at found
    split at found
    · rename_i fits
      split at found
      · rename_i keep; cases found
        exact ⟨rfl,by simpa [coinAt] using atSlot,keep,rfl,rfl,rfl,rfl⟩
      · contradiction
    · contradiction
  · rcases c with ⟨⟨hash,index⟩,o,height,cb,version,ordinal⟩
    simp only [Created]
    rintro ⟨rfl,atIndex,keep,rfl,rfl,rfl,rfl⟩
    refine ⟨(o,index.toNat), List.mk_mem_zipIdx_iff_getElem?.mpr atIndex, ?_⟩
    simp [coinAt, index.toNat_lt, keep, UInt32.ofNatLT]

theorem walk_iff (co h read original parent i seen t xs rs u)
    (frames : ∀ x f, read x = .ok f ↔ original x f)
    (bound : ∀ x f, original x f → f.request = x) :
    walk co h read parent i seen t xs = .ok (rs,u) ↔
      Walk co h original parent i seen t xs rs u := by
  induction xs generalizing i seen t rs u with
  | nil => constructor <;> intro ok <;> cases ok <;> constructor
  | cons x xs ih =>
    simp only [walk, bind_success, Fees.mapError_success, guard_success, frames, Prod.exists, consume_iff, install_iff, ih,
      pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, unit_exists]
    constructor
    · rintro ⟨ord,f,src,fresh,vacant,cb,outputs,mid,cs,used,policy,next,adds,rows,last,tail,rfl,rfl⟩
      exact .cons ord src (bound _ _ src) fresh vacant cb outputs used policy adds tail
    · intro a; cases a with
      | cons ord src _ fresh vacant cb outputs used policy adds tail =>
        exact ⟨ord,_,src,fresh,vacant,cb,outputs,_,_,used,policy,_,adds,_,_,tail,rfl,rfl⟩

theorem Aligned.index {is cs} (a : Aligned is cs) :
    is.length = cs.length ∧ ∀ (j : Nat) i, is[j]? = some i → ∃ c, cs[j]? = some c ∧ Matched i c := by
  induction a with
  | nil => simp
  | cons same _ ih =>
    refine ⟨by simp [ih.1], ?_⟩
    rintro (_|j) i atIndex
    · simp at atIndex; subst i; exact ⟨_,rfl,same⟩
    · exact ih.2 j i atIndex

theorem Consumption.wasLive {co h t is u cs} (a : Consumption co h t is u cs)
    {c : Coin} (mem : c ∈ cs) : t[c.point]? = some c := by
  induction a with
  | nil => contradiction
  | cons lookup _ matched _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · rw [matched.1]; exact lookup
    · have found := ih rest
      rw [Std.TreeMap.getElem?_erase] at found
      split at found <;> first | contradiction | exact found

theorem Consumption.remaining {co h t is u cs} (a : Consumption co h t is u cs) (k : OutPoint) (c : Coin) :
    u[k]? = some c ↔ t[k]? = some c ∧ k ∉ cs.map Coin.point := by
  induction a with
  | nil => simp
  | @cons t i is first u cs _ _ m _ _ ih =>
    rw [ih, Std.TreeMap.getElem?_erase]
    by_cases e : i.point = k
    · simp [m.1, e]
    · simp [m.1, e, Ne.symm e]

theorem Consumption.unique {co h t is u cs} (a : Consumption co h t is u cs) :
    (cs.map Coin.point).Nodup := by
  induction a with
  | nil => simp
  | cons _ _ m _ tail ih =>
    refine List.nodup_cons.mpr ⟨?_,ih⟩
    rintro found
    obtain ⟨other,mem,eq⟩ := List.mem_map.mp found
    have lookup := tail.wasLive mem
    rw [eq,m.1,Std.TreeMap.getElem?_erase_self] at lookup
    contradiction

end Zcash.Experimental.NU8.Coins
