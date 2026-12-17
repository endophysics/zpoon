module

public import Zcash.Experimental.NU8.Coins.InventoryProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Coins
open Zcash.Types Zcash.Network.Historical

private def Slot (h : Nat) (f : Frame) (i : Nat) (os : List Payload) (k : OutPoint) (c : Coin) :=
  ∃ n, k.index.toNat = i + n ∧ k.hash = f.txid ∧ os[n]? = some c.payload ∧
    Eligible c.payload ∧ c = coinAt h f k.index c.payload

private theorem slot_cons (h f i o os k c) : Slot h f i (o :: os) k c ↔
    (k.index.toNat = i ∧ k.hash = f.txid ∧ o = c.payload ∧ Eligible c.payload ∧
      c = coinAt h f k.index c.payload) ∨ Slot h f (i+1) os k c := by
  unfold Slot
  constructor
  · rintro ⟨(_|n),eq,hash,found,keep,coin⟩
    · exact .inl ⟨eq,hash,Option.some.inj found,keep,coin⟩
    · exact .inr ⟨n,by omega,hash,found,keep,coin⟩
  · rintro (⟨eq,hash,rfl,keep,coin⟩ | ⟨n,eq,hash,found,keep,coin⟩)
    · exact ⟨0,eq,hash,rfl,keep,coin⟩
    · exact ⟨n+1,by omega,hash,found,keep,coin⟩

private theorem Installation.slots {h f i os t u} (a : Installation h f i os t u)
    (k : OutPoint) (c : Coin) (fresh : k.hash = f.txid → i ≤ k.index.toNat → t[k]? = none) :
    u[k]? = some c ↔ t[k]? = some c ∨ Slot h f i os k c := by
  induction a with
  | nil => simp [Slot]
  | @skip i o os t u skip _ ih =>
    rw [ih (fun eq bound => fresh eq (by omega)), slot_cons]
    apply or_congr_right
    exact ⟨Or.inr, fun e => e.elim (fun p => False.elim (skip (p.2.2.1.symm ▸ p.2.2.2.1))) id⟩
  | @put i o os t u fits keep _ ih =>
    let key : OutPoint := ⟨f.txid,UInt32.ofNatLT i fits⟩
    have idx : key.index.toNat = i := rfl
    have disjoint : i+1 ≤ k.index.toNat → key ≠ k := by
      intro bound eq; rw [eq] at idx; omega
    have vacant : k.hash = f.txid → i+1 ≤ k.index.toNat →
        (t.insert key (coinAt h f key.index o))[k]? = none := by
      intro eq bound
      simp [Std.TreeMap.getElem?_insert, disjoint bound, fresh eq (by omega)]
    rw [ih vacant, slot_cons]
    change ((t.insert key (coinAt h f key.index o))[k]? = some c ∨ _) ↔ _
    by_cases same : key = k
    · subst k
      rw [Std.TreeMap.getElem?_insert_self, fresh rfl (Nat.le_of_eq idx.symm)]
      simp only [idx, true_and, reduceCtorEq, false_or, Option.some.injEq]
      apply or_congr_left
      constructor
      · rintro rfl; exact ⟨rfl,rfl,keep,rfl⟩
      · rintro ⟨_,eq,_,coin⟩; rw [eq]; exact coin.symm
    · have no : k.index.toNat = i → k.hash ≠ f.txid := by
        intro eq hash; apply same
        rcases k with ⟨a,b⟩
        change a = f.txid at hash; subst a
        exact congrArg (OutPoint.mk f.txid) (UInt32.toNat_inj.mp (idx.trans eq.symm))
      have diff : compare key k ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
      simp only [Std.TreeMap.getElem?_insert, diff, ↓reduceIte]
      apply or_congr_right
      exact ⟨Or.inr, fun e => e.elim (fun p => False.elim (no p.1 p.2.1)) id⟩

/-- The state transition inserts exactly the eligible physical slots, not a
renumbered filtered list. No hypothesis about transaction hash injectivity. -/
theorem Installation.lookup {h f t u} (a : Installation h f 0 f.outputs t u)
    (k : OutPoint) (c : Coin) (fresh : k.hash = f.txid → t[k]? = none) :
    u[k]? = some c ↔ t[k]? = some c ∨ (Created h f c ∧ c.point = k) := by
  rw [a.slots k c (fun e _ => fresh e)]
  apply or_congr_right
  constructor
  · rintro ⟨n,idx,hash,found,keep,eq⟩
    rw [Nat.zero_add] at idx; subst n
    rcases k with ⟨a,b⟩; change a = f.txid at hash; subst a
    rw [eq]; exact ⟨⟨rfl,found,keep,rfl,rfl,rfl,rfl⟩,rfl⟩
  · rintro ⟨⟨hash,found,keep,created,cb,version,ordinal⟩,rfl⟩
    refine ⟨_,(Nat.zero_add _).symm,hash,found,keep,?_⟩
    rcases c with ⟨⟨a,b⟩,o,height,flag,v,who⟩
    simp only [coinAt] at *
    simp [hash,created,cb,version,ordinal]

/-- Every live key is covered by the immutable parent or a preceding creator. -/
def Covered (parent seen : Ids) (t : Table) :=
  ∀ (k : OutPoint) c, t[k]? = some c → k.hash ∈ parent ∨ k.hash ∈ seen

theorem Imported.covered {co p t} (a : Imported co p.economics.cut p.entries t) :
    Covered (retainedIds p) ∅ t := by
  intro k c live
  left; unfold retainedIds; rw [Std.TreeSet.mem_ofList, List.contains_iff_mem]
  exact List.mem_map.mpr ⟨(k,c),(a.lookup k c).mp live,rfl⟩

private theorem Walk.fresh {co h src parent i seen t xs rs u}
    (a : Walk co h src parent i seen t xs rs u) {r} (mem : r ∈ rs) :
    r.frame.txid ∉ parent ∧ r.frame.txid ∉ seen ∧ i ≤ r.frame.request.ordinal := by
  induction a with
  | nil => contradiction
  | cons ord _ req distinct vacant _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨vacant,distinct,by rw [req,ord]; exact Nat.le_refl _⟩
    · obtain ⟨p,s,lt⟩ := ih rest
      exact ⟨p,fun m => s (Std.TreeSet.mem_insert.mpr (.inr m)),by omega⟩

/-- A spent coin is either a live initial entry or an exact creation of a
strictly earlier request, including the actual original buffer at that site. -/
def Earlier (h : Nat) (src : Occurrence → Frame → Prop) (xs : List Occurrence)
    (rs : List Resolved) (r : Resolved) (c : Coin) :=
  ∃ old ∈ rs, old.frame.request ∈ xs ∧ src old.frame.request old.frame ∧
    old.frame.request.ordinal < r.frame.request.ordinal ∧ Created h old.frame c

structure Inventory (h : Nat) (src : Occurrence → Frame → Prop) (t : Table)
    (xs : List Occurrence) (rs : List Resolved) (u : Table) : Prop where
  remaining : Residual h t rs u
  unique : (consumed rs).Nodup
  origin : ∀ r ∈ rs, ∀ c ∈ r.spent, t[c.point]? = some c ∨ Earlier h src xs rs r c
  prior : ∀ r ∈ rs, ∀ c ∈ r.spent, ∀ creator ∈ rs, c.point.hash = creator.frame.txid →
    creator.frame.request.ordinal < r.frame.request.ordinal

private theorem born_cons (h r rs k c) : Born h (r :: rs) k c ↔
    (Created h r.frame c ∧ c.point = k) ∨ Born h rs k c := by
  simp [Born, or_and_right, exists_or]

/-- Conservation of the live inventory is extensional in both directions.
The uniqueness proof uses deletion and the two creator guards, not an input
non-repetition assumption. -/
theorem Walk.inventory {co h src parent i seen t xs rs u}
    (a : Walk co h src parent i seen t xs rs u) (domain : Covered parent seen t) :
    Inventory h src t xs rs u := by
  induction a with
  | nil => exact ⟨by simp [Residual,Born,consumed],by simp [consumed],by simp,by simp⟩
  | @cons i seen t x xs r rs mid next u ord source request distinct vacant _ _ used _ added tail ih =>
    have never : ∀ k : OutPoint, k.hash = r.frame.txid → mid[k]? = none := by
      intro k eq
      cases e : mid[k]? with
      | none => rfl
      | some c =>
        have old := domain k c ((used.remaining k c).mp e).1
        rw [eq] at old; exact False.elim (old.elim vacant distinct)
    have step := fun k c => (added.lookup k c (never k)).trans (or_congr_left (used.remaining k c))
    have nextDomain : Covered parent (seen.insert r.frame.txid) next := by
      intro k c found
      rcases (step k c).mp found with ⟨old,_⟩ | ⟨born,rfl⟩
      · exact (domain k c old).imp_right fun m => Std.TreeSet.mem_insert.mpr (.inr m)
      · right; rw [born.1]; exact Std.TreeSet.mem_insert_self
    have rest := ih nextDomain
    have before : ∀ k ∈ r.spent.map Coin.point, k.hash ∈ parent ∨ k.hash ∈ seen := by
      intro k mem; obtain ⟨c,m,rfl⟩ := List.mem_map.mp mem
      exact domain _ c (used.wasLive m)
    have uncreated : ∀ k ∈ r.spent.map Coin.point, ∀ c, ¬ Born h (r :: rs) k c := by
      rintro k mem c ⟨creator,member,born,rfl⟩
      have was := before c.point mem
      rw [born.1] at was
      rcases List.mem_cons.mp member with rfl | later
      · exact was.elim vacant distinct
      · have d := tail.fresh later
        exact was.elim d.1 fun m => d.2.1 (Std.TreeSet.mem_insert.mpr (.inr m))
    have splitKeys : consumed (r :: rs) = r.spent.map Coin.point ++ consumed rs := rfl
    constructor
    · intro k c
      rw [rest.remaining, step, splitKeys, List.mem_append, born_cons]
      have disj : k ∈ r.spent.map Coin.point → ¬ ((Created h r.frame c ∧ c.point = k) ∨ Born h rs k c) :=
        fun m found => uncreated k m c ((born_cons ..).mpr found)
      by_cases m : k ∈ r.spent.map Coin.point
      · have no := disj m
        simp only [not_or] at no
        simp only [no.1,no.2,m, true_or, not_true, and_false, false_and, or_false]
      · simp only [m, false_or, not_false_eq_true, and_true, or_assoc]
    · rw [splitKeys,List.nodup_append]
      refine ⟨used.unique,rest.unique,?_⟩
      rintro k mem _ later rfl
      obtain ⟨other,inTail,point⟩ := List.mem_flatMap.mp later
      obtain ⟨c,spent,rfl⟩ := List.mem_map.mp point
      apply uncreated c.point mem c
      rcases rest.origin other inTail c spent with found | ⟨creator,m,_,_,_,born⟩
      · rcases (step _ _).mp found with ⟨_,absent⟩ | ⟨born,_⟩
        · exact False.elim (absent mem)
        · exact ⟨r,by simp,born,rfl⟩
      · exact ⟨creator,List.mem_cons_of_mem _ m,born,rfl⟩
    · intro other member c spent
      rcases List.mem_cons.mp member with rfl | later
      · exact .inl (used.wasLive spent)
      rcases rest.origin other later c spent with found | ⟨creator,m,xm,src,lt,born⟩
      · rcases (step _ _).mp found with ⟨old,_⟩ | ⟨born,_⟩
        · exact .inl old
        · right; refine ⟨r,by simp,by simp [request],by rw [request]; exact source,?_,born⟩
          rw [request,ord]; exact (tail.fresh later).2.2
      · exact .inr ⟨creator,List.mem_cons_of_mem _ m,List.mem_cons_of_mem _ xm,src,lt,born⟩
    · intro other member c spent creator site hash
      rcases List.mem_cons.mp member with rfl | later
      · have old := domain c.point c (used.wasLive spent)
        rw [hash] at old
        rcases List.mem_cons.mp site with rfl | later
        · exact False.elim (old.elim vacant distinct)
        · have d := tail.fresh later
          exact False.elim (old.elim d.1 fun m => d.2.1 (Std.TreeSet.mem_insert.mpr (.inr m)))
      · rcases List.mem_cons.mp site with rfl | site
        · rw [request,ord]; exact (tail.fresh later).2.2
        · exact rest.prior other later c spent creator site hash

end Zcash.Experimental.NU8.Coins
