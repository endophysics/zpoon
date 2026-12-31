module

public import Zcash.Experimental.NU8.Monetary.TransparentValue
public import Zcash.Experimental.NU8.Acceptance.StateProofs
public import Zcash.Experimental.NU8.Coins.CompositionProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary
open Zcash.Types Zcash.Accounting.PoolEffects
open Zcash.Validation.Historical (SourceMoney)

private theorem foldValue {α : Type} (value : α → Int) (xs : List α) (init : Int) :
    xs.foldl (fun acc x => acc + value x) init = init + (xs.map value).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, Int.add_assoc]

theorem typedEntriesValue_eq_sum (xs : List (OutPoint × Coins.Coin)) :
    typedEntriesValue xs = (xs.map fun e => e.2.payload.value).sum := by
  simp [typedEntriesValue, foldValue]

@[simp] theorem skippedPayloadValue_cons (o : Coins.Payload) (os : List Coins.Payload) :
    skippedPayloadValue (o :: os) = skippedContribution o + skippedPayloadValue os := by
  simp [skippedPayloadValue, foldValue]

@[simp] theorem skippedOutputValue_cons (r : Coins.Resolved) (rs : List Coins.Resolved) :
    skippedOutputValue (r :: rs) = skippedPayloadValue r.frame.outputs + skippedOutputValue rs := by
  have step (acc : Int) (x : Coins.Resolved) :
      x.frame.outputs.foldl (fun total o => total + skippedContribution o) acc =
        acc + skippedPayloadValue x.frame.outputs := by
    simp [skippedPayloadValue, foldValue]
  simp only [skippedOutputValue, step, List.foldl_cons, foldValue, Int.zero_add]

/-- A skipped slot is precisely an ineligible payload at its original ordinal. -/
theorem mem_skippedSlots_iff {f : Coins.Frame} {o : Coins.Payload} {j : Nat} :
    (o,j) ∈ skippedSlots f ↔ f.outputs[j]? = some o ∧ ¬ Coins.Eligible o := by
  simp [skippedSlots, List.mk_mem_zipIdx_iff_getElem?]

/-- The selected skipped slots occur in physical order; this is a filter,
not a fresh enumeration of the surviving slots. -/
theorem skippedSlots_order (f : Coins.Frame) : (skippedSlots f).Sublist f.outputs.zipIdx :=
  List.filter_sublist ..

theorem skippedPayloadValue_eq_slots (f : Coins.Frame) :
    skippedPayloadValue f.outputs = ((skippedSlots f).map fun slot => slot.1.value).sum := by
  have sum (os : List Coins.Payload) (i : Nat) : skippedPayloadValue os =
      (((os.zipIdx i).filter fun (o, _) => decide (¬ Coins.Eligible o)).map fun slot => slot.1.value).sum := by
    induction os generalizing i with
    | nil => rfl
    | cons o os ih =>
      by_cases eligible : Coins.Eligible o <;>
        simp only [List.zipIdx_cons, List.filter_cons, skippedPayloadValue_cons, skippedContribution] <;>
        simp [eligible] <;> exact ih (i + 1)
  exact sum _ 0

private theorem mappedSum_nonnegative {α : Type} (value : α → Int) (xs : List α)
    (nonnegative : ∀ x ∈ xs, 0 ≤ value x) : 0 ≤ (xs.map value).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons, List.sum_cons] using
      Int.add_nonneg (nonnegative x (by simp)) (ih fun y hy => nonnegative y (by simp [hy]))

theorem typedCoinValue_nonneg {s : Acceptance.State} {co : Zcash.Network.Historical.Consensus}
    (valid : ∀ e ∈ s.entries, Coins.ValidPayload co e.2.payload) :
    0 ≤ typedCoinValue s := by
  unfold typedCoinValue
  rw [typedEntriesValue_eq_sum]
  exact mappedSum_nonnegative _ _ fun e he => (valid e he).1.1

private def tableValue (t : Coins.Table) : Int := typedEntriesValue t.toList

private theorem sumPerm {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ left right => exact left.trans right

private theorem tableValue_insert {t : Coins.Table} {k : OutPoint} {c : Coins.Coin}
    (vacant : t[k]? = none) : tableValue (t.insert k c) = tableValue t + c.payload.value := by
  letI : LawfulBEq OutPoint := {
    eq_of_beq := by
      rintro ⟨ah, ai⟩ ⟨bh, bi⟩ same
      change (ah == bh && ai == bi) = true at same
      simpa using same
    rfl := by
      rintro ⟨hash, index⟩
      change (hash == hash && index == index) = true
      simp }
  have keep : t.toList.filter (fun e => decide (¬ (k == e.1) = true)) = t.toList := by
    apply List.filter_eq_self.mpr
    rintro ⟨point, old⟩ member
    have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    by_cases same : k = point
    · subst point; rw [vacant] at found; contradiction
    · simp [same]
  have order := Std.TreeMap.toList_insert_perm (t := t) (k := k) (v := c)
  rw [keep] at order
  simpa only [tableValue, typedEntriesValue_eq_sum, List.map_cons, List.sum_cons, Int.add_comm] using
    sumPerm (order.map fun e => e.2.payload.value)

private theorem tableValue_erase {t : Coins.Table} {k : OutPoint} {c : Coins.Coin}
    (found : t[k]? = some c) : tableValue (t.erase k) = tableValue t - c.payload.value := by
  have restore : ((t.erase k).insert k c).Equiv t := by
    apply Std.TreeMap.Equiv.of_forall_constGet?_eq
    intro point
    by_cases same : k = point
    · subst point; simpa using found.symm
    · have diff : compare k point ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
      simp [Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase, diff]
  have eq := congrArg typedEntriesValue restore.toList_eq
  change tableValue ((t.erase k).insert k c) = tableValue t at eq
  rw [tableValue_insert Std.TreeMap.getElem?_erase_self] at eq
  omega

private theorem importedValue {co cut xs t} (loaded : Coins.Imported co cut xs t) :
    tableValue t = typedEntriesValue xs := by
  induction loaded with
  | nil => rfl
  | @cons k c xs t _ _ vacant ih =>
    rw [tableValue_insert vacant, ih]
    simp [typedEntriesValue, foldValue, Int.add_comm]

private theorem retainedValue (t : Coins.Table) :
    typedEntriesValue (Acceptance.retainedEntries t) = tableValue t := by
  simp only [Acceptance.retainedEntries, tableValue, typedEntriesValue_eq_sum, List.map_map]
  rfl

private theorem consumptionValue {co h t is u cs} (used : Coins.Consumption co h t is u cs) :
    tableValue u = tableValue t - (cs.map fun c => c.payload.value).sum := by
  induction used with
  | nil => simp
  | cons found _ _ _ _ ih =>
    rw [ih, tableValue_erase found]
    simp only [List.map_cons, List.sum_cons]; omega

private theorem installationValue {h f i os t u} (added : Coins.Installation h f i os t u)
    (fresh : ∀ k : OutPoint, k.hash = f.txid → i ≤ k.index.toNat → t[k]? = none) :
    tableValue u + skippedPayloadValue os = tableValue t + (os.map Coins.Payload.value).sum := by
  induction added with
  | nil => simp [skippedPayloadValue]
  | skip omitted _ ih =>
    have rest := ih fun k eq lower => fresh k eq (by omega)
    simp only [skippedPayloadValue_cons, skippedContribution, ite_eq_right omitted, List.map_cons, List.sum_cons]
    omega
  | @put i o os t u fits keep _ ih =>
    let key : OutPoint := ⟨f.txid, UInt32.ofNatLT i fits⟩
    have idx : key.index.toNat = i := rfl
    have tailVacant (k : OutPoint) (eq : k.hash = f.txid) (lower : i+1 ≤ k.index.toNat) :
        (t.insert key (Coins.coinAt h f key.index o))[k]? = none := by
      have disjoint : key ≠ k := fun same => by rw [same] at idx; omega
      have diff : compare key k ≠ .eq := fun same => disjoint (Std.LawfulEqCmp.eq_of_compare same)
      simp [Std.TreeMap.getElem?_insert, diff, fresh k eq (by omega)]
    have rest := ih tailVacant
    change tableValue u + skippedPayloadValue os =
      tableValue (t.insert key (Coins.coinAt h f key.index o)) + _ at rest
    rw [tableValue_insert (fresh key rfl (Nat.le_of_eq idx.symm))] at rest
    simp only [Coins.coinAt] at rest
    simp only [skippedPayloadValue_cons, skippedContribution, ite_eq_left keep, Int.zero_add,
      List.map_cons, List.sum_cons]
    omega

private theorem walkValue {co h src parent i seen t xs rs u}
    (walked : Coins.Walk co h src parent i seen t xs rs u) (domain : Coins.Covered parent seen t) :
    tableValue u + skippedOutputValue rs = tableValue t + (rs.map fun r => r.flow.delta).sum := by
  induction walked with
  | nil => simp [skippedOutputValue]
  | @cons i seen t x xs r rs mid next u _ _ _ distinct vacant _ _ used _ added _ ih =>
    have never : ∀ k : OutPoint, k.hash = r.frame.txid → mid[k]? = none := by
      intro k eq
      cases e : mid[k]? with
      | none => rfl
      | some c =>
        have old := domain k c ((used.remaining k c).mp e).1
        rw [eq] at old; exact False.elim (old.elim vacant distinct)
    have nextDomain : Coins.Covered parent (seen.insert r.frame.txid) next := by
      intro k c found
      rcases (added.lookup k c (never k)).mp found with old | ⟨born,rfl⟩
      · exact (domain k c ((used.remaining k c).mp old).1).imp_right
          fun m => Std.TreeSet.mem_insert.mpr (.inr m)
      · right; rw [born.1]; exact Std.TreeSet.mem_insert_self
    have rest := ih nextDomain
    have erase := consumptionValue used
    have put := installationValue added fun k eq _ => never k eq
    have head : r.flow.delta = (r.frame.outputs.map Coins.Payload.value).sum -
        (r.spent.map fun c => c.payload.value).sum := rfl
    simp only [skippedOutputValue_cons, List.map_cons, List.sum_cons, head]
    omega

/-- Canonical import, ordered spending and installation, and canonical
retention are the entire transparent inventory update. -/
theorem coinInventoryValue {co h cut src parent i seen t xs rs u entries}
    (loaded : Coins.Imported co cut entries t) (domain : Coins.Covered parent seen t)
    (walked : Coins.Walk co h src parent i seen t xs rs u) :
    typedEntriesValue (Acceptance.retainedEntries u) + skippedOutputValue rs =
      typedEntriesValue entries + (rs.map fun r => r.flow.delta).sum := by
  rw [retainedValue, ← importedValue loaded]
  exact walkValue walked domain

private theorem walkOutputs {co h src parent i seen t xs rs u}
    (walked : Coins.Walk co h src parent i seen t xs rs u) :
    ∀ row ∈ rs, Coins.OutputDomain co row.frame := by
  induction walked with
  | nil => simp
  | cons _ _ _ _ _ _ valid _ _ _ _ ih =>
    intro row h
    rcases List.mem_cons.mp h with rfl | m
    · exact valid
    · exact ih row m

private theorem walkSkipped_nonneg {co h src parent i seen t xs rs u}
    (walked : Coins.Walk co h src parent i seen t xs rs u) : 0 ≤ skippedOutputValue rs := by
  induction walked with
  | nil => decide
  | @cons i seen t x xs r rs mid next u _ _ _ _ _ _ valid _ _ _ _ ih =>
    rw [skippedOutputValue_cons, skippedPayloadValue_eq_slots]
    refine Int.add_nonneg (mappedSum_nonnegative _ _ ?_) ih
    rintro ⟨o,j⟩ hit
    exact (valid.2 o (List.mem_of_getElem? ((mem_skippedSlots_iff.mp hit).1))).1.1

/-- A successful proposal carries the actual typed after-table and nonnegative
loss; every retained value passed the input-domain or creating-output check. -/
theorem component_coinValues {p q out} (a : Coins.Component p q out) :
    typedEntriesValue (Acceptance.retainedEntries out.inventory) + skippedOutputValue out.rows =
      typedEntriesValue q.parent.entries + (out.rows.map fun r => r.flow.delta).sum ∧
    0 ≤ skippedOutputValue out.rows ∧
    ∀ e ∈ Acceptance.retainedEntries out.inventory, Coins.ValidPayload p.consensus e.2.payload := by
  obtain ⟨_,_,_,_,_,t,loaded,walked,_,_⟩ := a
  have covered := loaded.covered
  refine ⟨coinInventoryValue loaded covered walked, walkSkipped_nonneg walked, ?_⟩
  rintro ⟨k,c⟩ h
  obtain ⟨previous,hit,rfl⟩ := (Acceptance.retained_iff ..).mp h
  rcases ((walked.inventory covered).remaining k previous).mp hit with ⟨found,_⟩
  rcases found with old | ⟨row,member,born,_⟩
  · exact (loaded.valid old).2.2.2.2.2.2.2.1
  · exact (walkOutputs walked row member).2 _ (List.mem_of_getElem? born.2.1)

end Zcash.Experimental.NU8.Monetary
