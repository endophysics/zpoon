module

public import Zcash.Validation.Historical.PoolEffectsProofs
public import Zcash.Validation.Historical.UtxoOperationsProofs

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Types Zcash.Network.Historical

/-- Actual indexed inventory. Includes immature coinbase entries and makes no
claim that the conditions on a stored output are presently satisfiable. -/
def utxoTableValue (table : UtxoTable) : Int :=
  table.foldl (fun total _ coin => total + coin.output.value) 0

theorem utxoTableValue_eq_sum (table : UtxoTable) :
    utxoTableValue table = (table.toList.map fun entry => entry.2.output.value).sum := by
  rw [utxoTableValue, Std.TreeMap.foldl_eq_foldl_toList, List.sum_eq_foldl, List.foldl_map]

private theorem sum_of_perm {entries others : List Int} (same : entries.Perm others) :
    entries.sum = others.sum := by
  induction same with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ left right => exact left.trans right

theorem utxoTableValue_perm {table : UtxoTable} {entries : List (OutPoint × Utxo)}
    (same : table.toList.Perm entries) :
    utxoTableValue table = (entries.map fun entry => entry.2.output.value).sum :=
  (utxoTableValue_eq_sum table).trans (sum_of_perm (same.map _))

theorem utxoTableValue_equiv {a b : UtxoTable} (same : Std.TreeMap.Equiv a b) :
    utxoTableValue a = utxoTableValue b := by
  rw [utxoTableValue_eq_sum, utxoTableValue_eq_sum, same.toList_eq]

theorem utxoTableValue_ext {a b : UtxoTable} (same : ∀ key : OutPoint, a[key]? = b[key]?) :
    utxoTableValue a = utxoTableValue b :=
  utxoTableValue_equiv (Std.TreeMap.Equiv.of_forall_constGet?_eq same)

@[simp] theorem utxoTableValue_empty : utxoTableValue (∅ : UtxoTable) = 0 := rfl

private theorem mapped_sum_nonneg {α : Type} (value : α → Int) (entries : List α)
    (nonneg : ∀ entry ∈ entries, 0 ≤ value entry) : 0 ≤ (entries.map value).sum := by
  induction entries with
  | nil => simp
  | cons head tail ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Int.add_nonneg (nonneg head (by simp)) (ih fun entry mem => nonneg entry (by simp [mem]))

theorem utxoTableValue_nonneg {consensus : Consensus} {table : UtxoTable}
    (stored : SourceStoredMoney consensus table) : 0 ≤ utxoTableValue table := by
  rw [utxoTableValue_eq_sum]
  apply mapped_sum_nonneg
  rintro ⟨key, coin⟩ found
  exact (stored key coin (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp found)).1

private theorem lookup_erase_other (table : UtxoTable) {key point : OutPoint} (different : key ≠ point) :
    (table.erase key)[point]? = table[point]? := by
  rw [Std.TreeMap.getElem?_erase, ite_eq_right (fun same => different (Std.LawfulEqCmp.eq_of_compare same))]

private theorem lookup_insert_other (table : UtxoTable) (coin : Utxo) {key point : OutPoint}
    (different : key ≠ point) : (table.insert key coin)[point]? = table[point]? := by
  rw [Std.TreeMap.getElem?_insert, ite_eq_right (fun same => different (Std.LawfulEqCmp.eq_of_compare same))]

/-- Only insertion at a vacant key contributes the entire new amount. -/
theorem utxoTableValue_insert {table : UtxoTable} {key : OutPoint} {coin : Utxo}
    (vacant : table[key]? = none) :
    utxoTableValue (table.insert key coin) = utxoTableValue table + coin.output.value := by
  letI : LawfulBEq OutPoint := {
    eq_of_beq := by
      rintro ⟨ah, ai⟩ ⟨bh, bi⟩ same
      change (ah == bh && ai == bi) = true at same
      simpa using same
    rfl := by
      rintro ⟨hash, index⟩
      change (hash == hash && index == index) = true
      simp }
  have keep : table.toList.filter (fun entry => decide (¬ (key == entry.1) = true)) = table.toList := by
    apply List.filter_eq_self.mpr
    rintro ⟨point, old⟩ member
    have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    by_cases same : key = point
    · subst point
      rw [vacant] at found
      contradiction
    · simp [same]
  have order := Std.TreeMap.toList_insert_perm (t := table) (k := key) (v := coin)
  rw [keep] at order
  rw [utxoTableValue_perm order, utxoTableValue_eq_sum table, List.map_cons, List.sum_cons, Int.add_comm]

/-- Erasure removes the value of the exact selected indexed coin. Readback
uses extensional equality after reinsertion, not representation equality. -/
theorem utxoTableValue_erase {table : UtxoTable} {key : OutPoint} {coin : Utxo}
    (found : table[key]? = some coin) :
    utxoTableValue (table.erase key) = utxoTableValue table - coin.output.value := by
  have restore : utxoTableValue ((table.erase key).insert key coin) = utxoTableValue table := by
    apply utxoTableValue_ext
    intro point
    by_cases same : key = point
    · subst point
      simpa using found.symm
    · rw [lookup_insert_other _ _ same, lookup_erase_other _ same]
  rw [utxoTableValue_insert (Std.TreeMap.getElem?_erase_self (t := table) (k := key))] at restore
  omega

/-- A skipped output is determined solely by the source's syntactic exclusion
rule. Neither a lost key nor an unfulfilled script condition is counted here. -/
def skippedOutputContribution (output : Output) : Int :=
  letI : Decidable (SourceSpendable output) := by unfold SourceSpendable; infer_instance
  if SourceSpendable output then 0 else output.value

/-- Multiplicity is preserved: distinct original output occurrences with the
same amount or script contribute separately if excluded. -/
def skippedOutputsValue : List Output → Int
  | [] => 0
  | output :: outputs => skippedOutputContribution output + skippedOutputsValue outputs

theorem skippedOutputsValue_nonneg {consensus : Consensus} {outputs : List Output}
    (admitted : ∀ output ∈ outputs, SourceMoney consensus output.value) : 0 ≤ skippedOutputsValue outputs := by
  induction outputs with
  | nil => simp [skippedOutputsValue]
  | cons head tail ih =>
      have rest := ih fun output member => admitted output (List.mem_cons_of_mem _ member)
      have amount := (admitted head (by simp)).1
      by_cases eligible : SourceSpendable head
      · simpa only [skippedOutputsValue, skippedOutputContribution, ite_eq_left eligible, Int.zero_add]
          using rest
      · simpa only [skippedOutputsValue, skippedOutputContribution, ite_eq_right eligible]
          using Int.add_nonneg amount rest

/-- Each constructor erases the indexed coin selected after all earlier
spends have been erased. The checked aggregate is the exact sum removed. -/
theorem SourceResolvedInputs.inventory_value
    (resolved : SourceResolvedInputs consensus height table inputs after previous total flag) :
    utxoTableValue after = utxoTableValue table - total := by
  induction resolved with
  | empty => simp
  | spend found _ _ checked ih =>
      rw [ih, utxoTableValue_erase found.1, PoolEffects.checkedAdd_eq checked]
      omega

/-- An unrelated key is unchanged through the entire ordered input scan. -/
theorem SourceResolvedInputs.unspent_lookup
    (resolved : SourceResolvedInputs consensus height table inputs after previous total flag)
    {point : OutPoint} (unspent : ∀ input ∈ inputs, input.point ≠ point) : after[point]? = table[point]? := by
  induction resolved with
  | empty => rfl
  | @spend table input inputs after previous total flag coin amount _ _ _ _ ih =>
      rw [ih (fun spend member => unspent spend (List.mem_cons_of_mem _ member)),
        lookup_erase_other table (unspent input (by simp))]

/-- Source insertion preserves every coordinate other than an admitted output
at exactly that key. In particular a skipped ordinal never installs a coin. -/
theorem SourceOutputInsertion.untouched_lookup
    (inserted : SourceOutputInsertion tx height coinbase index table amount outputs after total)
    {point : OutPoint}
    (untouched : ∀ offset output, outputs[offset]? = some output → SourceSpendable output →
      tx.hash ≠ point.hash ∨ index + offset ≠ point.index.toNat) : after[point]? = table[point]? := by
  induction inserted with
  | empty => rfl
  | @skip index table amount output outputs after total skipped rest ih =>
      apply ih
      intro offset later selected eligible
      simpa only [Nat.add_assoc, Nat.add_comm 1 offset] using untouched (offset + 1) later selected eligible
  | @insert index table amount output outputs after total bounded eligible rest ih =>
      rw [ih (fun offset later selected keep => by
        simpa only [Nat.add_assoc, Nat.add_comm 1 offset] using untouched (offset + 1) later selected keep)]
      apply lookup_insert_other
      intro same
      rcases untouched 0 output rfl eligible with hash | idx
      · exact hash (congrArg OutPoint.hash same)
      · have indices := congrArg (fun p : OutPoint => p.index.toNat) same
        exact idx (by simpa only [Nat.add_zero, UInt32.toNat_ofNatLT] using indices)

/-- The coin table and skipped-output accumulator account for all original
outputs. Freshness witnesses each vacancy, so replacement cannot silently
lose the value of a prior entry. -/
theorem SourceOutputInsertion.inventory_value
    (inserted : SourceOutputInsertion tx height coinbase index table amount outputs after total)
    (fresh : SourceFreshOutputInsertion tx height coinbase index table outputs after) :
    utxoTableValue after + skippedOutputsValue outputs = utxoTableValue table + (total - amount) := by
  have changeValue := fresh_inventory fresh
  have sourceAmount := UtxoProvenance.insertion_amount inserted
  omega
where
  fresh_inventory {table after : UtxoTable} {index : Nat} {outputs : List Output}
      (fresh : SourceFreshOutputInsertion tx height coinbase index table outputs after) :
      utxoTableValue after + skippedOutputsValue outputs = utxoTableValue table + (outputs.map Output.value).sum := by
    induction fresh with
    | empty => simp [skippedOutputsValue]
    | skip omitted _ ih =>
        simp only [skippedOutputsValue, skippedOutputContribution, ite_eq_right omitted, List.map_cons, List.sum_cons]
        omega
    | insert _ eligible vacant _ ih =>
        rw [utxoTableValue_insert vacant] at ih
        dsimp only at ih
        simp only [skippedOutputsValue, skippedOutputContribution, ite_eq_left eligible, List.map_cons, List.sum_cons]
        omega

end Zcash.Validation.Historical
