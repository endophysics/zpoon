module

public import Zcash.Validation.Historical.UtxoOperationsSpec
public import Zcash.Pools.Transparent.Historical.ProvenanceProofs

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Network.Historical

theorem creation_index (bounded : index < UInt32.size) :
    (creation tx height txOrdinal index coinbase output bounded).coin.point.index.toNat = index :=
  UInt32.toNat_ofNatLT

theorem resolved_provenance
    (source : SourceResolvedInputs consensus height table inputs after previous total flag)
    (inv : Inventory events table) (txOrdinal inputOrdinal : Nat) :
    ∃ afterTrace coins, Resolve consensus height txOrdinal inputOrdinal events inputs afterTrace coins ∧
      Inventory afterTrace after ∧ coins.map (fun origin => origin.coin.output) = previous := by
  induction source generalizing events inputOrdinal with
  | empty => exact ⟨events, [], .empty _ _, inv, rfl⟩
  | @spend table input inputs after previous total spentCoinbase utxo amount found mature rest _ ih =>
      obtain ⟨origin, live, key, full⟩ := (inv.lookup _ _).mp found.1
      obtain ⟨trace, coins, resolve, final, outputs⟩ :=
        ih (inv.erase live ⟨height, txOrdinal, inputOrdinal⟩ |> fun cut => key ▸ cut) (inputOrdinal + 1)
      exact ⟨trace, origin :: coins, .spend live key (full ▸ mature) resolve, final,
        by simp [full, outputs]⟩

theorem insertion_provenance
    (source : SourceFreshOutputInsertion tx height coinbase index table outputs after)
    (inv : Inventory events table) (txOrdinal : Nat) :
    ∃ afterTrace, Insert tx height txOrdinal coinbase index events outputs afterTrace ∧
      Inventory afterTrace after := by
  induction source generalizing events with
  | empty => exact ⟨events, .empty _ _, inv⟩
  | skip omitted _ ih =>
      obtain ⟨trace, insert, final⟩ := ih inv
      exact ⟨trace, .skip omitted insert, final⟩
  | @insert index table output outputs after bounded eligible fresh rest ih =>
      let origin := creation tx height txOrdinal index coinbase output bounded
      obtain ⟨trace, insert, final⟩ := ih (inv.insert (origin := origin) fresh)
      refine ⟨trace, .insert bounded eligible ?_ insert, final⟩
      intro a live same
      have found := (inv.lookup _ _).mpr ⟨a, live, same, rfl⟩
      rw [show table[(creation tx height txOrdinal index coinbase output bounded).coin.point]? = none from fresh] at found
      contradiction

theorem Resolve.length (resolved : Resolve consensus height txOrdinal index before inputs after coins) :
    coins.length = inputs.length := by
  induction resolved with
  | empty => rfl
  | spend _ _ _ _ ih => simp [ih]

theorem Resolve.live_before
    (resolved : Resolve consensus height txOrdinal index before inputs after coins)
    (live : Live after origin) : Live before origin := by
  induction resolved with
  | empty => exact live
  | spend _ _ _ _ ih => exact (ih live).1

/-- The selected coin was live at the cut reached by resolving exactly the earlier inputs. -/
theorem Resolve.input_at
    (resolved : Resolve consensus height txOrdinal index before inputs after coins)
    (inputAt : inputs[offset]? = some input) (coinAt : coins[offset]? = some origin) :
    ∃ cut, Resolve consensus height txOrdinal index before (inputs.take offset) cut (coins.take offset) ∧
      Live cut origin ∧ origin.coin.point = input.point ∧ SourceMature consensus height origin.coin := by
  induction resolved generalizing offset with
  | empty => simp at inputAt
  | @spend index trace head inputs after coins chosen live key mature rest ih =>
      cases offset with
      | zero =>
          simp at inputAt coinAt
          subst input
          subst origin
          exact ⟨trace, .empty _ _, live, key, mature⟩
      | succ offset =>
          obtain ⟨cut, earlier, selected, point, mat⟩ := ih (by simpa using inputAt) (by simpa using coinAt)
          exact ⟨cut, .spend live key mature earlier, selected, point, mat⟩

theorem Insert.live_origin
    (inserted : Insert tx height txOrdinal coinbase index before outputs after)
    (live : Live after origin) : Live before origin ∨
      ∃ offset output, ∃ bounded : index + offset < UInt32.size, outputs[offset]? = some output ∧
        SourceSpendable output ∧ origin = creation tx height txOrdinal (index + offset) coinbase output bounded := by
  induction inserted with
  | empty => exact Or.inl live
  | @skip index trace head outputs after omitted rest ih =>
      rcases ih live with old | ⟨offset, output, bounded, found, eligible, eq⟩
      · exact Or.inl old
      · have idx : index + (offset + 1) = (index + 1) + offset := by omega
        exact Or.inr ⟨offset + 1, output, idx ▸ bounded, found, eligible, by simpa only [idx] using eq⟩
  | @insert index trace head outputs after bounded eligible fresh rest ih =>
      rcases ih live with (same | old) | ⟨offset, output, bound, found, keep, eq⟩
      · exact Or.inr ⟨0, _, bounded, rfl, eligible, same⟩
      · exact Or.inl old
      · have idx : index + (offset + 1) = (index + 1) + offset := by omega
        exact Or.inr ⟨offset + 1, output, idx ▸ bound, found, keep, by simpa only [idx] using eq⟩

theorem resolved_deterministic
    (a : SourceResolvedInputs consensus height table inputs after previous total flag)
    (b : SourceResolvedInputs consensus height table inputs after' previous' total' flag') :
    after = after' ∧ previous = previous' ∧ total = total' ∧ flag = flag' := by
  induction a generalizing after' previous' total' flag' with
  | empty => cases b; exact ⟨rfl, rfl, rfl, rfl⟩
  | @spend table input inputs after previous total flag utxo amount found mature rest sum ih =>
      cases b with
      | spend found' _ rest' sum' =>
          have full := Option.some.inj (found.1.symm.trans found'.1)
          cases full
          obtain ⟨rfl, rfl, rfl, rfl⟩ := ih rest'
          exact ⟨rfl, rfl, Option.some.inj (sum.symm.trans sum'), rfl⟩

theorem insertion_deterministic
    (ordinary : SourceOutputInsertion tx height coinbase index table amount outputs after total)
    (fresh : SourceFreshOutputInsertion tx height coinbase index table outputs after') : after = after' := by
  induction ordinary generalizing after' with
  | empty => cases fresh; rfl
  | skip omitted _ ih =>
      cases fresh with
      | skip _ rest => exact ih rest
      | insert _ eligible _ _ => exact (omitted eligible).elim
  | insert _ eligible _ ih =>
      cases fresh with
      | skip omitted _ => exact (omitted eligible).elim
      | insert _ _ _ rest => exact ih rest

theorem insertion_amount
    (ordinary : SourceOutputInsertion tx height coinbase index table amount outputs after total) :
    total = amount + (outputs.map Output.value).sum := by
  induction ordinary with
  | empty => simp
  | skip _ _ ih | insert _ _ _ ih => simp [ih, Int.add_assoc]

theorem Resolve.member_live_before
    (resolved : Resolve consensus height txOrdinal index before inputs after coins)
    (mem : origin ∈ coins) : Live before origin := by
  induction resolved with
  | empty => simp at mem
  | spend live _ _ _ ih =>
      rcases List.mem_cons.mp mem with rfl | tail
      · exact live
      · exact (ih tail).1

theorem Resolve.live_unique
    (resolved : Resolve consensus height txOrdinal index before inputs after coins)
    (unique : LiveUnique before) : LiveUnique after :=
  fun _ _ ha hb key => unique (resolved.live_before ha) (resolved.live_before hb) key

theorem Resolve.deterministic
    (a : Resolve consensus height txOrdinal index before inputs after coins)
    (b : Resolve consensus height txOrdinal index before inputs after' coins')
    (unique : LiveUnique before) : after = after' ∧ coins = coins' := by
  induction a generalizing after' coins' with
  | empty => cases b; exact ⟨rfl, rfl⟩
  | @spend index trace input inputs after coins origin live key mature rest ih =>
      cases b with
      | spend live' key' _ rest' =>
          have eq := unique live live' (key.trans key'.symm)
          cases eq
          obtain ⟨rfl, rfl⟩ := ih rest' (fun _ _ ha hb same => unique ha.1 hb.1 same)
          exact ⟨rfl, rfl⟩

theorem Insert.live_unique
    (inserted : Insert tx height txOrdinal coinbase index before outputs after)
    (unique : LiveUnique before) : LiveUnique after := by
  induction inserted with
  | empty => exact unique
  | skip _ _ ih => exact ih unique
  | insert _ _ fresh _ ih =>
      apply ih
      intro a b ha hb key
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact (fresh b hb key.symm).elim
      · exact (fresh a ha key).elim
      · exact unique ha hb key

theorem Insert.deterministic
    (a : Insert tx height txOrdinal coinbase index before outputs after)
    (b : Insert tx height txOrdinal coinbase index before outputs after') : after = after' := by
  induction a generalizing after' with
  | empty => cases b; rfl
  | skip omitted _ ih =>
      cases b with
      | skip _ rest => exact ih rest
      | insert _ eligible _ _ => exact (omitted eligible).elim
  | insert _ eligible _ _ ih =>
      cases b with
      | skip omitted _ => exact (omitted eligible).elim
      | insert _ _ _ rest => exact ih rest

/-- The final cut removes exactly the selected occurrences, and no others. -/
theorem Resolve.live_iff
    (resolved : Resolve consensus height txOrdinal index before inputs after coins) :
    Live after origin ↔ Live before origin ∧ origin ∉ coins := by
  induction resolved with
  | empty => simp
  | spend _ _ _ _ ih =>
      rw [ih]
      simp only [Live, List.mem_cons, not_or]
      exact and_assoc

theorem Insert.live_after
    (inserted : Insert tx height txOrdinal coinbase index before outputs after)
    (live : Live before origin) : Live after origin := by
  induction inserted with
  | empty => exact live
  | skip _ _ ih => exact ih live
  | insert _ _ _ _ ih => exact ih (Or.inr live)

theorem Resolve.input_at_exists
    (resolved : Resolve consensus height txOrdinal index before inputs after coins)
    (inputAt : inputs[offset]? = some input) :
    ∃ origin cut, coins[offset]? = some origin ∧
      Resolve consensus height txOrdinal index before (inputs.take offset) cut (coins.take offset) ∧
      Live cut origin ∧ origin.coin.point = input.point ∧ SourceMature consensus height origin.coin := by
  have bound : offset < coins.length := by
    rw [resolved.length]
    exact (List.getElem?_eq_some_iff.mp inputAt).1
  have coinAt := List.getElem?_eq_getElem bound
  obtain ⟨cut, witness⟩ := resolved.input_at inputAt coinAt
  exact ⟨coins[offset], cut, coinAt, witness⟩

/-- Every eligible serialized output is installed, even when its value is zero. -/
theorem Insert.output_at
    (inserted : Insert tx height txOrdinal coinbase index before outputs after)
    (outputAt : outputs[offset]? = some output) (eligible : SourceSpendable output) :
    ∃ bounded : index + offset < UInt32.size,
      Live after (creation tx height txOrdinal (index + offset) coinbase output bounded) := by
  induction inserted generalizing offset with
  | empty => simp at outputAt
  | @skip index trace head outputs after omitted rest ih =>
      cases offset with
      | zero =>
          simp at outputAt
          subst output
          exact (omitted eligible).elim
      | succ offset =>
          have idx : index + (offset + 1) = (index + 1) + offset := by omega
          simpa only [idx] using ih (by simpa using outputAt)
  | @insert index trace head outputs after bounded keep fresh rest ih =>
      cases offset with
      | zero =>
          simp at outputAt
          subst output
          exact ⟨bounded, rest.live_after (Or.inl rfl)⟩
      | succ offset =>
          have idx : index + (offset + 1) = (index + 1) + offset := by omega
          simpa only [idx] using ih (by simpa using outputAt)

theorem Inventory.indexed (inventory : Inventory trace table) : SourceUtxoIndex table := by
  intro key coin found
  obtain ⟨origin, _, point, rfl⟩ := (inventory.lookup key coin).mp found
  exact point

theorem Resolve.live_other
    (resolved : Resolve consensus height txOrdinal index before inputs after coins)
    (different : ∀ selected ∈ coins, origin.coin.point ≠ selected.coin.point) :
    Live after origin ↔ Live before origin :=
  resolved.live_iff.trans
    ⟨And.left, fun live => ⟨live, fun member => different origin member rfl⟩⟩

theorem Insert.live_other
    (inserted : Insert tx height txOrdinal coinbase index before outputs after)
    (different : origin.coin.point.hash ≠ tx.hash) : Live after origin ↔ Live before origin := by
  refine ⟨fun live => ?_, inserted.live_after⟩
  rcases inserted.live_origin live with old | ⟨_, _, _, _, _, eq⟩
  · exact old
  · exact (different (congrArg (fun a : Creation => a.coin.point.hash) eq)).elim

end Zcash.Validation.Historical.UtxoProvenance
