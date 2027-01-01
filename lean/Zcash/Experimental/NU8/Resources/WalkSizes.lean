module

public import Zcash.Experimental.NU8.Resources.WalkCoins

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.WalkSizes

open Zcash.Experimental.NU8 Zcash.Types Zcash.Network.Historical

/-- Import never retains more table entries than the supplied parent list. -/
theorem load_size (co : Consensus) (cut : Fees.Cut)
    (entries : List (OutPoint × Coins.Coin)) (t : Coins.Table)
    (result : Coins.load co cut entries = .ok t) : t.size ≤ entries.length := by
  induction entries generalizing t with
  | nil =>
    simp [Coins.load] at result
    subst t
    simp
  | cons entry entries ih =>
    rcases entry with ⟨key, coin⟩
    by_cases valid : Coins.LocalEntry co cut key coin
    · cases rest : Coins.load co cut entries with
      | error e => simp [Coins.load, valid, rest, bind, Except.bind] at result
      | ok table =>
        by_cases fresh : table[key]? = none
        · have result' : table.insert key coin = t := by
            simpa [Coins.load, valid, rest, fresh, bind, Except.bind, pure, Except.pure] using result
          subst t
          have bound := ih table rest
          have added := Std.TreeMap.size_insert_le (t := table) (k := key) (v := coin)
          simp only [List.length_cons]
          omega
        · simp [Coins.load, valid, rest, fresh, bind, Except.bind] at result
    · simp [Coins.load, valid] at result

/-- Installation inserts at most one key per source output, even when keys
collide. Failed installations have no resulting table to bound. -/
theorem install_size (h : Nat) (f : Coins.Frame) (i : Nat)
    (outputs : List Coins.Payload) (t u : Coins.Table)
    (result : Coins.install h f i outputs t = .ok u) :
    u.size ≤ t.size + outputs.length := by
  induction outputs generalizing i t with
  | nil => simp [Coins.install] at result; subst u; simp
  | cons output outputs ih =>
    by_cases eligible : Coins.Eligible output
    · by_cases fits : i < UInt32.size
      · have result' : Coins.install h f (i + 1) outputs
              (t.insert (Coins.coinAt h f (.ofNatLT i fits) output).point
                (Coins.coinAt h f (.ofNatLT i fits) output)) = .ok u := by
          simpa [Coins.install, eligible, fits] using result
        have bound := ih (i + 1) _ result'
        have added := Std.TreeMap.size_insert_le (t := t)
          (k := (Coins.coinAt h f (.ofNatLT i fits) output).point)
          (v := Coins.coinAt h f (.ofNatLT i fits) output)
        simp only [List.length_cons]
        omega
      · simp [Coins.install, eligible, fits] at result
    · have result' : Coins.install h f (i + 1) outputs t = .ok u := by
        simpa [Coins.install, eligible] using result
      have bound := ih (i + 1) t result'
      simp only [List.length_cons]
      omega

/-- Every successful consumption erases keys only. -/
theorem consume_size (co : Consensus) (h tx index : Nat) (inputs : List Coins.Input)
    (t u : Coins.Table) (cs : List Coins.Coin)
    (result : Coins.consume co h tx index t inputs = .ok (u, cs)) : u.size ≤ t.size := by
  induction inputs generalizing index t cs with
  | nil =>
    simp [Coins.consume] at result
    rcases result with ⟨rfl, rfl⟩
    exact Nat.le_refl _
  | cons input inputs ih =>
    by_cases nonnull : input.point.isNull = false
    · cases found : t[input.point]? with
      | none => simp [Coins.consume, Fees.enforce, Fees.need, nonnull, found, bind, Except.bind] at result
      | some coin =>
        by_cases matched : Coins.Matched input coin
        · by_cases mature : coin.coinbase = false ∨ coin.created + co.subsidy.coinbaseMaturity ≤ h
          · cases rest : Coins.consume co h tx (index + 1) (t.erase input.point) inputs with
            | error e => simp [Coins.consume, Fees.enforce, Fees.need, nonnull, found, matched,
                mature, rest, bind, Except.bind] at result
            | ok pair =>
              rcases pair with ⟨mid, spent⟩
              simp [Coins.consume, Fees.enforce, Fees.need, nonnull, found, matched,
                mature, rest, bind, Except.bind] at result
              rcases result with ⟨rfl, rfl⟩
              exact Nat.le_trans (ih _ _ _ rest) Std.TreeMap.size_erase_le
          · simp [Coins.consume, Fees.enforce, Fees.need, nonnull, found, matched,
              mature, bind, Except.bind] at result
        · simp [Coins.consume, Fees.enforce, Fees.need, nonnull, found, matched,
            bind, Except.bind] at result
    · simp [Coins.consume, Fees.enforce, nonnull, bind, Except.bind] at result

/-- The final table of a successful walk has at most the initial table size
plus the output slots selected from the original occurrence list. -/
theorem walk_size (co : Consensus) (h : Nat)
    (read : Coins.Occurrence → Except Coins.FrameError Coins.Frame) (parent : Coins.Ids)
    (i : Nat) (seen : Coins.Ids) (t u : Coins.Table) (xs : List Coins.Occurrence)
    (rows : List Coins.Resolved)
    (result : Coins.walk co h read parent i seen t xs = .ok (rows, u)) :
    u.size ≤ t.size + WalkCoins.slots read xs := by
  induction xs generalizing i seen t rows with
  | nil =>
    simp [Coins.walk] at result
    rcases result with ⟨rfl, rfl⟩
    simp [WalkCoins.slots]
  | cons x xs ih =>
    simp only [Coins.walk] at result
    by_cases ordinal : x.ordinal = i
    · cases source : read x with
      | error e => simp [Fees.enforce, ordinal, source, bind, Except.bind, Except.mapError] at result
      | ok f =>
        simp only [source, Except.mapError] at result
        by_cases duplicate : f.txid ∈ seen
        · simp [Coins.walk, Fees.enforce, ordinal, source, duplicate, bind, Except.bind] at result
        · by_cases overwrite : f.txid ∈ parent
          · simp [Coins.walk, Fees.enforce, ordinal, source, duplicate, overwrite, bind, Except.bind] at result
          · by_cases shape : Coins.Shape i f
            · by_cases domain : Coins.OutputDomain co f
              · cases consumed : Coins.consume co h i 0 t f.inputs with
                | error e =>
                  simp [Coins.walk, Fees.enforce, ordinal, source, duplicate, overwrite,
                    shape, domain, consumed, bind, Except.bind] at result
                | ok pair =>
                  rcases pair with ⟨mid, spent⟩
                  by_cases policy : Coins.SpendPolicy co ⟨f, spent⟩
                  · cases installed : Coins.install h f 0 f.outputs mid with
                    | error e =>
                      simp [Coins.walk, Fees.enforce, ordinal, source, duplicate, overwrite,
                        shape, domain, consumed, policy, installed, bind, Except.bind] at result
                    | ok next =>
                      cases tail : Coins.walk co h read parent (i + 1) (seen.insert f.txid) next xs with
                      | error e =>
                        simp [Coins.walk, Fees.enforce, ordinal, source, duplicate, overwrite,
                          shape, domain, consumed, policy, installed, tail, bind, Except.bind] at result
                      | ok pair =>
                        rcases pair with ⟨rs, last⟩
                        simp [Coins.walk, Fees.enforce, ordinal, source, duplicate, overwrite,
                          shape, domain, consumed, policy, installed, tail, bind, Except.bind] at result
                        rcases result with ⟨_, rfl⟩
                        have c := consume_size co h i 0 f.inputs t mid spent consumed
                        have ins := install_size h f 0 f.outputs mid next installed
                        have nextBound := ih (i + 1) (seen.insert f.txid) next rs tail
                        simp only [WalkCoins.slots, source]
                        change u.size ≤ t.size +
                          ((2 * f.inputs.length + f.outputs.length) + WalkCoins.slots read xs)
                        omega
                  · simp [Coins.walk, Fees.enforce, ordinal, source, duplicate, overwrite,
                      shape, domain, consumed, policy, bind, Except.bind] at result
              · simp [Coins.walk, Fees.enforce, ordinal, source, duplicate, overwrite,
                  shape, domain, bind, Except.bind] at result
            · simp [Coins.walk, Fees.enforce, ordinal, source, duplicate, overwrite,
                shape, bind, Except.bind] at result
    · simp [Coins.walk, Fees.enforce, ordinal, bind, Except.bind] at result

/-- Composed import-and-walk cardinality bound, parameterized only by the
supplied parent entries and source-selected occurrence slots. -/
theorem loaded_size (co : Consensus) (cut : Fees.Cut)
    (read : Coins.Occurrence → Except Coins.FrameError Coins.Frame)
    (parent : Coins.Parent) (xs : List Coins.Occurrence)
    (rows : List Coins.Resolved) (u : Coins.Table)
    (result : (WalkCoins.loaded co cut read parent xs).result = .ok (rows, u)) :
    u.size ≤ parent.entries.length + WalkCoins.slots read xs := by
  rw [WalkCoins.loaded_result] at result
  cases h : Coins.load co cut parent.entries with
  | error e => simp [h, bind, Except.bind] at result
  | ok t =>
    have w : Coins.walk co cut.height read (Coins.retainedIds parent) 0 ∅ t xs =
        .ok (rows, u) := by simpa [h, bind, Except.bind] using result
    have a := load_size co cut parent.entries t h
    have b := walk_size co cut.height read (Coins.retainedIds parent) 0 ∅ t u xs rows w
    omega

end Zcash.Experimental.NU8.Resources.WalkSizes
