module

public import Zcash.Proofs

public section

open Zcash.Transaction

-- Use ordinary public reduction, the exported equality instance and the
-- named specification theorem without privileged implementation access.
example : checkCoinbaseLayout ⟨[]⟩ = .noTransactions := rfl
example : (LayoutResult.pass == LayoutResult.pass) = true := by decide
example : checkCoinbaseLayout ⟨[]⟩ = .noTransactions := checkCoinbaseLayout_empty.1

/-- Acceptance of a projected block entails the existence of a first
transaction with exactly one null outpoint. -/
theorem accepted_has_coinbase (block : BlockView)
    (accepted : checkCoinbaseLayout block = .pass) :
    ∃ first rest, block.transactions = first :: rest ∧ CoinbaseTransaction first := by
  obtain ⟨first, rest, shape, coinbase, _⟩ :=
    (checkCoinbaseLayout_accept_iff block).mp accepted
  exact ⟨first, rest, shape, coinbase⟩

open Zcash.Network.Historical (Consensus)
open Zcash.Header.Historical

/-- The consumer can move in either direction without unfolding the
calculator or using a worker or a native library. -/
theorem difficulty_round_trip (input : DifficultyInput) (consensus : Consensus) (result : Option Nat) :
    input.calculate consensus = result ↔ SourceDifficulty consensus input.sourceContext result :=
  ⟨fun bits => bits ▸ input.calculate_sound consensus, input.calculate_complete consensus⟩

/-- Provenance is sufficient to use the cached calculator as a theorem about
the complete supplied chronology; it does not certify that chronology. -/
theorem difficulty_full_history_round_trip (input : DifficultyInput) (consensus : Consensus)
    (history : List Zcash.Validation.Historical.HeaderRecord) (result : Option Nat)
    (provenance : input.sourceContext.DerivedFrom history)
    (capacity :
      sourceAveragingWindow consensus (input.parentHeight + 1) + medianTimeWindow ≤
        historicalHeaderCapacity) :
    input.calculate consensus = result ↔
      SourceDifficulty consensus { input.sourceContext with ancestors := history } result :=
  input.calculate_derivedFrom_iff consensus history result provenance capacity

/-- A validated deployment supplies the legacy/NU7 capacity fact, leaving a
consumer only the cache provenance rather than an executable or ancestry
premise. -/
theorem configured_difficulty_full_history_round_trip (input : DifficultyInput)
    (profile : Zcash.Network.Historical.Profile)
    (history : List Zcash.Validation.Historical.HeaderRecord) (result : Option Nat)
    (provenance : input.sourceContext.DerivedFrom history)
    (valid : Zcash.Network.Historical.validDeployment profile = true) :
    input.calculate profile.consensus = result ↔
      SourceDifficulty profile.consensus
        { input.sourceContext with ancestors := history } result :=
  difficulty_full_history_round_trip input profile.consensus history result provenance
    (validDeployment_sourceAveragingWindow_fits_capacity profile (input.parentHeight + 1) valid)

theorem unique_supplied_difficulty (consensus : Consensus) (context : DifficultyContext)
    (left right : Option Nat) (a : SourceDifficulty consensus context left)
    (b : SourceDifficulty consensus context right) : left = right :=
  sourceDifficulty_deterministic a b
