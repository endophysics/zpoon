import Zcash.Proofs

open Zcash.Transaction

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

theorem unique_supplied_difficulty (consensus : Consensus) (context : DifficultyContext)
    (left right : Option Nat) (a : SourceDifficulty consensus context left)
    (b : SourceDifficulty consensus context right) : left = right :=
  sourceDifficulty_deterministic a b
