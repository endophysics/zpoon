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
