module

import Zcash.Transaction.Exec
meta import Zcash.Transaction.Exec

open Zcash.Transaction

/-- Checks a projected coinbase layout, not raw parsing, PoW, or scripts. -/
public def main : IO Unit := do
  let accepted := checkCoinbaseLayout ⟨[⟨[nullPrevout]⟩, ⟨[ordinaryPrevout]⟩]⟩
  let rejected := checkCoinbaseLayout ⟨[⟨[nullPrevout]⟩, ⟨[nullPrevout]⟩]⟩
  unless accepted == .pass && rejected == .laterNullPrevout do
    throw <| IO.userError "projected-layout example missed an expected outcome"
  IO.println "accepted first coinbase; rejected a later null prevout"
