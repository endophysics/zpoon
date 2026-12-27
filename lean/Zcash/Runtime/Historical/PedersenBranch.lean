module

import all Zcash.Runtime.Historical.BranchProbe
import Zcash.Runtime.Historical.Pedersen

open Lean Zcash.Chain.Historical.Branch Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical

/-- Keep the branch checker's allocation, ordered receipts and terminal vetoes.
The direct tree exchange constructs the candidate, then local Gd/Commit check
its actual accepted receipts before `validateM` may return a checked edge. -/
private def localSapling (base : Backend Transport) : Backend Transport :=
  { base with authorize := fun scope receipts => do
      let calls ← base.authorize scope receipts
      let rounds ← liftM (IO.mkRef (#[] : Array Json))
      let inspect : Except MixedBlockValidation.Error MixedBlockValidation.Accepted → Transport Unit := fun result => do
        calls.inspect result
        let (decision, reached) := match result with
          | .ok accepted => Zcash.Runtime.Historical.Pedersen.recover scope accepted.receipts
          | .error _ => (.ok (), #[])
        let observed := Json.mkObj [
          ("job", toJson calls.noteJob), ("finished", toJson result.isOk),
          ("saplingTreeTrace", .arr (← (rounds.get : IO (Array Json)))), ("saplingRecoveryLocal", .arr reached)]
        liftM (IO.eprintln observed.compress)
        if let .error e := decision then throw (Failure.finish e)
      return { calls with
        sapling := fun req => liftM (Zcash.Runtime.Historical.Pedersen.exchange rounds req)
        inspect := inspect } }

public def main : List String → IO UInt32 :=
  Zcash.Runtime.Historical.BranchProbe.runWith localSapling (some ConcretePedersen.checkProfile)
