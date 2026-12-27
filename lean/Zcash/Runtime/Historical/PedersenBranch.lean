module

import all Zcash.Runtime.Historical.BranchProbe
import Zcash.Runtime.Historical.Pedersen
import Zcash.Runtime.Historical.RecoveryLocal

open Lean Zcash.Chain.Historical.Branch Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical

/-- Check the authorized receipts before the ordinary finisher can consume
a supplied recovery answer. The Pedersen-only route retains its postflight. -/
private def localSapling (mode : Option Zcash.Runtime.Historical.RecoveryMode)
    (base : Backend Transport) : Backend Transport :=
  { base with authorize := fun scope receipts => do
      let calls ← base.authorize scope receipts
      let (gate, pedersenRows, keyRows) :=
        match mode with
        | some selected => selected.recover scope calls.receipts
        | none => (.ok (), #[], #[])
      let rounds ← liftM (IO.mkRef (#[] : Array Json))
      let inspect : Except MixedBlockValidation.Error MixedBlockValidation.Accepted → Transport Unit := fun result => do
        calls.inspect result
        let (decision, reached) := match mode, result with
          | none, .ok accepted => Zcash.Runtime.Historical.Pedersen.recover scope accepted.receipts
          | _, _ => (.ok (), pedersenRows)
        let recovered := result.toOption.map (·.completion)
        let fields := if let some selected := mode then [("recoveryKeyMode", toJson selected.name), ("recoveryKeysLocal", .arr keyRows),
          ("saplingRecovered", .arr (((recovered.map (·.recovered)).getD []).toArray.map
            Zcash.Runtime.Historical.Protocol.recoveredJson)),
          ("ironwoodRecovered", .arr (((recovered.map (·.ironwoodRecovered)).getD []).toArray.map
            Zcash.Runtime.Historical.Protocol.recoveredJson))] else []
        let observed := Json.mkObj (fields ++ [
          ("job", toJson calls.noteJob), ("finished", toJson result.isOk),
          ("saplingTreeTrace", .arr (← (rounds.get : IO (Array Json)))), ("saplingRecoveryLocal", .arr reached)])
        liftM (IO.eprintln observed.compress)
        if let .error e := decision then throw (Failure.finish e)
      if let .error e := gate then
        inspect (.error e)
        throw (Failure.finish e)
      return { calls with
        sapling := fun req => liftM (Zcash.Runtime.Historical.Pedersen.exchange rounds req)
        inspect := inspect } }

public def main : List String → IO UInt32
  | sha :: blake :: native :: init :: mode :: "--local-recovery-keys" :: tail =>
    Zcash.Runtime.Historical.BranchProbe.runWith (localSapling (some .keys)) (some ConcretePedersen.checkProfile)
      (sha :: blake :: native :: init :: mode :: tail)
  | sha :: blake :: native :: init :: mode :: "--local-recovery" :: tail =>
    Zcash.Runtime.Historical.BranchProbe.runWith (localSapling (some .complete)) (some ConcretePedersen.checkProfile)
      (sha :: blake :: native :: init :: mode :: tail)
  | args => Zcash.Runtime.Historical.BranchProbe.runWith (localSapling none) (some ConcretePedersen.checkProfile) args
