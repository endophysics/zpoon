module

import Zcash.Chain.Historical.SelectionExec
import all Zcash.Runtime.Historical.BranchProbe
import Zcash.Runtime.Historical.Pedersen
import Zcash.Runtime.Historical.RecoveryKeys

open Lean Zcash.Chain.Historical.Branch Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical

/-- Keep the branch checker's allocation, ordered receipts and terminal vetoes.
The direct tree exchange constructs the candidate, then the selected recovery
check vetoes a contradiction in the actual receipts before publication. -/
private def localSapling (keys : Bool) (base : Backend Transport) : Backend Transport :=
  { base with authorize := fun scope receipts => do
      let calls ← base.authorize scope receipts
      let rounds ← liftM (IO.mkRef (#[] : Array Json))
      let inspect : Except MixedBlockValidation.Error MixedBlockValidation.Accepted → Transport Unit := fun result => do
        calls.inspect result
        let (decision, reached, keyRows) := match result with
          | .ok accepted =>
            if keys then Zcash.Runtime.Historical.RecoveryKeys.recover scope accepted.receipts
            else
              let (decision, reached) := Zcash.Runtime.Historical.Pedersen.recover scope accepted.receipts
              (decision, reached, #[])
          | .error (.completion .receipt) => (.ok (), #[], #[])
          | .error e =>
            -- No candidate rejection vouches for earlier positive recovery.
            -- An operational failure can also end an exact native prefix.
            let rejected := Zcash.Chain.Historical.Selection.classify (.finish e) matches .rejected
            if keys && (rejected || exactFailedPrefix scope.prepared scope.prepared.jobs calls.receipts) then
              Zcash.Runtime.Historical.RecoveryKeys.recover scope calls.receipts
            else (.ok (), #[], #[])
        let recovered := result.toOption.map (·.completion)
        let fields := if keys then [("recoveryKeyMode", toJson "local"), ("recoveryKeysLocal", .arr keyRows),
          ("saplingRecovered", .arr (((recovered.map (·.recovered)).getD []).toArray.map
            Zcash.Runtime.Historical.Protocol.recoveredJson)),
          ("ironwoodRecovered", .arr (((recovered.map (·.ironwoodRecovered)).getD []).toArray.map
            Zcash.Runtime.Historical.Protocol.recoveredJson))] else []
        let observed := Json.mkObj (fields ++ [
          ("job", toJson calls.noteJob), ("finished", toJson result.isOk),
          ("saplingTreeTrace", .arr (← (rounds.get : IO (Array Json)))), ("saplingRecoveryLocal", .arr reached)])
        liftM (IO.eprintln observed.compress)
        if let .error e := decision then throw (Failure.finish e)
      return { calls with
        sapling := fun req => liftM (Zcash.Runtime.Historical.Pedersen.exchange rounds req)
        inspect := inspect } }

public def main : List String → IO UInt32
  | sha :: blake :: native :: init :: mode :: "--local-recovery-keys" :: tail =>
    Zcash.Runtime.Historical.BranchProbe.runWith (localSapling true) (some ConcretePedersen.checkProfile)
      (sha :: blake :: native :: init :: mode :: tail)
  | args => Zcash.Runtime.Historical.BranchProbe.runWith (localSapling false) (some ConcretePedersen.checkProfile) args
