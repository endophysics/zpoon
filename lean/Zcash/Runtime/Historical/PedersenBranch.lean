module

import all Zcash.Runtime.Historical.BranchProbe
import Zcash.Runtime.Historical.Pedersen
import Zcash.Runtime.Historical.RecoveryLocal
import Zcash.Validation.Historical.ScriptLocal

open Lean Zcash.Chain.Historical.Branch Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical

/-- Check the authorized receipts before the ordinary finisher can consume
a supplied recovery answer. The Pedersen-only route retains its postflight. -/
private def localSapling (mode : Option Zcash.Runtime.Historical.RecoveryMode)
    (profile : ScriptLocal.Profile) (localSprout : Bool) (receipts : MixedBlockValidation.ReceiptMode)
    (base : Backend Transport) : Backend Transport :=
  { base with authorize := fun scope rows => do
      let calls ← base.authorize scope rows
      let (gate, pedersenRows, keyRows) :=
        match mode with
        | some selected => selected.recover scope calls.receipts receipts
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
        let fields := if profile.enabled then
          ("scriptMode", toJson profile.name) ::
          ("scriptTrace", Zcash.Runtime.Historical.ScriptTrace.traceJson calls.receipts) :: fields
          else fields
        let fields := if localSprout then
          ("sproutMode", toJson "local") ::
            (recovered.toList.map (fun completed => ("sproutCompletion",
              Zcash.Runtime.Historical.Protocol.sproutCompletionJson completed))) ++ fields
          else fields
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

public def main (args : List String) : IO UInt32 := do
  let sha :: blake :: native :: init :: mode :: options := args | return 2
  let (flags, tail) := options.span fun s =>
    ScriptLocal.isFlag s || ["--local-recovery-keys", "--local-recovery", "--local-sprout", "--local-sapling"].contains s
  -- The branch probe also accepts the proof flag. Never let it discover
  -- a different receipt policy after this recovery profile has been fixed.
  unless flags.eraseDups.length == flags.length && !tail.contains "--local-sapling" do return 2
  let localSprout := flags.contains "--local-sprout"
  let some profile := ScriptLocal.select (flags.filter ScriptLocal.isFlag) | return 2
  let recovery ← match ((flags.erase "--local-sprout").erase "--local-sapling").filter (fun s => !ScriptLocal.isFlag s) with
    | [] => pure none
    | ["--local-recovery-keys"] => pure (some Zcash.Runtime.Historical.RecoveryMode.keys)
    | ["--local-recovery"] => pure (some Zcash.Runtime.Historical.RecoveryMode.complete)
    | _ => return 2
  let proofFlags := flags.filter (· == "--local-sapling")
  let receiptMode := if proofFlags.isEmpty then MixedBlockValidation.ReceiptMode.native else .localOnly
  Zcash.Runtime.Historical.BranchProbe.runWith (localSapling recovery profile localSprout receiptMode)
    (some ConcretePedersen.checkProfile) (sha :: blake :: native :: init :: mode :: (proofFlags ++ tail)) profile localSprout
