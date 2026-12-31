module

public import Zcash.Runtime.Historical.BranchRuntime
public import Zcash.Runtime.Historical.Pedersen
public import Zcash.Runtime.Historical.RecoveryLocal

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open Lean Zcash.Chain.Historical.Branch Zcash.Validation.Historical

/-- Run as the post-state decorator: the selected recovery gate consumes
exactly the rows the finisher receives, including any locally produced tree
rows. A terminal refusal still permits checking earlier reached recovery.
Without a selected recovery mode, keep the Pedersen-only postflight. -/
def withPedersenChecks (mode : Option RecoveryMode) (profile : ScriptLocal.Profile) (localSprout : Bool)
    (selection : MixedBlockValidation.ReceiptMode) (base : Backend Transport) : Backend Transport :=
  { base with authorize := fun scope rows => do
      let calls ← base.authorize scope rows
      let (gate, pedersenRows, keyRows) :=
        match mode with
        | some selected => selected.recover scope calls.receipts selection
        | none => (.ok (), #[], #[])
      let rounds ← liftM (IO.mkRef (#[] : Array Json))
      let inspect : Except MixedBlockValidation.Error MixedBlockValidation.Accepted → Transport Unit := fun result => do
        calls.inspect result
        let (decision, reached) := match mode, result with
          | none, .ok accepted => Pedersen.recover scope accepted.receipts
          | _, _ => (.ok (), pedersenRows)
        let recovered := result.toOption.map (·.completion)
        let fields := if let some selected := mode then [
          ("recoveryKeyMode", toJson selected.name), ("recoveryKeysLocal", .arr keyRows),
          ("saplingRecovered", .arr (((recovered.map (·.recovered)).getD []).toArray.map Protocol.recoveredJson)),
          ("ironwoodRecovered", .arr (((recovered.map (·.ironwoodRecovered)).getD []).toArray.map Protocol.recoveredJson))]
          else []
        let fields := if profile.enabled then
          ("scriptMode", toJson profile.name) :: ("scriptTrace", ScriptTrace.traceJson calls.receipts) :: fields
          else fields
        let fields := if localSprout then
          ("sproutMode", toJson "local") ::
            (recovered.toList.map (fun completed => ("sproutCompletion", Protocol.sproutCompletionJson completed))) ++ fields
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
        sapling := fun req => liftM (Pedersen.exchange rounds req)
        inspect := inspect } }

end Zcash.Runtime.Historical.BranchProbe
