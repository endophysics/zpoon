module
import Tests.HistoricalSourceDomain
import Zcash.Validation.Historical.MixedBlockValidationExec
meta import Tests.HistoricalSourceDomain
meta import Zcash.Validation.Historical.MixedBlockValidationExec

open Zcash.Encoding.Fields Zcash.Validation.Historical
open Tests.HistoricalSourceDomain (nu8Parent)

private def stable (v6 : Bool) : ByteArray :=
  if v6 then ByteArray.mk #[6,0,0,128,152,182,132,216,227,23,70,55] ++ ⟨Array.replicate 14 0⟩
  else ByteArray.mk #[5,0,0,128,10,39,167,38,180,208,214,194] ++ ⟨Array.replicate 13 0⟩

private def unexpected (input : ByteArray) : Zcash.Primitives.Sha256.Digest :=
  dbgTrace s!"unexpected digest {input.size}" fun _ => ⟨⟨Array.replicate 32 0⟩, by decide⟩

private def check (v6 : Bool) : IO Unit := do
  let block := (ByteArray.mk (Array.replicate 140 0)) ++ ByteArray.mk #[0,1] ++ stable v6
  let cursor : Cursor := ⟨block, 0, block.size⟩
  let .ok plan := MixedBlockProjection.planExact cursor
    | throw (IO.userError "framing prerequisite failed")
  if v6 then
    let [.v6 _ _] := plan.transactions | throw (IO.userError "not V6 only")
  else
    let [.v5 _ _] := plan.transactions | throw (IO.userError "not V5 only")
  for height in [599, 600] do
    let parent := { nu8Parent with height := height }
    let .error (.prepare (.unsupported .nu8)) :=
        MixedBlockValidation.prepare unexpected (fun _ => unexpected) parent cursor 0
      | throw (IO.userError "pure capability refusal failed")
    let .error (.prepare (.unsupported .nu8)) :=
        MixedBlockValidation.prepareExactM (m := Id) (fun _ => []) (fun _ => []) 0 parent cursor 0
      | throw (IO.userError "staged capability refusal failed")
    IO.println s!"{if v6 then "v6" else "v5"}-{height + 1}:pure=unsupportedNu8:staged=unsupportedNu8"

#eval check false
#eval check true
