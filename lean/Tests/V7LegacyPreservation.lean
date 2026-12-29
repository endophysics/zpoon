module
import Tests.HistoricalSourceDomain
import Zcash.Experimental.NU8.Policy.Preflight
import Zcash.Validation.Historical.MixedBlockValidationExec
meta import Tests.HistoricalSourceDomain
meta import Zcash.Experimental.NU8.Policy.Preflight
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

open Zcash.Experimental.NU8 in
/-- Well-framed old transactions are refused by NU8 policy before any proof
or signature check. In particular raw unflagged 7 is effective V2, not V7. -/
private def checkRetired : IO Unit := do
  let alias := ByteArray.mk #[7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let sprout := ByteArray.mk (#[4, 0, 0, 0x80, 0x85, 0x20, 0x2f, 0x89] ++
    Array.replicate 20 0 ++ #[1] ++ Array.replicate (1698 + 96) 0)
  let whole (bytes : ByteArray) : Cursor := ⟨bytes, 0, bytes.size⟩
  let .ok (.old (.legacy (.effectiveV2 view)), endOfAlias) := Block.Wire.decodeTxPrefix (whole alias)
    | throw (IO.userError "raw legacy 7 did not select the effective V2 body")
  unless view.version.original == 7 && endOfAlias.position == alias.size do
    throw (IO.userError "legacy 7 was rewritten or truncated")
  let .ok (.old (.v4 view), endOfSprout) := Block.Wire.decodeTxPrefix (whole sprout)
    | throw (IO.userError "V4 JoinSplit did not frame")
  unless view.joinSplits.length == 1 && endOfSprout.position == sprout.size do
    throw (IO.userError "V4 JoinSplit fixture did not include one complete description")
  let base := nu8Parent.profile.consensus
  let profile := { nu8Parent.profile with
    profileSha256 := String.ofList (List.replicate 64 '0')
    consensus := { base with
      pow := { base.pow with powLimit := 2^240 }
      subsidy := { base.subsidy with founders := #[⟨"unused", .empty⟩] } } }
  let deployment : Policy.Deployment :=
    { retained := { Policy.Retained.ofState nu8Parent with profile, history := some 0 } }
  for (label, tx) in [("raw-unflagged-7", alias), ("v4-joinsplit", sprout)] do
    let block := ByteArray.mk (Array.replicate 140 0 ++ #[0, 1]) ++ tx
    match Policy.preflight deployment ⟨whole block, 0, 1, 2000⟩ with
    | .error (.preflight "format") => IO.println s!"{label}-600:preflight=format"
    | .error (.preflight reason) => throw (IO.userError s!"{label}: wrong NU8 preflight refusal {reason}")
    | .error (.selection reason) => throw (IO.userError s!"{label}: fixture profile/parent refusal {reason.code}")
    | _ => throw (IO.userError s!"{label}: missing NU8 format refusal")

#eval checkRetired
