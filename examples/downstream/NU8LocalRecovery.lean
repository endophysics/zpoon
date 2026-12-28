module

import Zcash.Experimental.NU8.Acceptance.LocalRecovery
import Zcash.Pools.Orchard.WireV5.Exec
meta import Zcash.Experimental.NU8.Acceptance.LocalRecovery
meta import Zcash.Pools.Orchard.WireV5.Exec

open Zcash.Experimental.NU8 Acceptance Zcash.Pools.Orchard
open Zcash.Validation.Historical (RecoveredOutput)

/-- An installed output is read at the same Action ordinal and from the
same ledger as the checked funding settlement. -/
example {m q s build c w r a trees mmr} {i : Nat} {action : WireV5.Action.View}
    (accepted : Transition (LocalRecovery.meaning m) q s build c w r a trees mmr)
    (atIndex : (Economics.recoveryJob c.prepared).actions[i]? = some action) :
    ∃ (out : RecoveredOutput) (note : Recovery.Note),
      a.ledger.replies.recoveredOutputs[i]? = some out ∧ out.recipient = note.diversifier ++ note.pkd ∧
      out.value = Int.ofNat note.value ∧ out.plaintextVersion = 3 ∧ note.memo.size = 512 ∧
      Economics.Settlement q.before.profile q.before.parent.economics c.schedule
        c.prepared.proposal.rows c.prepared.proposal.economics := by
  obtain ⟨_,_,_,out,note,_,_,_,_,_,readBack,_,_,memo,recipient,value,version,settled⟩ :=
    LocalRecovery.occurrence_at accepted (LocalRecoverySource.extracted accepted.economic.ready.policy) atIndex
  exact ⟨out,note,readBack,recipient,value,version,memo,settled⟩

-- Original V7 coinbase, configured-regtest NU8, height 602. This is ordinal
-- zero, block bytes [1587,2407) of SHA-256
-- 3e8d4f9c5aeed5f01a10b10e3931517aa30db9f12139cbc619f05edd98de69bb.
-- The slice below alone is not a block acceptance witness.
private def actionHex : String :=
  "e7b98a4af677e5c29dd4634b24ae9404e619cb817c7bcfa569d61882b90950979ffb667f726bd76ccbf9e06cead1e434e23d1eae327d9e5a5f9db572fc01372a" ++
  "9c80bbb843c6a830ab64a3fd5972df2b7be1ccea48961d3218627faa590f34a0cb9b1e4f71c05def8d97518a2b340653a3955b5174222fe90030c2efba6bd034" ++
  "05ededc0caec92a03b4395c1be96f5f91a15d4bb60ed00dd4fabbd3189523f17f867026c35474d1be5a2c02b94fed88aa348d985dcba35c3e1d8d7e9806dd829" ++
  "41d6d6db61121c26457e21afc071a932bba7dfa8562728731dd9ec87115a7b40424943dd756956e79b20dd8db3c5e5ed23963c366ed61ea03dd4a1a50e1be443" ++
  "571efd8d1063dc2dcacaa2abdbebc1c2f99f7b4fe70c3d3b8395ca72e2af3705869d01fc63b2fcc27a9d7ce3cfc680e16c12c0e6625ba478e13ab7c667ff8fb8" ++
  "0b929aabefd488663fd6c16721b5aa8a91f90c15d1b3a158bc93c32f516355bac41339b086b07fa2525dbe8ac517c71e536e0a0db2eb6fa4ab7420eab02826ec" ++
  "1b47614ce1cd150cfbf15cd8f4c082e3581f0326d5b6f214f89a4686b2e04a593369e24f81ef59639f08a8b3cc1f8011f54a2ceeaaf47d2a4be3d3aa70b894d1" ++
  "bb4126649c33e55aa759c54e79cf71066138b571fc02bfdc328517ac2678bf7e6983f7bbd681c127efd8d23ff8b5590dfcf4cb437beefcbb4c55182b0805e64a" ++
  "35f030ab37f140323c768050eab8f0a694178c27bd479d55b2fbf68800fda62ec34efcf479f5d9b198cd8474cf73f851e412da0585307224f0144af316918442" ++
  "94bcb1ff95eb9f8281dc9a273ac9b2af310c8cc7dd710473a38776b21ffadcd707470cc36252f6aefaccf9c659ecad6fc533db6767e0a7f8526ca0a21d89a755" ++
  "f241ca79684c34efe4853f5d8c66f1788f797e3c52965bbedfd5f94f2840fabc897ae617d3bc436abba6382fb56531e589ff823defe717f170167f17b18b77a5" ++
  "49c721f2bc9340174e4815c446b23334598a5ea42eee471df8a00894c092825dd57d28d953f859095dc1d62715fef2a3449d9a790603b6b1d6f51afcfc2478bb" ++
  "75e701ed470640570a9c5f0fe1b00baf880bcd0c54a1dbbfdcdb23d3e959d53679f9ec8aedddc79df352fb3fd6bde7b3f445d27e"

private def actionBytes : ByteArray := Id.run do
  let source := actionHex.toUTF8
  let nibble (ascii : UInt8) := if ascii ≤ 57 then ascii - 48 else ascii - 87
  let mut out := ByteArray.emptyWithCapacity 820
  for i in [0:source.size/2] do
    out := out.push (16 * nibble source[2*i]! + nibble source[2*i+1]!)
  return out

public def main : IO Unit := do
  let .ok (action, stop) := WireV5.Action.read ⟨actionBytes, 0, actionBytes.size⟩
    | throw (IO.userError "expected original Ironwood Action")
  unless stop.position == actionBytes.size do throw (IO.userError "inexact original Action")
  let .ok (note,calls) := Economics.LocalRecovery.recover (action.materialize actionBytes)
    | throw (IO.userError "expected successful original Ironwood recovery")
  let output := note.project 0
  unless output.value == 5 && output.plaintextVersion == 3 && output.recipient.size == 43 &&
      note.plaintext.size == 564 && note.memo.size == 512 do
    throw (IO.userError "unexpected recovered output")
  IO.println s!"NU8 Ironwood Action 0: value {output.value}, version {output.plaintextVersion}, {calls.length} primitive calls, {note.memo.size}-byte memo"
