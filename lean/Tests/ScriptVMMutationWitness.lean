module

import Zcash.Pools.Transparent.Script.VM.Exec
import Zcash.Validation.Historical.ScriptDigestSpec
meta import Zcash.Pools.Transparent.Script.VM.Exec
meta import Zcash.Validation.Historical.ScriptDigestSpec

open Zcash.Pools.Transparent.Script.VM

private def bytes (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩
private def ctx : Context := ⟨0, 1, 0, 0, .modern, false⟩
private def sig : List UInt8 := [48, 6, 2, 1, 1, 2, 1, 1, 1]
private def key (n : UInt8) : List UInt8 := 2 :: n :: List.replicate 31 0
private def push (xs : List UInt8) : List UInt8 := UInt8.ofNat xs.length :: xs

-- A deterministic primitive schedule, not a cryptographic interpretation. The
-- P2SH digest is the twenty zero bytes committed by the fixed outer program.
private partial def observe (p : Plan Unit) (attempts : List (Nat × Nat × Nat)) : String :=
  match p with
  | .done (.ok _) => reprStr ("ok", attempts)
  | .done (.error e) => reprStr (reprStr e, attempts)
  | .attempt c next => observe next (attempts ++ [(c.signatureIndex, c.keyIndex, c.key.data[1]!.toNat)])
  | .hash _ a _ next => observe (next (bytes (List.replicate a.width 0))) attempts
  | .verify _ next => observe (next false) attempts

private partial def tags (p : Plan Unit) (seen : List Nat) : List Nat :=
  match p with
  | .done _ => seen
  | .attempt _ next => tags next seen
  | .hash _ a _ next => tags (next (bytes (List.replicate a.width 0))) seen
  | .verify trial next => tags (next false) (seen ++ [trial.tag.toNat])

private def cases : List (String × List UInt8 × List UInt8) :=
  [("small-integer", [], [81]),
   ("cltv", [], [81,177]),
   ("p2sh-redeem", [1,0], [169,20] ++ List.replicate 20 0 ++ [135]),
   ("false-result", push sig ++ push (key 1), [172]),
   ("multisig-order", [0] ++ push sig ++ [81] ++ push (key 1) ++ push (key 2) ++ [82], [174])]

public def main : IO Unit := do
  for (name, unlock, lock) in cases do
    IO.println s!"{name}: {observe (execute ctx (bytes unlock) (bytes lock)) []}"
  let site : Site := ⟨.redeem, bytes [81], 0, 172, 0⟩
  let candidate : Candidate := ⟨site, 0, 0, bytes sig, bytes (key 1)⟩
  let trial : Trial := ⟨candidate, bytes (sig.dropLast), 1⟩
  let previous : List Zcash.Validation.Historical.Output :=
    [⟨7, bytes [169,20,42,135]⟩, ⟨8, bytes [82]⟩]
  let context := Zcash.Validation.Historical.ScriptDigest.context previous 0 trial
  IO.println s!"previous-script: {reprStr (context.previousOutputs.map (fun x => x.scriptPubKey.data.toList.map UInt8.toNat))}"
  let tag := match context.target with
    | .transparent _ tag => tag
    | .shielded => -1
  IO.println s!"signature-tag: {reprStr tag}"
  -- The reached CHECKSIG is in scriptSig; its signature suffix is 01 but
  -- the final byte belongs to a later push of unrelated data, 83.
  let unlocking := bytes (push sig ++ push (key 1) ++ [172,1,131])
  IO.println s!"unlock-tag: {reprStr (tags (execute ctx unlocking (bytes [81])) [])}"
  let single := (sig.dropLast ++ [35])
  let program := bytes (push single ++ push (key 1) ++ [172,145])
  for policy in [Policy.sprout, .zip, .modern] do
    let selected := { ctx with outputCount := 0, policy := policy }
    IO.println s!"policy-{reprStr policy}: {observe (execute selected ByteArray.empty program) []}"
