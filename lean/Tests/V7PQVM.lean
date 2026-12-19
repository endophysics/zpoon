module

import Zcash.Experimental.NU8.Authorization.PQ.Instruction
import Zcash.Experimental.NU8.Authorization.PQ.VM
meta import Zcash.Experimental.NU8.Authorization.PQ.VM

open Zcash.Experimental.NU8.Authorization.PQ.VM

deriving instance DecidableEq for Except

private def bytes (xs : List UInt8) : ByteArray := ByteArray.mk xs.toArray
private def push (x : ByteArray) : Push := ⟨⟨0, 0, 1, 1, 1⟩, x⟩
private def input (args : List ByteArray) (body : List UInt8) : Input :=
  ⟨args.map push, push (bytes body)⟩
private def ctx : Context := ⟨0, 0⟩
private def key : ByteArray := ⟨Array.replicate 40 2⟩
private def sig : ByteArray := ⟨Array.replicate 7812 3⟩
private def large : ByteArray := ⟨Array.replicate 521 1⟩
private def literalArg (encoding : List UInt8) (n : Nat) : ByteArray :=
  bytes encoding ++ ⟨Array.replicate n 0⟩ ++ bytes [81]
private def exactScript : ByteArray :=
  (List.replicate 22 (bytes [77, 132, 30] ++ ⟨Array.replicate 7812 7⟩)).foldl (· ++ ·) ByteArray.empty ++
    bytes [77, 99, 8] ++ ⟨Array.replicate 2147 0⟩
private def run (args : List ByteArray) (body : List UInt8) (len : Nat := 0) :=
  replay (execute ctx len (input args body)) []

-- The empty signature costs nothing, but still requires a key of the right size.
example : run [ByteArray.empty, key] [186, 145] = some (.ok 0) := by native_decide
example : run [ByteArray.empty, bytes [2]] [186, 145] = some (.error .keySize) := by native_decide
example : run [ByteArray.empty, key] [187] = some (.error .verify) := by native_decide
example : run [ByteArray.empty, bytes [1], key] [188] = some (.ok 0) := by native_decide
example : run [sig, key] [186] 0 = some (.error .budget) := by native_decide
example : run [sig, bytes [2]] [186] 0 = some (.error .budget) := by native_decide
example : run [sig, bytes [2]] [186] 7812 = some (.error .keySize) := by native_decide
example : run [sig, key] [188] 7812 = some (.error .underflow) := by native_decide
example : run [bytes [3], key] [186] 7812 = some (.error .signatureSize) := by native_decide
example : run [sig] [188] 7812 = some (.error .underflow) := by native_decide

-- A false native reply cannot be inverted into success; a true reply is consumed once.
example : replay (execute ctx 7812 (input [sig, key] [186, 145]))
    [.verify ⟨0, 186, 0⟩ key sig false] = some (.error .verify) := by native_decide
example : replay (execute ctx 7812 (input [sig, key] [186]))
    [.verify ⟨0, 186, 0⟩ key sig true] = some (.ok 1) := by native_decide
example : replay (execute ctx 7812 (input [sig, bytes [0], key] [188]))
    [.verify ⟨0, 188, 0⟩ key sig true] = some (.error .numeric) := by native_decide
example : replay (execute ctx 7812 (input [sig, bytes [255, 255, 255, 127], key]
    [188, 130, 85, 136, 117, 81]))
    [.verify ⟨0, 188, 0⟩ key sig true] = some (.ok 1) := by native_decide
example : replay (execute ctx 15624 (input [sig, key, sig, key] [186, 105, 186]))
    [.verify ⟨0, 186, 0⟩ key sig true, .verify ⟨2, 186, 1⟩ key sig true] =
      some (.ok 2) := by native_decide
example : replay (execute ctx 7812 (input [sig, key, sig, key] [186, 105, 186]))
    [.verify ⟨0, 186, 0⟩ key sig true] = some (.error .budget) := by native_decide
example : run [sig, bytes [0], key] [188] 0 = some (.error .budget) := by native_decide
example : replay (execute ctx 7812 (input [sig, key] [186, 76]))
    [.verify ⟨0, 186, 0⟩ key sig true] = some (.error .malformed) := by native_decide
example : replay (execute ctx 7812 (input [bytes [1], sig, key] [186, 105, 168]))
    [.verify ⟨0, 186, 0⟩ key sig true,
     .hash ⟨2, 168, 1⟩ false (bytes [1]) ⟨Array.replicate 32 1⟩] =
      some (.ok 1) := by native_decide
example : checks (bytes [186, 76]) = 1 := by native_decide

-- Forbidden instructions remain forbidden in dead branches, not in data.
example : run [] [0, 99, 172, 104, 81] = some (.error .disabled) := by native_decide
example : run [] [1, 172, 117, 81] = some (.ok 0) := by native_decide
example : checks (bytes [0, 99, 186, 104, 1, 187, 117]) = 1 := by native_decide
-- A dropped, full-width argument buys a nonzero budget. All three checks
-- are in skipped code. One static sigop, zero calls and no signature needed.
private def unusedCheck : ByteArray := bytes [117, 0, 99, 186, 187, 188, 104, 81]
private def unusedScript := bytes [77, 132, 30] ++ sig ++ bytes [8] ++ unusedCheck
example : (match parse unusedScript (bodyCommitment unusedCheck) with
    | .error _ => none
    | .ok opened => some (checks opened.body.data, min (checks opened.body.data) (budget unusedScript.size),
        replay (execute ctx unusedScript.size opened) [])) = some (3, 1, some (.ok 0)) := by native_decide
example : run [] [82, 99, 81, 104] = some (.error .conditional) := by native_decide
example : run [] [0, 99, 1, 1, 104, 81] = some (.ok 0) := by native_decide
example : run [] [1, 1] = some (.error .minimal) := by native_decide
example : run [] [81, 107, 81] = some (.ok 0) := by native_decide

-- Negative source witnesses, independent of plan execution and replay.
example {es m t} : ¬ Effect ctx 0 (bytes [99, 104, 81]) { stack := [bytes [2]] }
    ⟨99, 0, 1, 1, 1⟩ 0 es m t := by
  intro step
  cases step with
  | branch _ _ top strict =>
    simp at top
    obtain ⟨rfl, rfl⟩ := top
    exact (by decide : ¬ (bytes [2] = ByteArray.empty ∨ bytes [2] = ByteArray.mk #[1])) strict
  | shared localStep =>
    have op := localStep.opcode
    simp [Zcash.Pools.Transparent.Script.VM.LocalOpcode] at op
  | check _ _ result => cases result <;> contradiction
  | _ => simp [Active] at *

example (x : ByteArray) (wide : x.size = 521) : ¬ Operands 115 [x] := by
  intro args
  have bound := args.limited x (by simp [limitedItems])
  omega

example {c l opened es n x y} {last : State} (two : last.stack = [x, y]) :
    ¬ BodyRun c l opened es last n := by
  intro path
  obtain ⟨_, clean, _⟩ := path.clean
  simp [two] at clean

-- IFDUP checks even a false oversized value; zero ROLL moves nothing.
example : run [⟨Array.replicate 521 0⟩] [115] = some (.error .elementSize) := by native_decide
example : run [large] [0, 122, 117, 81] = some (.ok 0) := by native_decide
example : run [large] [118] = some (.error .elementSize) := by native_decide
example : run [large] [168] = some (.error .elementSize) := by native_decide
example : run [large] [170] = some (.error .elementSize) := by native_decide
example : run [large] [105] = some (.error .elementSize) := by native_decide
example : run [large, bytes [1]] [136] = some (.error .elementSize) := by native_decide
example : run [large, bytes [1]] [124] = some (.error .elementSize) := by native_decide
example : run [large, bytes [1]] [135] = some (.error .elementSize) := by native_decide
example : run [large, bytes [1], bytes [1]] [123] = some (.error .elementSize) := by native_decide
example : run [large, bytes [1], bytes [1], bytes [1]] [114] =
    some (.error .elementSize) := by native_decide
example : run [large, bytes [1], bytes [1], bytes [1], bytes [1], bytes [1]] [113] =
    some (.error .elementSize) := by native_decide
example : run [large, bytes [1], bytes [1]] [122] = some (.error .elementSize) := by native_decide
example : run [⟨Array.replicate 7812 1⟩] [177] = some (.error .numeric) := by native_decide
example : run [bytes [0]] [145] = some (.error .numeric) := by native_decide
example : run [] [0, 177, 117, 81] = some (.ok 0) := by native_decide
example : replay (execute ⟨0, 4294967295⟩ 0 (input [] [0, 177, 117, 81])) [] =
    some (.error .lockTime) := by native_decide

-- Initial oversized stacks cannot arise from a bounded, valid input script;
-- execute is public, and post-instruction checks matter independently.
example : run (List.replicate 1001 ByteArray.empty) [] = some (.error .stackSize) := by native_decide
example : run [⟨Array.replicate 1048577 0⟩] [] = some (.error .stackBytes) := by native_decide
example : run [⟨Array.replicate 1048576 0⟩] [0] = some (.error .falseTop) := by native_decide
example : run [⟨Array.replicate 1048576 0⟩] [81] = some (.error .stackBytes) := by native_decide
example : run (List.replicate 1000 ByteArray.empty) [81] = some (.error .stackSize) := by native_decide
example : replay (execute ctx 0 (input [bytes [1]] [168]))
    [.hash ⟨0, 168, 0⟩ false (bytes [1]) ⟨Array.replicate 31 0⟩] = none := by native_decide
example : replay (execute ctx 0 (input [bytes [1]] [168, 76]))
    [.hash ⟨0, 168, 0⟩ false (bytes [1]) ⟨Array.replicate 32 0⟩] =
      some (.error .malformed) := by native_decide

example : budget 0 = 0 ∧ budget 7812 = 1 ∧ budget (7812 * 21) = 20 := by native_decide
example : parse (bytes [80]) ByteArray.empty = .error .pushOnly := by native_decide
example : parse (bytes [1, 80]) ByteArray.empty = .error .commitment := by native_decide
example : parse (bytes [1, 1]) ByteArray.empty = .error .minimal := by native_decide
example : parse ByteArray.empty ByteArray.empty = .error .pushCount := by native_decide
example : (parse (bytes [81]) (bodyCommitment (bytes [1]))).isOk = true := by native_decide
example : (parse (literalArg [75] 75) (bodyCommitment (bytes [1]))).isOk = true := by native_decide
example : (parse (literalArg [76, 76] 76) (bodyCommitment (bytes [1]))).isOk = true := by native_decide
example : (parse (literalArg [76, 255] 255) (bodyCommitment (bytes [1]))).isOk = true := by native_decide
example : (parse (literalArg [77, 0, 1] 256) (bodyCommitment (bytes [1]))).isOk = true := by native_decide
example : parse (literalArg [76, 75] 75) ByteArray.empty = .error .minimal := by native_decide
example : exactScript.size = 174080 ∧
    (parse exactScript (bodyCommitment ⟨Array.replicate 2147 0⟩)).isOk = true := by native_decide
example : parse (bytes [81, 82, 1, 80]) (bodyCommitment (bytes [80])) =
    .ok ⟨[⟨⟨81, 0, 1, 1, 1⟩, bytes [1]⟩, ⟨⟨82, 1, 2, 2, 2⟩, bytes [2]⟩],
      ⟨⟨1, 2, 4, 3, 4⟩, bytes [80]⟩⟩ := by native_decide
example : (parse ⟨Array.replicate 1000 0⟩ (bodyCommitment ByteArray.empty)).isOk = true := by native_decide
example : parse ⟨Array.replicate 1001 0⟩ ByteArray.empty = .error .pushCount := by native_decide
example : parse ⟨Array.replicate 174081 0⟩ ByteArray.empty = .error .scriptSize := by native_decide
example : (parse (bytes [77, 132, 30] ++ ⟨Array.replicate 7812 7⟩ ++ bytes [81])
    (bodyCommitment (bytes [1]))).isOk = true := by native_decide
example : parse (bytes [77, 133, 30] ++ ⟨Array.replicate 7813 7⟩ ++ bytes [81])
    ByteArray.empty = .error .argumentSize := by native_decide
example : (parse (bytes [77, 16, 39] ++ ⟨Array.replicate 10000 0⟩)
    (bodyCommitment ⟨Array.replicate 10000 0⟩)).isOk = true := by native_decide
example : parse (bytes [77, 17, 39] ++ ⟨Array.replicate 10001 0⟩)
    ByteArray.empty = .error .bodySize := by native_decide
