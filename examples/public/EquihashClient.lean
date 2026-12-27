module

import Zcash.Header.EquihashProofs
meta import Zcash.Header.Equihash

open Zcash.Encoding.Fields Zcash.Primitives.Equihash

example {p : Profile} {budget : Nat} {cursor : Cursor} {view : Zcash.Header.Wire.View} {next : Cursor}
    (adequate : p.count ≤ budget) (wire : Zcash.Header.Wire.RawHeaderWireSpec cursor view next)
    (accepted : Zcash.Header.Equihash.verifyView p budget view = .ok true) :
    Zcash.Header.Equihash.Source p cursor view next :=
  (Zcash.Header.Equihash.verifyView_iff adequate wire).mp accepted

private def check (tag : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError tag)
  IO.println (tag ++ ": ok")

private def isTrue : Except Zcash.Header.Equihash.Refusal Bool → Bool
  | .ok true => true
  | _ => false

private def isFalse : Except Zcash.Header.Equihash.Refusal Bool → Bool
  | .ok false => true
  | _ => false

private def test (p : Profile) (path : System.FilePath) : IO Unit := do
  let raw ← IO.FS.readBinFile path
  let n := p.params.n
  let k := p.params.k
  let id := toString n ++ "/" ++ toString k
  let atRoot := Zcash.Header.Equihash.verifyPrefix n k p.count
  let framed ← IO.ofExcept ((Zcash.Header.Wire.decodePrefix ⟨raw, 0, raw.size⟩).mapError reprStr)
  let view := framed.1
  let fixed := Zcash.Header.Equihash.fixedBytes view
  let solution := Zcash.Header.Equihash.solutionBytes view
  check (id ++ " original") (isTrue (atRoot ⟨raw, 0, raw.size⟩))
  let shifted : ByteArray := (⟨#[11, 12, 13]⟩ : ByteArray) ++ raw ++ ⟨#[14, 15]⟩
  check (id ++ " shifted, bounded") (isTrue (atRoot ⟨shifted, 3, 3 + raw.size⟩))
  check (id ++ " fixed nonce changed") (isFalse (atRoot ⟨raw.set! 108 (raw[108]! ^^^ 1), 0, raw.size⟩))
  check (id ++ " fixed prefix changed") (isFalse (atRoot ⟨raw.set! 4 (raw[4]! ^^^ 1), 0, raw.size⟩))
  check (id ++ " solution changed") (isFalse (atRoot
    ⟨raw.set! view.solution.start (raw[view.solution.start]! ^^^ 1), 0, raw.size⟩))
  check (id ++ " shorter solution") ((verify n k p.count fixed (solution.extract 0 (solution.size - 1))).toOption == some false)
  check (id ++ " trailing solution byte") ((verify n k p.count fixed (solution.push 0)).toOption == some false)
  check (id ++ " budget refusal") (match verify n k (p.count - 1) fixed solution with
    | .error .budget => true | _ => false)
  check (id ++ " adequate surplus budget") ((verify n k (2 * p.count) fixed solution).toOption == some true)
  check (id ++ " unsupported parameters") (match verify n (k + 1) p.count fixed solution with
    | .error .unsupportedProfile => true | _ => false)
  let other := if n == 200 then Profile.n48k5 else Profile.n200k9
  check (id ++ " swapped supported parameters") ((verifyProfile other other.count fixed solution).toOption == some false)
  for j in [0, p.params.m - 1, p.params.m, 2 * p.params.m - 1, p.params.N - 1] do
    let leaf := X0 execHash p.params (bytes fixed) j
    IO.println (id ++ " leaf " ++ toString j ++ " " ++ String.ofList (leaf.map fun b => if b then '1' else '0'))

private def rounds : IO Unit := do
  let z := [false, false, false]
  let complete := fun indices => reduce 1 (fun _ => z) 2 indices
  check "ordered, distinct, zero" ((complete [0, 1, 2, 3]).any (rootZero 1 2))
  check "cross-half duplicate with matching digits" ((complete [0, 1, 0, 3]).isNone)
  check "last split swaps ordered halves" ((complete [2, 3, 0, 1]).isNone)
  let collision := reduce 1 (fun i => if i = 0 then [false, true, false] else z) 2 [0, 1, 2, 3]
  check "second digit disagrees after matching first digits" collision.isNone
  let xor := reduce 1 (fun i => if i = 0 then [false, false, true] else z) 2 [0, 1, 2, 3]
  check "zero prefixes and ordered distinct indices, nonzero final digit" (xor == some [false, false, true] &&
    !(xor.any (rootZero 1 2)))
  check "pinned spec first two indices and maximum wire index"
    (chunks 21 3 (Spec.bitsOfBytes (bytes ⟨#[0, 2, 32, 0, 10, 127, 255, 254]⟩)) == [68, 41, 2097151])
  check "nine-bit minimum and maximum"
    (chunks 9 2 (Spec.bitsOfBytes (bytes ⟨#[0, 127, 192]⟩)) == [0, 511])

public def main (args : List String) : IO Unit := do
  let [standard, configured] := args | throw (IO.userError "usage: equihash_client HEADER-200 HEADER-48")
  test .n200k9 standard
  test .n48k5 configured
  rounds
