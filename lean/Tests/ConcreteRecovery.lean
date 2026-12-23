module

public import Lean.Data.Json
public import Zcash.Pools.Sapling.Recovery.Concrete
public import Zcash.Pools.Orchard.Recovery.Concrete

public section

open Lean
namespace Tests.ConcreteRecovery

private def digit (c : Char) : Except String Nat :=
  if '0' ≤ c && c ≤ '9' then .ok (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then .ok (10 + c.toNat - 'a'.toNat)
  else .error "hex digit"

private def hexGo : List Char → ByteArray → Except String ByteArray
  | [], out => .ok out
  | a :: b :: rest, out => do
    let n ← digit a
    let m ← digit b
    hexGo rest (out.push (UInt8.ofNat (16 * n + m)))
  | _, _ => .error "odd hex"

private def bytes (s : String) : Except String ByteArray := hexGo s.toList .empty
private def field (j : Json) (name : String) : Except String ByteArray := do
  bytes (← j.getObjValAs? String name)
private def word (raw : ByteArray) (start : Nat) : Zcash.Types.Hash32 :=
  BitVec.ofNat 256 (Zcash.Pools.Sapling.Recovery.number (raw.extract start (start + 32)))

private def saplingCall (j : Json) : Except String Zcash.Pools.Sapling.Recovery.Call := do
  pure ⟨← j.getObjValAs? String "role", ← field j "input", ← field j "output"⟩
private def orchardCall (j : Json) : Except String Zcash.Pools.Orchard.Recovery.Call := do
  pure ⟨← j.getObjValAs? String "role", ← field j "input", ← field j "output"⟩

private def poison (b : ByteArray) : ByteArray :=
  ByteArray.empty.push (b[0]! ^^^ 1) ++ b.extract 1 b.size

private def sapling (j : Json) : Except String Unit := do
  let source ← j.getObjVal? "source"
  let trace ← j.getObjVal? "trace"
  let raw ← field source "output"
  let calls ← (← (← trace.getObjVal? "calls").getArr?).toList.mapM saplingCall
  let i : Zcash.Pools.Sapling.Recovery.Input :=
    ⟨word raw 0, word raw 32, word raw 64, raw.extract 96 676, raw.extract 676 756⟩
  let .ok note := Zcash.Pools.Sapling.Recovery.checkConcrete i calls | throw "Sapling healthy"
  unless note.plaintext == (← field trace "sdkPlaintext") do throw "Sapling plaintext"
  for role in ["ock", "kdf", "esk", "rcm"] do
    unless calls.any (fun c => c.role == role) do throw s!"missing Sapling {role}"
    let bad := calls.map fun c => if c.role == role then {c with output := poison c.output} else c
    let .error .transcript := Zcash.Pools.Sapling.Recovery.checkConcrete i bad
      | throw s!"Sapling poison {role}"
    let .ok _ := Zcash.Pools.Sapling.Recovery.checkConcrete i calls
      | throw s!"Sapling continuation {role}"

private def orchard (j : Json) : Except String Unit := do
  let trace ← j.getObjVal? "trace"
  let raw ← field trace "action"
  let calls ← (← (← trace.getObjVal? "calls").getArr?).toList.mapM orchardCall
  let i : Zcash.Pools.Orchard.Recovery.Input :=
    ⟨word raw 0, word raw 32, word raw 64, word raw 96, word raw 128,
      raw.extract 160 740, raw.extract 740 820⟩
  let .ok note := Zcash.Pools.Orchard.Recovery.checkConcrete i calls | throw "Ironwood healthy"
  unless note.plaintext == (← field trace "sdkPlaintext") do throw "Ironwood plaintext"
  for role in ["ock", "kdf", "esk", "psi", "rcm"] do
    unless calls.any (fun c => c.role == role) do throw s!"missing Ironwood {role}"
    let bad := calls.map fun c => if c.role == role then {c with output := poison c.output} else c
    let .error .transcript := Zcash.Pools.Orchard.Recovery.checkConcrete i bad
      | throw s!"Ironwood poison {role}"
    let .ok _ := Zcash.Pools.Orchard.Recovery.checkConcrete i calls
      | throw s!"Ironwood continuation {role}"

def main (args : List String) : IO Unit := do
  let [saplingPath, orchardPath] := args | throw (IO.userError "expected Sapling and Ironwood JSON paths")
  let a ← IO.ofExcept (Json.parse (← IO.FS.readFile saplingPath))
  let b ← IO.ofExcept (Json.parse (← IO.FS.readFile orchardPath))
  IO.ofExcept (sapling a)
  IO.ofExcept (orchard b)
  IO.println "concrete recovery: healthy, poisoned full digests, healthy continuation"

end Tests.ConcreteRecovery

def main (args : List String) : IO Unit := Tests.ConcreteRecovery.main args
