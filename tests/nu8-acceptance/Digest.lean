import Zcash.Experimental.NU8.Acceptance.Digest

open Zcash.Experimental.NU8.Acceptance

def hex (bytes : ByteArray) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut out := ""
  for b in bytes do
    out := out.push digits[b.toNat / 16]!
    out := out.push digits[b.toNat % 16]!
  return out

def check (input : ByteArray) (expected : String) : IO Unit := do
  let actual := hex (Digest.sha input).val
  unless actual == expected do
    throw (IO.userError s!"SHA-256 mismatch: expected {expected}, got {actual}")

def sequence (n : Nat) : ByteArray :=
  ⟨(Array.range n).map (fun i => UInt8.ofNat i)⟩

def main (args : List String) : IO Unit := do
  for (n, expected) in [
    (0, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
    (1, "6e340b9cffb37a989ca544e6bb780a2c78901d3fb33738768511a30617afa01d"),
    (55, "463eb28e72f82e0a96c0a4cc53690c571281131f672aa229e0d45ae59b598b59"),
    (56, "da2ae4d6b36748f2a318f23e7ab1dfdf45acdc9d049bd80e59de82a60895f562"),
    (63, "29af2686fd53374a36b0846694cc342177e428d1647515f078784d69cdb9e488"),
    (64, "fdeab9acf3710362bd2658cdc9a29e8f9c757fcf9811603a8c447cd1d9151108"),
    (65, "4bfd2c8b6f1eec7a2afeb48b934ee4b2694182027e6d0fc075074f2fabb31781"),
    (119, "da18797ed7c3a777f0847f429724a2d8cd5138e6ed2895c3fa1a6d39d18f7ec6"),
    (120, "f52b23db1fbb6ded89ef42a23ce0c8922c45f25c50b568a93bf1c075420bbb7c"),
    (128, "471fb943aa23c511f6f72f8d1652d9c880cfa392ad80503120547703e56a2be5"),
    (1000, "a8af099bf2e878609558dbf69d8f88f4a31040a8cf84b549a0cfa912f12ffc3f")] do
    check (sequence n) expected
  match args with
  | [path] =>
    check (← IO.FS.readBinFile path)
      "9f19a2f41112f040a6ae4420fffb78b8c5b5af8e45f0394837581074bfd15735"
  | _ => throw (IO.userError "expected path to genuine H600 raw block")
