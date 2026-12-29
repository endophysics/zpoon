module

public import Zcash.Primitives.Sha512
import Zcash.Primitives.EthLib.Base.Hex
meta import Zcash.Primitives.Sha512
meta import Zcash.Primitives.EthLib.Base.Hex

open Zcash.Primitives.Sha512

namespace Downstream.Sha512

/-- A consumer can check the complete output bytes and that the actual padding uses
    the exact bit length on the standard domain. -/
theorem wholeMessage (bytes : ByteArray) (domain : StandardDomain bytes) :
    digest bytes = specDigest bytes ∧ (digest bytes).size = 64 ∧
      (let input := padded bytes
       EthLib.Base.ByteOrder.ofBE (input.extract (input.size - 16) input.size).data.toList =
         8 * bytes.size) := by
  refine ⟨digest_eq_spec bytes, digest_size bytes, ?_⟩
  dsimp only
  rw [padded_lengthField bytes]
  exact lengthField_exact domain

/-- SHA-512 of the supplied UTF-8 argument, with no trailing newline in the preimage. -/
def hashText (text : String) : String :=
  EthLib.Base.hexString (digest text.toUTF8).data.toList

end Downstream.Sha512

public def main (args : List String) : IO Unit := do
  match args with
  | [] =>
    let actual := Downstream.Sha512.hashText "abc"
    unless actual == "0xddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f" do
      throw (IO.userError s!"SHA-512 of abc did not match RFC 6234: {actual}")
    IO.println actual
  | [text] => IO.println (Downstream.Sha512.hashText text)
  | _ => throw (IO.userError "usage: Sha512 [TEXT]")
