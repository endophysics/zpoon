module

import Zcash.Primitives.RedPallas
import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Primitives.RedPallas
meta import Zcash.Runtime.LegacyIdentity.Sha256

namespace Tests.RedPallas

open Zcash.Primitives.RedPallas
open Zcash.Runtime.LegacyIdentity (decodeHex)

private def observe (line : String) : Except String String := do
  let [row, ""] := line.splitOn "\n" | throw "expected one newline-terminated row"
  let [id, roleText, keyText, messageText, sigText] := row.splitOn "\t"
    | throw "expected five tab-separated fields"
  if id.isEmpty then throw "empty case ID"
  let role : Role ← match roleText with
    | "spendAuth" => pure .spendAuth
    | "binding" => pure .binding
    | _ => throw "unknown RedPallas role"
  let key ← decodeHex (.str keyText)
  let message ← decodeHex (.str messageText)
  let signature ← decodeHex (.str sigText)
  let reduced := if key.size == 32 && signature.size == 64 then
    toString (challenge (signature.extract 0 32) key message) else "-"
  pure s!"{id}\t{verify role key message signature}\t{reduced}"

def run : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    stdout.putStrLn (← IO.ofExcept (observe line))

end Tests.RedPallas

public def main : IO Unit := Tests.RedPallas.run
