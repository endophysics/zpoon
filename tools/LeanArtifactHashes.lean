import Lake.Build.Trace

open Lean

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let groups : Array (Array String) ← match Json.parse input >>= fromJson? with
    | .ok paths => pure paths
    | .error message => throw <| IO.userError s!"invalid artifact paths: {message}"
  if groups.size != 2 then
    throw <| IO.userError "expected binary and text path groups"
  let binary ← groups[0]!.mapM fun path => do
    pure <| Json.str <| toString (← Lake.computeFileHash (System.FilePath.mk path))
  let text ← groups[1]!.mapM fun path => do
    pure <| Json.str <| toString (← Lake.computeFileHash (System.FilePath.mk path) true)
  IO.println (Json.arr (binary ++ text)).compress
