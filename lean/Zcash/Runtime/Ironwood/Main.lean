import Zcash.Runtime.Ironwood.Work

open Lean Zcash.Runtime.Ironwood Zcash.Validation.Historical.Ironwood.Replay

def main (files : List String) : IO Unit := do
  if files.isEmpty then throw (IO.userError "supply at least one comparison")
  for file in files do
    let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let c : Comparison ← IO.ofExcept (fromJson? doc)
    let start ← IO.monoMsNow
    let result := run c.source c.boundary
    let elapsed := (← IO.monoMsNow) - start
    let counters := if result = .formalAccept then work c.source else none
    IO.println (Json.mkObj [("schema", .str "zcash.ironwood.comparison.v1"),
      ("name", .str c.name), ("result", .str (verdict result)),
      ("elapsedMs", toJson elapsed), ("acceptedWork", toJson counters)]).compress
    (← IO.getStdout).flush
