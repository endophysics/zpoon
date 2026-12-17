module

import Tests.ScriptSigopsControls
import Lean.Data.Json
meta import Tests.ScriptSigopsControls

open Tests.ScriptSigopsControls Zcash.Pools.Transparent.Script Lean

public def main : IO Unit := do
  let lock := ByteArray.mk #[169,20] ++ ByteArray.mk (Array.replicate 20 0) ++ ByteArray.mk #[135]
  let extended := lock.push 0
  let selected := p2sh ⟨#[81]⟩ lock
  IO.println <| (Json.mkObj [
    ("multi", toJson multi), ("resource", toJson framing), ("chronology", toJson chronology),
    ("limit", toJson ([19999,20000,20001,4294967296].map limit)),
    ("pushed", toJson (count .legacy ⟨#[4,172,173,174,175]⟩)),
    ("accurate", toJson (count .accurate ⟨#[83,174]⟩)),
    ("suffix", toJson (count .legacy ⟨#[172,77,1,0]⟩)),
    ("payload", toJson (selected.map Redeem.start)),
    ("template", toJson (decide (IsP2SH extended))),
    ("extracted", toJson ((p2sh ⟨#[1,172]⟩ extended).map Redeem.count))]).compress
