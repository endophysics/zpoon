module

public import Zcash.Runtime.NU8BatchOwner
public import Zcash.Runtime.NU8RedJubjub

public section

namespace Zcash.Runtime.NU8BatchWire
open Lean Zcash.Experimental.NU8 Acceptance NU8MixedShieldedWire
open Parallel.SpendBatch

/-- Freeze one row per physical job. Ineligible jobs always retain the full
provider operation, even when their curve, keys or messages match Ironwood. -/
structure Request (p : Parallel.Plan) where
  job : MixedShielded.Job
  position : Nat
  packet : Json
  group : Option (Batch.Group p)

private def request (p : Parallel.Plan) (limits : Limits) (job : MixedShielded.Job × Nat) :
    Except String (Request p) := do
  let (j,i) := job
  let packet ← NU8RedJubjub.request p.owner.session p.mixed limits i j
  let group := (select p i).filter Batch.eligible
  return ⟨j,i,if group.isSome then packet.setObjVal! "skipSpendAuth" (toJson true) else packet,group⟩

private def wireError : String → Acceptance.Failure
  | "limit" => .operational "shielded representation"
  | "timeout" => .operational "shielded timeout"
  | "capability" => .operational "shielded capability"
  | "operational" => .operational "shielded provider"
  | "unsupported" => .unsupported "shielded request"
  | "foreign" => .stale "shielded association"
  | "invalid" => .rejected "shielded input"
  | f => .provider ("shielded: " ++ f)

abbrev ExtraCheck := Nat → MixedShielded.Job → MixedShielded.Evidence → IO (Except Acceptance.Failure Unit)

/-- The extra checks implement explicitly selected primitive realizations,
not authorization bypasses. The mandatory association also runs in Ready. -/
def run (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p) (limits : Limits) (native : String)
    (trace : IO.Ref (List Json)) (checkFull checkResidual : ExtraCheck) :
    IO (Except Acceptance.Failure (List (Batch.Reply p))) := do
  let .ok requests := p.shielded.zipIdx.mapM (request p limits) | return .error (wireError "unsupported")
  let packets ← collectWithTrace limits native (requests.map (·.packet)) trace
  let packets ← match packets with
    | .error e => return .error (wireError e)
    | .ok packets => pure packets
  let mut replies := #[]
  for (r, packet) in requests.zip packets do
    let answer ← match r.group with
      | none => do
        let e ← match decodeEvidence packet with
          | .error f => return .error (wireError f)
          | .ok e => pure e
        if let .error f ← checkFull r.position r.job e then return .error f
        pure (Batch.Reply.individual e false)
      | some g => do
        let e ← match decodeResidual packet with
          | .error f => return .error (wireError f)
          | .ok e => pure e
        let [proof,binding] := e.receipts | return .error (.provider "residual cardinality")
        let residual : Batch.Residual := ⟨e.derived,proof,binding⟩
        unless Batch.Residual.associated g residual do return .error (mixedError .association)
        -- The selected Binding comparison distinguishes provider disagreement
        -- from consensus invalidity, even for a negative native bit.
        if let .error f ← checkResidual r.position r.job e then return .error f
        unless residual.accepted do return .error (mixedError .invalid)
        match ← NU8BatchOwner.run h live g with
        | .error f => return .error f
        | .ok (.inl receipts) =>
          pure (.individual ⟨e.derived,proof :: receipts ++ [binding]⟩ true)
        | .ok (.inr certificate) => pure (.aggregate g residual certificate)
    if let .error f := Batch.check r.position r.job answer then return .error (mixedError f)
    replies := replies.push answer
  return .ok replies.toList

end Zcash.Runtime.NU8BatchWire
