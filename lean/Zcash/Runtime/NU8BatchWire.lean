module

public import Zcash.Runtime.NU8BatchOwner
public import Zcash.Runtime.NU8LocalSapling

public section

namespace Zcash.Runtime.NU8BatchWire
open Lean Zcash.Experimental.NU8 Acceptance NU8MixedShieldedWire
open Parallel.SpendBatch

/-- Freeze one row per physical job. Ineligible jobs always retain the full
provider operation, even when their curve, keys or messages match Ironwood. -/
structure Request (p : Parallel.Plan) where
  job : MixedShielded.Job
  position : Nat
  packet : Option Json
  group : Option (Batch.Group p)

private def request (p : Parallel.Plan) (limits : Limits) (localSapling : Bool)
    (job : MixedShielded.Job × Nat) : Except String (Request p) := do
  let (j,i) := job
  if localSapling && j.pool == .sapling then return ⟨j,i,none,none⟩
  let packet ← NU8RedJubjub.request p.owner.session p.mixed limits i j
  let group := (select p i).filter Batch.eligible
  return ⟨j,i,some (if group.isSome then packet.setObjVal! "skipSpendAuth" (toJson true) else packet),group⟩

private abbrev wireError := NU8LocalSapling.wireFailure

abbrev ExtraCheck := Nat → MixedShielded.Job → MixedShielded.Evidence → IO (Except Acceptance.Failure Unit)

/-- The extra checks implement explicitly selected primitive realizations,
not authorization bypasses. The mandatory association also runs in Ready. -/
def run (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p) (limits : Limits) (native : String)
    (trace : IO.Ref (List Json)) (checkFull checkResidual : ExtraCheck)
    (localSapling : Option NU8LocalSapling.Gate := none) :
    IO (Except Acceptance.Failure (List (Batch.Reply p))) := do
  let .ok requests := p.shielded.zipIdx.mapM (request p limits localSapling.isSome)
    | return .error (wireError "unsupported")
  let nativeRequests := requests.filterMap (·.packet)
  let mut packets ← if localSapling.isSome then do
    unless NU8ParallelWire.admit limits.requestBytes 0 nativeRequests do
      return .error (wireError "limit")
    pure []
  else
    match ← collectWithTrace limits native nativeRequests trace with
    | .error e => return .error (wireError e)
    | .ok packets => pure packets
  let mut replies := #[]
  let mut reached := #[]
  let mut used := 0
  for r in requests do
    let some q := r.packet
      | let some gate := localSapling | return .error (wireError "cardinality")
        match ← gate r.position r.job with
        | .error e => return .error e
        | .ok e =>
          let answer : Batch.Reply p := .individual e false
          if let .error f := Batch.check r.position r.job answer then return .error (mixedError f)
          replies := replies.push answer
          continue
    let packet ← if localSapling.isSome then do
      let raw ← process limits native (NU8Framing.line q)
      used := used + raw.toOption.elim 0 String.utf8ByteSize
      if used > limits.outputBytes then return .error (wireError "limit")
      let read := frames [q] raw
      reached := read.rows.foldl Array.push reached
      trace.set reached.toList
      match read.result with
      | .ok [response] => pure response
      | .ok _ => return .error (wireError "cardinality")
      | .error e => return .error (wireError e)
    else
      match packets with
      | [] => return .error (wireError "cardinality")
      | response :: rest => packets := rest; pure response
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
          pure (.individual (.mk e.derived (proof :: receipts ++ [binding])) true)
        | .ok (.inr certificate) => pure (.aggregate g residual certificate)
    if let .error f := Batch.check r.position r.job answer then return .error (mixedError f)
    replies := replies.push answer
  return .ok replies.toList

end Zcash.Runtime.NU8BatchWire
