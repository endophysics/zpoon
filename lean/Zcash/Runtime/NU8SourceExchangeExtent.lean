module

public import Zcash.Experimental.NU8.Resources.RouteCapacity
public import Zcash.Runtime.NU8ResourceTransport
public import Zcash.Runtime.NU8Recovery
import all Zcash.Runtime.Historical.ScriptBackend
import all Zcash.Runtime.V7PQDriver

@[expose] public section

namespace Zcash.Runtime.NU8Capacity
open Lean Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Pools.Transparent.Script

/-- One complete exchange, not a byte count supplied by a caller. The native
alternative is reserved also when local ownership elides a call. -/
inductive SourceExchange where
  | script (request result : Json)
  | pq (request : Json)
  | recovery (job : Economics.RecoveryJob)

namespace SourceExchange

def eventRequest (context : Json) (pending : VM.Event) : Json :=
  Json.mkObj [("kind", .str "event"), ("context", context),
    ("event", Historical.ScriptBackend.eventJson pending)]

-- Keep the private historical endpoint and the source projection definitionally aligned.
private theorem script_request (c e) : eventRequest c e = Historical.ScriptBackend.eventRequest c e := rfl

/-- Script uses one compact singleton array, including its LF. PQ/recovery use
NU8Framing.line. Both provider replies echo the source where required. -/
def request : SourceExchange → Json
  | .script q _ => .arr #[q]
  | .pq q => q
  | .recovery job => NU8Recovery.request job

def requestBytes (x : SourceExchange) : Nat :=
  match x with
  | .script .. => x.request.compress.utf8ByteSize + 1
  | _ => NU8Framing.extent x.request

def replyBytes : SourceExchange → Nat
  | .script q result =>
    (Json.arr #[Json.mkObj [("request",q),("result",result)]]).compress.utf8ByteSize + 1
  | .pq q => V7PQ.replyCapacity q
  | .recovery j => NU8Recovery.replyCapacity j (NU8Recovery.request j)

def line (x : SourceExchange) : String :=
  match x with
  | .script .. => x.request.compress ++ "\n"
  | _ => NU8Framing.line x.request

theorem request_bound (x : SourceExchange) : x.line.utf8ByteSize ≤ x.requestBytes := by
  cases x with
  | script q result => simp only [line,requestBytes,String.utf8ByteSize_append]; exact Nat.le_refl _
  | pq q => exact NU8Framing.line_le_extent _
  | recovery j => exact NU8Framing.line_le_extent _

/-- Use the full event ordinal, including local candidates, but generate no
provider request for a candidate. Clear only the answer before the request. -/
def scriptEvent (context : Nat → Json) (entry : Nat × VM.Event) : Option SourceExchange :=
  let c := context entry.1
  match entry.2 with
  | .attempt _ => none
  | .hash site alg input output =>
    some (.script (eventRequest c (.hash site alg input .empty)) (.str (LegacyIdentity.encodeHex output)))
  | .verify trial digest answer =>
    some (.script (eventRequest c (.verify trial digest false)) (.bool answer))

def pqEvent (id : String) (r : Authorization.PQ.Receipt) : Option SourceExchange := do
  let h := r.header
  match r.event with
  | .hash site double input _ =>
    let bound ← (V7PQ.binding id h site).toOption
    return .pq (V7PQ.hashRequest bound double input)
  | .verify site key signature _ =>
    let bound ← (V7PQ.binding id h site).toOption
    return .pq (V7PQ.verifyRequest bound h key signature)

/-- A recovery refusal may echo the request; success is budgeted by the full
Action inventory. Empty jobs are answered without a native call. -/
def recoveryCalls (j : Economics.RecoveryJob) : List SourceExchange :=
  if j.actions.isEmpty then [] else [.recovery j]

end SourceExchange

/-- Ordered receipts of the source execution. Use the actual prepared old
plan for version and branch, not a synthetic transaction type. On an allowed
source the checker pairs every record with its corresponding prepared job. -/
def sourceExchanges (session : Nat) (p : Policy.Prepared) (r : Answers)
    (recovery : Economics.RecoveryJob) : List SourceExchange :=
  let job := p.request.parameters.job
  let id := s!"{session}:{job}"
  let origin := Json.mkObj [("session",toJson session),("generation",toJson job),
    ("block",.str p.block.headerId.displayHex),("fingerprint",.str p.block.fingerprint.displayHex)]
  let legacy := r.scripts.legacy.records.flatMap fun recd =>
    recd.events.zipIdx.filterMap fun (event, ordinal) =>
      SourceExchange.scriptEvent (V7LegacyProbe.eventContext id job recd.input) (ordinal,event)
  let pq := r.scripts.pq.records.flatMap fun recd => recd.calls.filterMap (SourceExchange.pqEvent id)
  let jobs := (OldScript.plan p).toOption.getD []
  let old := (jobs.zip r.old.records).flatMap fun (j, recd) =>
    recd.events.zipIdx.filterMap fun (event,ordinal) =>
      SourceExchange.scriptEvent (NU8OldScript.eventContext origin job j) (ordinal,event)
  legacy ++ pq ++ old ++ SourceExchange.recoveryCalls recovery

/-- Each typed observation is accounted separately by `Transport.wire`.
Here reserve storage for the ordered source/request and response pairs. -/
def sourceExchangeExtent (session : Nat) (p : Policy.Prepared) (r : Answers)
    (recovery : Economics.RecoveryJob) : ProviderExtent :=
  let xs := sourceExchanges session p r recovery
  ⟨Extent.ofSizes (xs.map SourceExchange.requestBytes),
   Extent.ofSizes (xs.map SourceExchange.replyBytes),
   Extent.ofSizes (xs.map fun x => x.requestBytes + x.replyBytes)⟩

theorem sourceExchange_covered {session p r recovery x}
    (reached : x ∈ sourceExchanges session p r recovery) :
    let need := sourceExchangeExtent session p r recovery
    x.line.utf8ByteSize ≤ need.requests.peakBytes ∧ x.replyBytes ≤ need.replies.peakBytes ∧
      x.line.utf8ByteSize + x.replyBytes ≤ need.records.peakBytes := by
  refine ⟨x.request_bound.trans (Extent.member_peak (List.mem_map_of_mem reached)),
    Extent.member_peak (List.mem_map_of_mem reached), ?_⟩
  exact (Nat.add_le_add_right x.request_bound _).trans
    (Extent.member_peak (List.mem_map.mpr ⟨x,reached,rfl⟩))

theorem sourceExchange_refusal {session p r recovery pre x rest}
    (atStop : sourceExchanges session p r recovery = pre ++ x :: rest) :
    let need := sourceExchangeExtent session p r recovery
    (Extent.ofSizes ((pre ++ [x]).map SourceExchange.requestBytes)).bytes ≤ need.requests.bytes ∧
    (Extent.ofSizes ((pre ++ [x]).map SourceExchange.replyBytes)).bytes ≤ need.replies.bytes ∧
    (Extent.ofSizes ((pre ++ [x]).map fun y => y.requestBytes + y.replyBytes)).bytes ≤ need.records.bytes := by
  simp only [sourceExchangeExtent, atStop, List.map_append, List.map_cons, List.map_nil]
  exact ⟨(Extent.rejected_prefix ..).1,(Extent.rejected_prefix ..).1,(Extent.rejected_prefix ..).1⟩

end Zcash.Runtime.NU8Capacity
