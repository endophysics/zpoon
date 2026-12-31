module

public import Zcash.Runtime.NU8WorkerCapacity
public import Zcash.Runtime.NU8ReportRefinementDelivery
import all Zcash.Runtime.NU8RouteCapacity
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8Report
import all Zcash.Runtime.NU8ReportRefinementSelected

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Selection
open Lean Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Experimental.NU8.Selection Zcash.Runtime.Historical

/-- The selected services are fixed for the command. Neither the provider
choice nor the per-command ledger changes on the second edge. -/
structure Endpoint where
  historical : BranchProbe.Providers
  providers : NU8Acceptance.Providers
  action : NU8AttemptCapacity.Action
  attempts : NU8Report.Attempts
  memo : Option (IO.Ref ProtocolSinsemilla.Memo)

def Endpoint.validators (e : Endpoint) (limit : Nat) : Validators IO :=
  recordedValidators e.historical e.providers e.action e.attempts id (fun _ => none) e.memo limit

/-- A source transition at this exact prefix, with transport and operating
conditions for *its* jobs. No premise about a successful validation, a
successful replay, or a retained child's equality with the expected tip. -/
def EdgeSupply (e : Endpoint) (limit : Nat) (m : Meaning) (live : World → Prop)
    (c : Controller) (x : Request) (s : World) (price : Vector) (after : State → Prop) : Prop :=
  let p := e.providers
  let parent := c.active.image.phase.view
  let raw := x.block.source
  let q := modernScope c x
  ∃ i : SourceHistory.Input, ∃ trees mmr plan r rows job cut width,
    SupportedSource m parent c.generation raw i ∧ SourceAllowed m parent c.generation raw i p.scripts.pq.identity ∧
    SourceHistory.Canonical m parent c.generation raw i trees mmr ∧
    Admitted m q (i.fill trees mmr) plan p.scripts.pq.identity r ∧
    (MixedShielded.jobs plan).mapM (NU8ResourceTransport.project plan.prepared) = .ok rows ∧
    Transport.OldCoordinates plan raw.raw.size ∧ NU8AttemptCapacity.Profile p q ∧
    ModernRun p live s job ∧
    price = serial (workerNeed m parent c.generation raw i p c.session job plan r rows)
      (spoolRowNeed cut width) ∧
    after = (fun child => child = (i.fill trees mmr).after parent ∧ Source m q child) ∧
    (∀ host, Covers host (spoolRowNeed cut width) → ModernSpool live e.attempts
      (modernPreparation e.historical p e.action e.memo limit c.session q) s host) ∧
    (∀ host, CoveredWorker host p m q i.block c.session job plan r →
      ∀ u, ModernStart s u →
        WorkerPrimitives live p e.action m q (i.fill trees mmr) c.session job u ∧
        WorkerCollectors live p e.action q (i.fill trees mmr) c.session job plan r u)

/-- A checked historical predecessor is supplied by the retained book. From
that cut the original occurrences, actual issued worlds and budget determine
all activation/modern calls. The result is the CLI's actual commit readout
and the same selected source/charge theorem used by monetary consumers. -/
theorem publish_recorded_source {m root paid tip ss line budget full s live supervisor demand} {host : Vector}
    (e : Endpoint) (replay : NU8Prefix.Replay)
    (command : PublishCommand ss line (ticket ss.book tip) budget full)
    (domain : SupportedBook m root paid ss.book tip)
    (operatorRoom : ss.capacity = none ∨ ∃ n, ss.capacity = some n ∧ host .replayEdges ≤ n)
    (budgetRoom : (replacement ss.book.current.active tip.path).length ≤ budget)
    (cover : Covers host (publicationNeed line ss.book tip demand))
    (ready : e.providers.sapling.supervision = some supervisor)
    (noConflict : (e.providers.localRedJubjub && e.providers.localSapling.isSome) = false)
    (noCompare : e.providers.redpallas = none)
    (effects : NU8AttemptCapacity.Effects e.providers live)
    (confirm : NU8AttemptCapacity.Live live supervisor.confirm)
    (sources : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
        (handles ss.book.current.active tip.path) = .ok base →
      Itinerary (e.validators (ss.book.current.generation + budget))
        (EdgeSupply e (ss.book.current.generation + budget) m live) tip.path
        ⟨base,ss.book.current.generation,ss.book.current.session⟩
        (replacement ss.book.current.active tip.path) s demand)
    (laws : let v := e.validators (ss.book.current.generation + budget)
            ∀ result t, publishM v ss.book (ticket ss.book tip) s = .ok result t →
              ∀ call a w, LiveBook.PublishCall v ss.book (ticket ss.book tip) s t call a w → call.Facts m paid)
    (initial : live s) :
    let v := e.validators (ss.book.current.generation + budget)
    line.utf8ByteSize + 1 ≤ host .inputFrameBytes ∧
    At (operated replay ss line e.historical e.providers e.attempts e.memo e.action) s
      (fun result t => live t ∧ result.2 = true ∧ result.1.saved = none) ∧
    At (publishM v ss.book (ticket ss.book tip)) s (fun result t => live t ∧ result.status = .published ∧
      Matches result.book.current.active tip.path ∧
      result.progress = (replacement ss.book.current.active tip.path).length ∧
      LiveBook.Sound m root paid result.book ∧
      (∀ a ∈ LiveBook.entries ss.book result, paid a) ∧
      (¬ Parallel.SpendBatch.TranscriptBad ((LiveBook.entries ss.book result).map Parallel.SpendBatch.OwnedEntry.observation) →
        LiveBook.Authorized m root ss.book (ticket ss.book tip) result)) := by
  obtain ⟨base,cut⟩ := selected_rewind ss.book tip domain.live
  have routeRoom : Covers host (schedule [selectionStorage ss.book, selectionReplay ss.book tip, demand]) :=
    cover.trans (schedule_member (by simp))
  have room : (ticket ss.book tip).withinCapacity (ss.capacityFor (ticket ss.book tip)) = true := by
    rcases operatorRoom with auto | ⟨n,selected,enough⟩
    · exact capacity_default ss tip auto
    · exact capacity_supplied selected (routeRoom.trans (schedule_member (by simp))) enough
  have rebuild := (sources base cut).rebuild (n := 0) (budget := ss.book.current.generation + budget)
    (live := live) (host := host) (routeRoom.trans (schedule_member (by simp)))
    (Nat.add_le_add_left budgetRoom _) (by
      intro c x t price after edge active enough funded
      obtain ⟨i,trees,mmr,plan,r,rows,job,_,width,d,valid,_canon,admitted,shape,coordinates,profile,
        rounds,rfl,rfl,spool,services⟩ := edge
      exact reached_source_at (old := e.historical) (action := e.action) (session := c.session)
        (attempts := e.attempts) (memo := e.memo) (job := job) (host := host)
        d valid admitted shape enough ready noConflict noCompare profile effects confirm
        ⟨rounds,coordinates,funded.trans (left _ _),spool host (funded.trans (right _ _)),
          fun h u start => (services host h u start).1,fun h u start => (services host h u start).2⟩ active
    ) initial
  have published := settle_complete domain.nominated rfl cut rebuild
  have ok := published.weaken fun _ _ h => And.intro h.1 h.2.1
  have observed := operate_publish_covered (r := replay) (old := e.historical) (p := e.providers)
    (attempts := e.attempts) (action := e.action) (memo := e.memo) command room ok
  have certified := published_source domain.history (published.weaken fun _ _ h => h.2.1) laws
  refine ⟨?_,observed,?_⟩
  · exact publication_command_covered cover
  · exact (At.unique published certified).weaken (fun _ _ ⟨h,readback⟩ =>
      ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,readback⟩)

/-- The CLI operation, install and report sequence, with its private response
projected away only after the terminal frame. The standard owner-bound
publisher remains the only source of the result. -/
@[no_expose] def servedPublication (e : Endpoint) (replay : NU8Prefix.Replay)
    (installed : IO.Ref NU8Selection.Session) (ss : NU8Selection.Session)
    (line : String) (invocation : Nat) : IO NU8Selection.Session := do
  let result ← NU8Report.publishThenReport (do
    let result ← NU8Selection.operate replay ss line e.historical e.providers e.attempts id
      (fun _ => none) e.memo e.action
    installed.set result.1
    return result) fun (next,response) =>
      NU8Selection.report replay next response invocation (line.utf8ByteSize + 1) (some e.attempts)
  return result.1

open NU8ReportRefinement in
/-- Apply the selected-source result at the actual CLI installation point.
The report capacity is negotiated on this immutable post-install snapshot;
no pre-publication report is assumed to have its size or its owner. -/
theorem serve_publication {e : Endpoint} {ss line key budget full s} {post : Result → Prop}
    {installed : IO.Ref NU8Selection.Session} {replay invocation} {host : Vector}
    (command : PublishCommand ss line key budget full)
    (room : key.withinCapacity (ss.capacityFor key) = true)
    (selected : At (publishM (e.validators (ss.book.current.generation + budget)) ss.book key) s
      (fun r _ => r.status = .published ∧ post r))
    (storage : ∀ result t, publishM (e.validators (ss.book.current.generation + budget)) ss.book key s =
        .ok result t → result.status = .published →
      ∃ u, (installed.set {ss with book := result.book, saved := none} : IO Unit) t = .ok () u ∧
        let plan := selectPublicationReport replay ss key.rank full result invocation (line.utf8ByteSize + 1)
          (some e.attempts)
        ∃ extent, plan.DemandAt u extent ∧ Covers host (reportNeed plan extent) ∧
          ReportDeliveryAvailable plan u
            ⟨host .observationFrameBytes,host .observationBytes,host .observationPayloadBytes⟩) :
    At (servedPublication e replay installed ss line invocation) s (fun next _ =>
      ∃ result, post result ∧ next = {ss with book := result.book, saved := none} ∧
        result.status = .published ∧
        let plan := selectPublicationReport replay ss key.rank full result invocation (line.utf8ByteSize + 1)
          (some e.attempts)
        ∃ u extent, plan.DemandAt u extent ∧ extent.wireBytes ≤ host .observationBytes ∧
          extent.bytes ≤ host .observationPayloadBytes ∧ extent.frames ≤ host .observationFrames ∧
          (NU8Report.completeFrame plan.outcome extent.bytes extent.highWater).utf8ByteSize ≤
            host .observationFrameBytes) := by
  obtain ⟨result,t,ran,published,fact⟩ := selected
  obtain ⟨u,written,extent,measured,covered,sink⟩ := storage result t ran published
  obtain ⟨z,delivered⟩ := selectedReport_deliver_available sink
  have run : NU8Selection.operate replay ss line e.historical e.providers e.attempts id
      (fun _ => none) e.memo e.action s = .ok (NU8Selection.publishResponse ss key.rank full result) t := by
    simp only [operate_publish command,room,Bool.true_eq_false,and_false,↓reduceIte]
    apply bind_run ran
    rfl
  refine ⟨_,z,?_,result,fact,rfl,published,u,extent,measured,covered .observationBytes,
    covered .observationPayloadBytes,covered .observationFrames,
    (measuredReport_last_frame (SelectedReport.demand_is_measured measured)).trans
      (covered .observationFrameBytes)⟩
  unfold servedPublication NU8Report.publishThenReport
  apply bind_run (t := z)
  · apply bind_run (t := u) (a := NU8Selection.publishResponse ss key.rank full result)
    · apply bind_run run
      apply bind_run written
      rfl
    · apply bind_run delivered
      rfl
  · rfl

end Zcash.Runtime.NU8Capacity.Selection
