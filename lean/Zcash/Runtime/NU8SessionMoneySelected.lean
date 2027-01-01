import Zcash.Runtime.NU8SelectionSession
import Zcash.Runtime.NU8SessionMoneyRecorded

namespace Zcash.Runtime.NU8Capacity.Selection

open Zcash.Experimental.NU8 Acceptance Monetary
open Zcash.Experimental.NU8.Selection
open Zcash.Runtime.Historical

/-- One command in the actual measured selector trace. Proofs about its
monetary disposition may use the actual validator and attempt spool. -/
structure SelectorMonetarySite where
  endpoint : Endpoint
  before : Book
  after : Book
  entry : World
  exit : World
  delta : SelectorDelta endpoint before after entry exit

inductive SelectorSessionRun.Reaches (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (action : Option NU8Acceptance.ActionCheck) (replay : NU8Prefix.Replay)
    (installed : IO.Ref NU8Selection.Session) (reader : Frames.Reader) :
    {commands : List SelectorInput} → {invocation : Nat} → {state : NU8Selection.Session} → {s : World} →
    {final : NU8Selection.Session} → {exit : World} →
    SelectorSessionRun old modern action replay installed reader commands invocation state s final exit →
    SelectorMonetarySite → Prop where
  | here {input : SelectorInput} {state next : NU8Selection.Session}
      {tail invocation s t u v w z exit final attempts response}
      {readState : (installed.get : IO _) s = .ok state t}
      {readLine : reader.readMeasured t = .ok (.line input.line input.width) u}
      {spool : AttemptSpoolOpened attempts u v}
      {delta : SelectorDelta ⟨old,modern,action,attempts,none⟩ state.book next.book v w}
      {turn : NU8Selection.serveIteration replay installed old modern action id (fun _ => none) none reader
        invocation s = .ok (some (invocation+1)) z}
      {later : SelectorSessionRun old modern action replay installed reader tail (invocation+1) next z final exit} :
      Reaches old modern action replay installed reader
        (SelectorSessionRun.next readState readLine attempts response spool delta turn later)
        ⟨_,_,_,_,_,delta⟩
  | later {input : SelectorInput} {state next : NU8Selection.Session}
      {tail invocation s t u v w z exit final attempts response}
      {readState : (installed.get : IO _) s = .ok state t}
      {readLine : reader.readMeasured t = .ok (.line input.line input.width) u}
      {spool : AttemptSpoolOpened attempts u v}
      {delta : SelectorDelta ⟨old,modern,action,attempts,none⟩ state.book next.book v w}
      {turn : NU8Selection.serveIteration replay installed old modern action id (fun _ => none) none reader
        invocation s = .ok (some (invocation+1)) z}
      {later : SelectorSessionRun old modern action replay installed reader tail (invocation+1) next z final exit}
      {site : SelectorMonetarySite}
      (reached : Reaches old modern action replay installed reader later site) :
      Reaches old modern action replay installed reader
        (SelectorSessionRun.next readState readLine attempts response spool delta turn later) site

/-- Binding an opening family to an actual call imposes no laws on a
non-entered command or a different offer at the same ordinal. -/
structure SelectorTurnOpenings {m p} (boundary : Boundary m p) (site : SelectorMonetarySite) : Prop where
  check : ∀ key (request : Request) budget status
    (ran : completeM (site.endpoint.validators (site.before.current.generation + budget))
      site.before key request site.entry = .ok (site.after,status) site.exit),
    site.delta = .check key request budget status ran →
    SelectionLaws boundary (site.endpoint.validators (site.before.current.generation + budget)) [request]
  publish : ∀ key budget (result : Result) (same : result.book = site.after)
    (ran : publishM (site.endpoint.validators (site.before.current.generation + budget))
      site.before key site.entry = .ok result site.exit),
    site.delta = (same ▸ SelectorDelta.publish key budget result ran) →
    result.status = .published →
    SelectionLaws boundary (site.endpoint.validators (site.before.current.generation + budget)) (publicationInputs site.before)

private theorem SelectorDelta.individualMoney {m p} {boundary : Boundary m p} {e book next s t check}
    (delta : SelectorDelta e book next s t) (money : SessionMoney boundary book) (clean : DeterministicBook book)
    (action : e.action = some check) (unowned : e.providers.batch = none)
    (laws : SelectorTurnOpenings boundary ⟨e,book,next,s,t,delta⟩) :
    SessionMoney boundary next ∧ DeterministicBook next := by
  have checks (limit : Nat) : DeterministicChecks (e.validators limit) := by
    change DeterministicChecks (NU8MonetaryPublication.recordedSelectionChecks e.historical e.providers e.action
      e.attempts e.memo limit)
    rw [action]
    exact individual_recorded_checks unowned
  cases delta with
  | unchanged => exact ⟨money,clean⟩
  | configure _ | cancel | mode _ _ _ => exact ⟨money.reframe rfl rfl rfl,clean.reframe rfl rfl⟩
  | receive _ _ ran => exact ⟨money.receive ran,clean.receive ran⟩
  | detach _ ran => exact ⟨money.detach ran,clean.detach ran⟩
  | check key x budget status ran =>
    exact money.completeChecked clean (laws.check key x budget status ran rfl) (checks _) ran
  | publish key budget result ran =>
    have kept := clean.publish (checks _) ran
    by_cases ok : result.status = .published
    · have rules := laws.publish key budget result rfl ran rfl ok
      exact ⟨(money.publishChecked clean rules (checks _) ran).1,kept⟩
    · exact ⟨money.refuse ran ok,kept⟩

/-- Owner-free finite selection has the complete monetary inventory in the
actual EOF book. There is no sampler law or conditional exclusion. -/
theorem SelectorSessionRun.individualMoney {m p} {boundary : Boundary m p}
    {old modern check replay installed reader commands invocation state s final exit}
    (ran : SelectorSessionRun old modern (some check) replay installed reader commands invocation state s final exit)
    (unowned : modern.batch = none)
    (money : SessionMoney boundary state.book) (clean : DeterministicBook state.book)
    (laws : ∀ site, SelectorSessionRun.Reaches old modern (some check) replay installed reader ran site →
      SelectorTurnOpenings boundary site) :
    SessionMoney boundary final.book ∧ DeterministicBook final.book := by
  induction ran with
  | eof => exact ⟨money,clean⟩
  | next readState readLine attempts response spool delta turn later ih =>
    have here := SelectorSessionRun.Reaches.here (readState := readState) (readLine := readLine)
      (attempts := attempts) (response := response) (spool := spool) (delta := delta) (turn := turn) (later := later)
    obtain ⟨after,qualified⟩ := delta.individualMoney money clean rfl unowned (laws _ here)
    exact ih after qualified (fun site reached => laws site
      (.later (readState := readState) (readLine := readLine) (attempts := attempts) (response := response)
        (spool := spool) (delta := delta) (turn := turn) (later := later) reached))

end Zcash.Runtime.NU8Capacity.Selection
