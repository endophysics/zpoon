module

public import Zcash.Runtime.NU8AcceptanceSession
import all Zcash.Runtime.NU8AcceptanceSessionInput
import all Zcash.Runtime.NU8Acceptance

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession

open Lean Zcash.Experimental.NU8 Acceptance NU8Acceptance
open Zcash.Runtime.NU8Capacity
open Zcash.Runtime.NU8Capacity.AcceptanceWorker (InstallCell)

/-- Three real lines: append an original candidate, submit an old-generation
    resume for it, then append a second candidate at the new generation. -/
structure TrioWire (initial : Retained.Controller) (a b : Retained.Input) where
  first : String
  stale : String
  last : String
  firstBytes : Nat
  staleBytes : Nat
  lastBytes : Nat
  firstDecoded : decode first = .ok ⟨initial.session,initial.generation,.change [] [a]⟩
  staleDecoded : decode stale = .ok ⟨initial.session,initial.generation,.resume a⟩
  lastDecoded : decode last = .ok ⟨initial.session,initial.generation+1,.change [] [b]⟩

namespace TrioWire

def fieldsFor (resume : Bool) : List String :=
  if resume then ["op","session","generation","block"] else ["op","session","generation","detach","blocks"]

/-- Original canonical JSONL, with its owner fields, original block bytes
    and ABI-bounded arrival time. It does not assume command decode success. -/
structure CandidateSyntax (resume : Bool) (line : String) (session generation : Nat) (source : Retained.Input) where
  value : Json
  block : Json
  parsed : Json.parse line = .ok value
  canonical : value.compress = line
  shape : ∃ obj, value.getObj? = .ok obj ∧ obj.size = (fieldsFor resume).length ∧
    (fieldsFor resume).all (obj.contains ·) = true
  owner : value.getObjValAs? Nat "session" = .ok session
  age : value.getObjValAs? Nat "generation" = .ok generation
  op : value.getObjValAs? String "op" = .ok (if resume then "resume" else "switch")
  payload : if resume then value.getObjVal? "block" = .ok block else
    value.getObjValAs? (List Nat) "detach" = .ok [] ∧ value.getObjValAs? (List Json) "blocks" = .ok [block]
  inputShape : ∃ obj, block.getObj? = .ok obj ∧ obj.size = 2 ∧
    ["sourceHex","receivedAt"].all (obj.contains ·) = true
  received : block.getObjValAs? Nat "receivedAt" = .ok source.receivedAt
  receivedABI : source.receivedAt < 2 ^ 64
  raw : (block.getObjVal? "sourceHex" >>= Zcash.Runtime.WireV7.Transport.decodeHex) = .ok source.raw

theorem CandidateSyntax.decoded {resume line session generation source}
    (wire : CandidateSyntax resume line session generation source) :
    decode line = .ok ⟨session,generation,if resume then .resume source else .change [] [source]⟩ := by
  obtain ⟨value,block,parsed,canonical,shape,owner,age,op,payload,inputShape,received,width,raw⟩ := wire
  obtain ⟨obj,atObj,count,fields⟩ := shape
  obtain ⟨inputObj,atInput,inputCount,inputFields⟩ := inputShape
  cases resume
  · obtain ⟨detach,blocks⟩ := payload
    simp only [fieldsFor,Bool.false_eq_true,↓reduceIte] at fields count op
    simp only [NU8Acceptance.decode,parsed,bind,Except.bind,canonical,beq_self_eq_true,↓reduceIte,
      owner,age,op,NU8Acceptance.exact,atObj,count,fields,Bool.and_true,pure,Except.pure,
      detach,blocks,List.mapM_cons,List.mapM_nil,NU8Acceptance.input,atInput,inputCount,inputFields,
      received,Nat.not_le_of_lt width,Bool.false_eq_true]
    cases h : block.getObjVal? "sourceHex" <;> simp_all [bind,Except.bind]
  · simp only [fieldsFor,↓reduceIte] at fields count op payload
    simp only [NU8Acceptance.decode,parsed,bind,Except.bind,canonical,beq_self_eq_true,↓reduceIte,
      owner,age,op,NU8Acceptance.exact,atObj,count,fields,Bool.and_true,pure,Except.pure,
      payload,NU8Acceptance.input,atInput,inputCount,inputFields,received,Nat.not_le_of_lt width]
    cases h : block.getObjVal? "sourceHex" <;> simp_all [bind,Except.bind]

def ofSyntax {initial a b first stale last} (firstBytes staleBytes lastBytes : Nat)
    (appendFirst : CandidateSyntax false first initial.session initial.generation a)
    (oldResume : CandidateSyntax true stale initial.session initial.generation a)
    (appendLast : CandidateSyntax false last initial.session (initial.generation+1) b) :
    TrioWire initial a b :=
  ⟨first,stale,last,firstBytes,staleBytes,lastBytes,
    appendFirst.decoded,oldResume.decoded,appendLast.decoded⟩

abbrev FirstReady (initial : Retained.Controller) (a : Retained.Input) :=
  Ready (scope initial.active.state.view initial.generation a)

abbrev LastReady {initial a} (b : Retained.Input) (ok : FirstReady initial a) :=
  let middle := RetainedCore.install ok
  Ready (scope middle.active.state.view middle.generation b)

def frames {initial a b} (wire : TrioWire initial a b) : List Frame :=
  [.line wire.first wire.firstBytes,.line wire.stale wire.staleBytes,.line wire.last wire.lastBytes]

def start {initial a b} (wire : TrioWire initial a b) : Cursor := ⟨(initial,none),1,none,wire.frames⟩

def accepted {initial a b} (wire : TrioWire initial a b) (ok : FirstReady initial a) : Cursor :=
  ⟨(RetainedCore.install ok,none),2,none,wire.frames.tail⟩

def continued {initial a b} (wire : TrioWire initial a b) (ok : FirstReady initial a) : Cursor :=
  ⟨(RetainedCore.install ok,none),3,none,wire.frames.tail.tail⟩

def finished {initial a b} (_ : TrioWire initial a b) {ok : FirstReady initial a} (last : LastReady b ok) : Cursor :=
  ⟨(RetainedCore.install last,none),4,none,[]⟩

def script (initial : Retained.Controller) (x y : SourceHistory.Input) : Script :=
  fun _ generation _ => .accept (if generation = initial.generation then x else y)

theorem selectsFirst {initial a b} (wire : TrioWire initial a b) :
    nextInput initial wire.frames none = (some (.ok (.change [] [a]),wire.firstBytes,none),wire.frames.tail) := by
  simp [nextInput,nextDecoded,resolvedInput,frames,Frame.decoded,wire.firstDecoded,Except.map,Command.matches]

theorem selectsStale {initial a b} (wire : TrioWire initial a b) (ok : FirstReady initial a) :
    nextInput (RetainedCore.install ok) wire.frames.tail none =
      (some (.error (.stale "session/generation"),wire.staleBytes,none),wire.frames.tail.tail) := by
  simp [nextInput,nextDecoded,resolvedInput,frames,Frame.decoded,wire.staleDecoded,Except.map,Command.matches,RetainedCore.install]

theorem selectsLast {initial a b} (wire : TrioWire initial a b) (ok : FirstReady initial a) :
    nextInput (RetainedCore.install ok) wire.frames.tail.tail none =
      (some (.ok (.change [] [b]),wire.lastBytes,none),[]) := by
  simp [nextInput,nextDecoded,resolvedInput,frames,Frame.decoded,wire.lastDecoded,Except.map,Command.matches,RetainedCore.install]

theorem firstScript {initial x y} : script initial x y initial.active.state.view initial.generation a = .accept x := by
  simp [script]

theorem lastScript {initial a x y} (ok : FirstReady initial a) :
    let c := RetainedCore.install ok
    script initial x y c.active.state.view c.generation b = .accept y := by
  simp [script,RetainedCore.install]

private theorem acceptsOnly {m build plan raw i} {c : Retained.Controller}
    (planned : plan c.active.state.view c.generation raw = .accept i) :
    ∀ result, expected m build none plan c.active.state.view c.generation raw result → result.isOk = true := by
  intro result source
  obtain ⟨_,_,_,same⟩ := expected_success source planned
  rw [same]
  rfl

/-- A classification of a reached chronological prefix, retaining the
    concrete command trace, result and source fact for each actual turn. -/
inductive Trace (cfg : Context) (m : Meaning) (x y : SourceHistory.Input)
    {initial a b} (wire : TrioWire initial a b) (cell : InstallCell) (origin : World) : Cursor → World → Prop where
  | start : Trace cfg m x y wire cell origin wire.start origin
  | first {ok : FirstReady initial a}
      (turn : RecordedTurn cfg (expected m cfg.providers.scripts.pq.identity none (script initial x y)) cell
        wire.start (wire.accepted ok) origin t)
      (result : turn.result = switched [] [a] none ⟨RetainedCore.install ok,none,1⟩)
      (checked : Verdict (expected m cfg.providers.scripts.pq.identity none (script initial x y)) initial a (.ok ok))
      (one : turn.visits.length = 1) : Trace cfg m x y wire cell origin (wire.accepted ok) t
  | skip {ok : FirstReady initial a}
      (prior : Trace cfg m x y wire cell origin (wire.accepted ok) s)
      (turn : RecordedTurn cfg (expected m cfg.providers.scripts.pq.identity none (script initial x y)) cell
        (wire.accepted ok) (wire.continued ok) s t)
      (result : turn.result = refused (RetainedCore.install ok) none (.stale "session/generation"))
      (empty : turn.visits = [])
      (checked : Verdict (expected m cfg.providers.scripts.pq.identity none (script initial x y)) initial a (.ok ok)) :
      Trace cfg m x y wire cell origin (wire.continued ok) t
  | last {ok : FirstReady initial a} {last : LastReady b ok}
      (prior : Trace cfg m x y wire cell origin (wire.continued ok) s)
      (turn : RecordedTurn cfg (expected m cfg.providers.scripts.pq.identity none (script initial x y)) cell
        (wire.continued ok) (wire.finished last) s t)
      (result : turn.result = switched [] [b] none ⟨RetainedCore.install last,none,1⟩)
      (checked : Verdict (expected m cfg.providers.scripts.pq.identity none (script initial x y))
        (RetainedCore.install ok) b (.ok last))
      (one : turn.visits.length = 1) : Trace cfg m x y wire cell origin (wire.finished last) t

private theorem matchInput {cfg judge cell before after s t input rest}
    (turn : RecordedTurn cfg judge cell before after s t)
    (chosen : nextInput before.installed.1 before.remaining before.lookAhead = (some input,rest)) :
    turn.input = input ∧ turn.remaining = rest := by
  obtain ⟨same,remaining⟩ := Prod.mk.inj (turn.chosen.symm.trans chosen)
  exact ⟨Option.some.inj same,remaining⟩

private theorem errorTurn {judge check batch c pending s why r t visits}
    (turn : SourceTurn judge check batch c pending s (.error why) r t visits) :
    r = refused c pending why ∧ visits = [] := by
  cases turn
  exact ⟨rfl,rfl⟩

theorem classify {cfg m x y initial a b cell origin before s} {wire : TrioWire initial a b}
    (history : RecordedPrefix cfg (expected m cfg.providers.scripts.pq.identity none (script initial x y)) cell
      wire.start origin before s) : Trace cfg m x y wire cell origin before s := by
  induction history with
  | start => exact .start
  | snoc _ turn ih =>
    cases ih with
    | start =>
      obtain ⟨selected,rest⟩ := matchInput turn wire.selectsFirst
      have ran := turn.turn
      rw [selected] at ran
      obtain ⟨ok,result,checked,one⟩ := ran.appendOne (acceptsOnly firstScript)
      have after := turn.advanced
      rw [selected,rest,result] at after
      change _ = wire.accepted ok at after
      cases after
      exact .first turn result checked one
    | first prior result checked one =>
      let ok : FirstReady initial a := by assumption
      obtain ⟨selected,rest⟩ := matchInput turn (wire.selectsStale ok)
      have ran := turn.turn
      rw [selected] at ran
      obtain ⟨refused,empty⟩ := errorTurn ran
      have after := turn.advanced
      rw [selected,rest,refused] at after
      change _ = wire.continued ok at after
      cases after
      exact .skip (.first prior result checked one) turn refused empty checked
    | skip prior stale refused empty firstChecked =>
      let ok : FirstReady initial a := by assumption
      obtain ⟨selected,rest⟩ := matchInput turn (wire.selectsLast ok)
      have ran := turn.turn
      rw [selected] at ran
      obtain ⟨last,result,checked,one⟩ := ran.appendOne (acceptsOnly (lastScript ok))
      have after := turn.advanced
      rw [selected,rest,result] at after
      change _ = wire.finished last at after
      cases after
      exact .last (.skip prior stale refused empty firstChecked) turn result checked one
    | last => cases turn.chosen

/-- The nonempty three-line stream finishes on the second checked child.
    The trace exposes both single checker visits and the intervening stale
    invocation with no check and no change of controller. -/
theorem completed {cfg m x y initial a b origin returned t} (wire : TrioWire initial a b)
    (record : RecordedSession cfg (expected m cfg.providers.scripts.pq.identity none (script initial x y))
      wire.start origin returned t) :
    ∃ (first : FirstReady initial a) (last : LastReady b first) (cell : InstallCell) (entered eof : World),
      Trace cfg m x y wire cell entered (wire.finished last) eof ∧ returned = RetainedCore.install last := by
  obtain ⟨cell,last,_,entered,eof,_,_,_,history,empty,_,_,_,_,returned⟩ := record.reached
  have stage := classify (wire := wire) history
  cases stage with
  | start | first | skip => cases empty
  | last prior turn result checked one => exact ⟨_,_,cell,entered,eof,.last prior turn result checked one,returned⟩

end TrioWire
end Zcash.Runtime.NU8AcceptanceSession
