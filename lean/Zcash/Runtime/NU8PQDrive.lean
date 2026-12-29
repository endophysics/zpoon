module

import all Init.Control.Except
import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.V7PQDriver
public import Zcash.Runtime.V7PQDriver
public import Zcash.Runtime.NU8PQDiagnosis
public import Zcash.Experimental.NU8.Resources.Collector

@[expose] public section

namespace Zcash.Runtime.NU8PQDrive
open Zcash.Experimental.NU8.Authorization
open Zcash.Experimental.NU8.Resources
open Lean
open Zcash.Runtime.WireV7.Transport

private def hashEffect (backend : V7PQ.Backend) (id : String) (h : PQ.Header)
    (site : PQ.VM.Site) (double : Bool) (input : ByteArray) : V7PQ.Driver ByteArray := do
  let .ok bound := V7PQ.binding id h site | throw "association"
  let request := Json.mkObj [("binding", bound),
    ("operation", .str (if double then "hash256" else "sha256")), ("input", V7PQ.hex input)]
  let .ok output := decodeHex (← V7PQ.exchange backend request "output") | throw "malformed"
  unless output.size == 32 do throw "malformed"
  pure output

private def verifyEffect (backend : V7PQ.Backend) (id : String) (h : PQ.Header)
    (site : PQ.VM.Site) (key signature : ByteArray) : V7PQ.Driver Bool := do
  let .ok bound := V7PQ.binding id h site | throw "association"
  match backend.mode with
  | .native => do
    let request := Json.mkObj [("binding", bound), ("operation", .str "verify"),
      ("key", V7PQ.hex key), ("signature", V7PQ.hex signature),
      ("message", V7PQ.hex h.input.message.val), ("context", V7PQ.hex h.ctx)]
    let .ok accepted := (← V7PQ.exchange backend request "accepted").getBool? | throw "malformed"
    pure accepted
  | .localBonsai _ =>
    pure (PQ.Bonsai.verify PQ.Bonsai.concrete key h.input.message.val h.ctx signature)

/-- World-indexed execution graph for the recursive driver. -/
private inductive Exec (backend : V7PQ.Backend) (id : String) (h : PQ.Header) :
    PQ.VM.Plan → Array PQ.Receipt → ST.Internal.Void IO.RealWorld →
    EST.Out IO.Error IO.RealWorld (Except String (List PQ.Receipt × Except PQ.VM.Failure Nat)) →
    List PQ.VM.Event → Option PQ.VM.Plan → Prop where
  | mismatch (neq : (h.session.build == backend.identity) = false) :
      Exec backend id h plan calls world (.ok (.error "identity") world) [] none
  | done (eq : (h.session.build == backend.identity) = true) :
      Exec backend id h (.done result) calls world (.ok (.ok (calls.toList, result)) world) [] none
  | hashIO (eq : (h.session.build == backend.identity) = true)
      (effect : (hashEffect backend id h site double input).run world = .error error after) :
      Exec backend id h (.hash site double input resume) calls world (.error error after) []
        (some (.hash site double input resume))
  | hashError (eq : (h.session.build == backend.identity) = true)
      (effect : (hashEffect backend id h site double input).run world = .ok (.error error) after) :
      Exec backend id h (.hash site double input resume) calls world (.ok (.error error) after) []
        (some (.hash site double input resume))
  | hashNext (eq : (h.session.build == backend.identity) = true)
      (effect : (hashEffect backend id h site double input).run world = .ok (.ok output) after)
      (tail : Exec backend id h (resume output)
        (calls.push (V7PQ.receipt h (.hash site double input output))) after result events stop) :
      Exec backend id h (.hash site double input resume) calls world result
        (.hash site double input output :: events) stop
  | verifyIO (eq : (h.session.build == backend.identity) = true)
      (effect : (verifyEffect backend id h site key sig).run world = .error error after) :
      Exec backend id h (.verify site key sig resume) calls world (.error error after) []
        (some (.verify site key sig resume))
  | verifyError (eq : (h.session.build == backend.identity) = true)
      (effect : (verifyEffect backend id h site key sig).run world = .ok (.error error) after) :
      Exec backend id h (.verify site key sig resume) calls world (.ok (.error error) after) []
        (some (.verify site key sig resume))
  | verifyNext (eq : (h.session.build == backend.identity) = true)
      (effect : (verifyEffect backend id h site key sig).run world = .ok (.ok accepted) after)
      (tail : Exec backend id h (resume accepted)
        (calls.push (V7PQ.receipt h (.verify site key sig accepted))) after result events stop) :
      Exec backend id h (.verify site key sig resume) calls world result
        (.verify site key sig accepted :: events) stop

private theorem driver_assoc {α β γ : Type} (x : V7PQ.Driver α)
    (f : α → V7PQ.Driver β) (g : β → V7PQ.Driver γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  funext world
  change EST.bind (EST.bind x.run (ExceptT.bindCont f)) (ExceptT.bindCont g) world =
    EST.bind x.run (ExceptT.bindCont (fun a => f a >>= g)) world
  unfold EST.bind
  cases x.run world with
  | error => rfl
  | ok r =>
    cases r with
    | error => rfl
    | ok a => rfl

private theorem hash_factor (backend : V7PQ.Backend) (id : String) (h : PQ.Header)
    (site : PQ.VM.Site) (double : Bool) (input : ByteArray)
    (resume : ByteArray → PQ.VM.Plan) (calls : Array PQ.Receipt)
    (world : ST.Internal.Void IO.RealWorld)
    (eq : (h.session.build == backend.identity) = true) :
    (V7PQ.drive backend id h (.hash site double input resume) calls).run world =
      (do let output ← hashEffect backend id h site double input
          V7PQ.drive backend id h (resume output)
            (calls.push (V7PQ.receipt h (.hash site double input output))) : V7PQ.Driver _).run world := by
  rw [V7PQ.drive.eq_def]
  simp only [eq, ↓reduceIte]
  unfold hashEffect
  cases hb : V7PQ.binding id h site with
  | error e => rfl
  | ok bound =>
    apply congrArg (fun (x : V7PQ.Driver _) => x.run world)
    rw [driver_assoc]
    apply bind_congr
    intro reply
    cases hx : decodeHex reply with
    | error e => simp only; rfl
    | ok output =>
      simp only
      split <;> rfl

private theorem verify_factor (backend : V7PQ.Backend) (id : String) (h : PQ.Header)
    (site : PQ.VM.Site) (key sig : ByteArray)
    (resume : Bool → PQ.VM.Plan) (calls : Array PQ.Receipt)
    (world : ST.Internal.Void IO.RealWorld)
    (eq : (h.session.build == backend.identity) = true) :
    (V7PQ.drive backend id h (.verify site key sig resume) calls).run world =
      (do let accepted ← verifyEffect backend id h site key sig
          V7PQ.drive backend id h (resume accepted)
            (calls.push (V7PQ.receipt h (.verify site key sig accepted))) : V7PQ.Driver _).run world := by
  rw [V7PQ.drive.eq_def]
  simp only [eq, ↓reduceIte]
  unfold verifyEffect
  cases hb : V7PQ.binding id h site with
  | error e => rfl
  | ok bound =>
    cases hm : backend.mode with
    | localBonsai identity => rfl
    | native =>
      apply congrArg (fun (x : V7PQ.Driver _) => x.run world)
      rw [driver_assoc]
      apply bind_congr
      intro reply
      cases hx : reply.getBool? with
      | error e => rfl
      | ok accepted => rfl

private theorem exec_erases {backend id h plan calls world result events stop}
    (run : Exec backend id h plan calls world result events stop) :
    (V7PQ.drive backend id h plan calls).run world = result := by
  induction run with
  | mismatch neq =>
    rw [V7PQ.drive.eq_def]
    simp [neq]
    rfl
  | done eq =>
    rw [V7PQ.drive.eq_def]
    simp [eq]
    rfl
  | hashIO eq effect =>
    rw [hash_factor _ _ _ _ _ _ _ _ _ eq]
    change EST.bind (hashEffect _ _ _ _ _ _).run _ _ = _
    unfold EST.bind
    rw [effect]
  | hashError eq effect =>
    rw [hash_factor _ _ _ _ _ _ _ _ _ eq]
    change EST.bind (hashEffect _ _ _ _ _ _).run _ _ = _
    unfold EST.bind
    rw [effect]
    rfl
  | hashNext eq effect tail ih =>
    rw [hash_factor _ _ _ _ _ _ _ _ _ eq]
    change EST.bind (hashEffect _ _ _ _ _ _).run _ _ = _
    unfold EST.bind
    rw [effect]
    exact ih
  | verifyIO eq effect =>
    rw [verify_factor _ _ _ _ _ _ _ _ _ eq]
    change EST.bind (verifyEffect _ _ _ _ _ _).run _ _ = _
    unfold EST.bind
    rw [effect]
  | verifyError eq effect =>
    rw [verify_factor _ _ _ _ _ _ _ _ _ eq]
    change EST.bind (verifyEffect _ _ _ _ _ _).run _ _ = _
    unfold EST.bind
    rw [effect]
    rfl
  | verifyNext eq effect tail ih =>
    rw [verify_factor _ _ _ _ _ _ _ _ _ eq]
    change EST.bind (verifyEffect _ _ _ _ _ _).run _ _ = _
    unfold EST.bind
    rw [effect]
    exact ih

private theorem hash_width {backend id h site double input world output after}
    (effect : (hashEffect backend id h site double input).run world = .ok (.ok output) after) :
    output.size = 32 := by
  unfold hashEffect at effect
  cases hb : V7PQ.binding id h site with
  | error e => simp only [hb] at effect; cases effect
  | ok bound =>
    simp only [hb] at effect
    generalize hx : (V7PQ.exchange backend
      (Json.mkObj [("binding", bound), ("operation", .str (if double then "hash256" else "sha256")),
        ("input", V7PQ.hex input)]) "output").run world = result
    cases result with
    | error e w =>
      change EST.bind _ _ _ = _ at effect
      unfold EST.bind at effect
      unfold ExceptT.run at hx
      rw [hx] at effect
      cases effect
    | ok r w =>
      cases r with
      | error e =>
        change EST.bind _ _ _ = _ at effect
        unfold EST.bind at effect
        unfold ExceptT.run at hx
        rw [hx] at effect
        cases effect
      | ok reply =>
        change EST.bind _ _ _ = _ at effect
        unfold EST.bind at effect
        unfold ExceptT.run at hx
        rw [hx] at effect
        cases hd : decodeHex reply with
        | error e => simp only [ExceptT.bindCont, hd] at effect; cases effect
        | ok data =>
          simp only [ExceptT.bindCont, hd] at effect
          split at effect
          · cases effect; exact (beq_iff_eq).mp ‹(_ == _) = true›
          · cases effect

private theorem exec_consumed {backend id h plan calls world result events stop}
    (run : Exec backend id h plan calls world result events stop) :
    ∃ next, PQ.Consumed plan events next ∧ (stop = some next ∨ stop = none) := by
  induction run with
  | mismatch => exact ⟨_, .nil, Or.inr rfl⟩
  | done => exact ⟨_, .nil, Or.inr rfl⟩
  | hashIO => exact ⟨_, .nil, Or.inl rfl⟩
  | hashError => exact ⟨_, .nil, Or.inl rfl⟩
  | verifyIO => exact ⟨_, .nil, Or.inl rfl⟩
  | verifyError => exact ⟨_, .nil, Or.inl rfl⟩
  | hashNext eq effect tail ih =>
    obtain ⟨next, consumed, final⟩ := ih
    exact ⟨next, .hash (hash_width effect) consumed, final⟩
  | verifyNext eq effect tail ih =>
    obtain ⟨next, consumed, final⟩ := ih
    exact ⟨next, .verify consumed, final⟩

private theorem exec_stop_shape {backend id h plan calls world result events stop}
    (run : Exec backend id h plan calls world result events stop) :
    ∀ next, stop = some next → ∀ r, next ≠ .done r := by
  induction run with
  | mismatch => intro next impossible; cases impossible
  | done => intro next impossible; cases impossible
  | hashIO => intro next eq r; cases eq; intro impossible; cases impossible
  | hashError => intro next eq r; cases eq; intro impossible; cases impossible
  | verifyIO => intro next eq r; cases eq; intro impossible; cases impossible
  | verifyError => intro next eq r; cases eq; intro impossible; cases impossible
  | hashNext _ _ _ ih => exact ih
  | verifyNext _ _ _ ih => exact ih

private theorem exec_pending {backend id h plan calls world result events next}
    (run : Exec backend id h plan calls world result events (some next)) :
    PQ.Consumed plan events next ∧ (∀ r, next ≠ .done r) := by
  have ⟨p, path, eq⟩ := exec_consumed run
  have pEq : p = next := by
    rcases eq with eq | eq
    · exact Option.some.inj eq.symm
    · cases eq
  subst p
  exact ⟨path, exec_stop_shape run next rfl⟩

private theorem exec_success {backend id h plan calls world result events stop}
    (run : Exec backend id h plan calls world result events stop)
    {receipts value after} (success : result = .ok (.ok (receipts, value)) after) :
    PQ.VM.Runs plan events value ∧
      receipts = calls.toList ++ events.map (V7PQ.receipt h) ∧ stop = none := by
  induction run with
  | mismatch => cases success
  | done =>
    cases success
    simp
    exact .done
  | hashIO => cases success
  | hashError => cases success
  | verifyIO => cases success
  | verifyError => cases success
  | hashNext eq effect tail ih =>
    obtain ⟨path, receiptsEq, stopEq⟩ := ih success
    refine ⟨.hash (hash_width effect) path, ?_, stopEq⟩
    simpa [List.append_assoc] using receiptsEq
  | verifyNext eq effect tail ih =>
    obtain ⟨path, receiptsEq, stopEq⟩ := ih success
    refine ⟨.verify path, ?_, stopEq⟩
    simpa [List.append_assoc] using receiptsEq

private theorem exec_mismatch_empty {backend id h plan calls world result events stop}
    (run : Exec backend id h plan calls world result events stop)
    (neq : (h.session.build == backend.identity) = false) :
    events = [] ∧ stop = none := by
  cases run <;> simp_all

private theorem exec_no_stop_success {backend id h plan calls world result events stop}
    (run : Exec backend id h plan calls world result events stop)
    (eq : (h.session.build == backend.identity) = true) (finished : stop = none) :
    ∃ receipts value after, result = .ok (.ok (receipts, value)) after := by
  induction run with
  | mismatch neq => simp_all
  | done => exact ⟨_, _, _, rfl⟩
  | hashIO => cases finished
  | hashError => cases finished
  | verifyIO => cases finished
  | verifyError => cases finished
  | hashNext _ _ _ ih => exact ih finished
  | verifyNext _ _ _ ih => exact ih finished

private theorem exec_visit {backend id s job opened calls world result events stop}
    (parsed : PQ.VM.parse job.script job.commitment = .ok opened)
    (run : Exec backend id (PQ.header s job opened.body.data) (PQ.program job opened)
      calls world result events stop) :
    ∃ waiting cost, Collector.PQVisit job events waiting cost := by
  cases eq : (s.build == backend.identity) with
  | false =>
    have ⟨empty, _⟩ := exec_mismatch_empty run eq
    subst events
    cases hp : PQWalk.program job opened with
    | done result n =>
      have path : PQWalk.Runs (PQWalk.program job opened) [] result n := by rw [hp]; exact .done
      exact ⟨false, _, .finished (.executed parsed path)⟩
    | hash n site double input resume =>
      have path : PQWalk.Stops (PQWalk.program job opened) [] n := by rw [hp]; exact .hashHere
      have cut : PQ.Consumed (PQ.program job opened) [] (PQ.program job opened) := .nil
      exact ⟨true, _, .suspended (.pending parsed path) cut⟩
    | verify n site key sig resume =>
      have path : PQWalk.Stops (PQWalk.program job opened) [] n := by rw [hp]; exact .verifyHere
      have cut : PQ.Consumed (PQ.program job opened) [] (PQ.program job opened) := .nil
      exact ⟨true, _, .suspended (.pending parsed path) cut⟩
  | true =>
    cases hs : stop with
    | some next =>
      have ⟨cut, pending⟩ := exec_pending (hs ▸ run)
      obtain ⟨n, path, _⟩ := PQWalk.job_stopped parsed cut pending
      exact ⟨true, _, .suspended path cut⟩
    | none =>
      obtain ⟨receipts, value, after, done⟩ := exec_no_stop_success run eq hs
      have ⟨execution, _, _⟩ := exec_success run done
      obtain ⟨n, path, _⟩ := PQWalk.job_run parsed execution
      exact ⟨false, _, .finished path⟩

private theorem exec_exists (backend : V7PQ.Backend) (id : String) (h : PQ.Header)
    (plan : PQ.VM.Plan) (calls : Array PQ.Receipt) (world : ST.Internal.Void IO.RealWorld) :
    ∃ events stop, Exec backend id h plan calls world
      ((V7PQ.drive backend id h plan calls).run world) events stop := by
  induction plan generalizing calls world with
  | done result =>
    cases eq : (h.session.build == backend.identity) with
    | false =>
      have path := Exec.mismatch (id := id) (plan := PQ.VM.Plan.done result) (calls := calls) (world := world) eq
      exact ⟨[], none, by rw [exec_erases path]; exact path⟩
    | true =>
      have path := Exec.done (backend := backend) (id := id) (h := h)
        (result := result) (calls := calls) (world := world) eq
      exact ⟨[], none, by rw [exec_erases path]; exact path⟩
  | hash site double input resume ih =>
    cases eq : (h.session.build == backend.identity) with
    | false =>
      have path := Exec.mismatch (id := id) (plan := PQ.VM.Plan.hash site double input resume)
        (calls := calls) (world := world) eq
      exact ⟨[], none, by rw [exec_erases path]; exact path⟩
    | true =>
      cases effect : (hashEffect backend id h site double input).run world with
      | error error after =>
        have path := Exec.hashIO (resume := resume) (calls := calls) eq effect
        exact ⟨[], _, by rw [exec_erases path]; exact path⟩
      | ok answer after =>
        cases answer with
        | error error =>
          have path := Exec.hashError (resume := resume) (calls := calls) eq effect
          exact ⟨[], _, by rw [exec_erases path]; exact path⟩
        | ok output =>
          obtain ⟨events, stop, tail⟩ := ih output
            (calls.push (V7PQ.receipt h (.hash site double input output))) after
          have path := Exec.hashNext eq effect tail
          exact ⟨_, _, by rw [exec_erases path]; exact path⟩
  | verify site key sig resume ih =>
    cases eq : (h.session.build == backend.identity) with
    | false =>
      have path := Exec.mismatch (id := id) (plan := PQ.VM.Plan.verify site key sig resume)
        (calls := calls) (world := world) eq
      exact ⟨[], none, by rw [exec_erases path]; exact path⟩
    | true =>
      cases effect : (verifyEffect backend id h site key sig).run world with
      | error error after =>
        have path := Exec.verifyIO (resume := resume) (calls := calls) eq effect
        exact ⟨[], _, by rw [exec_erases path]; exact path⟩
      | ok answer after =>
        cases answer with
        | error error =>
          have path := Exec.verifyError (resume := resume) (calls := calls) eq effect
          exact ⟨[], _, by rw [exec_erases path]; exact path⟩
        | ok accepted =>
          obtain ⟨events, stop, tail⟩ := ih accepted
            (calls.push (V7PQ.receipt h (.verify site key sig accepted))) after
          have path := Exec.verifyNext eq effect tail
          exact ⟨_, _, by rw [exec_erases path]; exact path⟩

@[no_expose] def DriveRun (backend : V7PQ.Backend) (id : String) (h : PQ.Header)
    (plan : PQ.VM.Plan) (calls : Array PQ.Receipt) (world : ST.Internal.Void IO.RealWorld)
    (result : EST.Out IO.Error IO.RealWorld (Except String (List PQ.Receipt × Except PQ.VM.Failure Nat)))
    (events : List PQ.VM.Event) (stop : Option PQ.VM.Plan) : Prop :=
  Exec backend id h plan calls world result events stop

theorem driveRun_result {backend id h plan calls world result events stop}
    (run : DriveRun backend id h plan calls world result events stop) :
    (V7PQ.drive backend id h plan calls).run world = result :=
  exec_erases run

theorem driveRun_exists (backend : V7PQ.Backend) (id : String) (h : PQ.Header)
    (plan : PQ.VM.Plan) (calls : Array PQ.Receipt) (world : ST.Internal.Void IO.RealWorld) :
    ∃ events stop, DriveRun backend id h plan calls world
      ((V7PQ.drive backend id h plan calls).run world) events stop :=
  exec_exists backend id h plan calls world

theorem driveRun_success {backend id h plan calls world result events stop}
    (run : DriveRun backend id h plan calls world result events stop)
    {receipts value after} (success : result = .ok (.ok (receipts, value)) after) :
    PQ.VM.Runs plan events value ∧
      receipts = calls.toList ++ events.map (V7PQ.receipt h) ∧ stop = none :=
  exec_success run success

theorem driveRun_pending {backend id h plan calls world result events next}
    (run : DriveRun backend id h plan calls world result events (some next)) :
    PQ.Consumed plan events next ∧ (∀ r, next ≠ .done r) :=
  exec_pending run

theorem driveRun_visit {backend id s job opened calls world result events stop}
    (parsed : PQ.VM.parse job.script job.commitment = .ok opened)
    (run : DriveRun backend id (PQ.header s job opened.body.data) (PQ.program job opened)
      calls world result events stop) :
    ∃ waiting cost, Collector.PQVisit job events waiting cost :=
  exec_visit parsed run

theorem drive_identity_mismatch (backend : V7PQ.Backend) (id : String)
    (h : PQ.Header) (plan : PQ.VM.Plan) (calls : Array PQ.Receipt)
    (world : ST.Internal.Void IO.RealWorld)
    (mismatch : (h.session.build == backend.identity) = false) :
    (V7PQ.drive backend id h plan calls).run world = .ok (.error "identity") world := by
  rw [V7PQ.drive.eq_def]
  simp [mismatch]
  rfl

/-- Count diagnostic-loop reply visits, including the reply at a failing
instruction. A framing or finalization failure visits no additional reply. -/
private def diagnosticEventsLoop (ctx : PQ.VM.Context) (limit : Nat) (body : ByteArray) :
    Nat → Nat → PQ.VM.State → List PQ.VM.Event → Nat
  | fuel, count, state, events =>
    if state.pc == body.size then 0
    else match fuel with
    | 0 => 0
    | fuel + 1 =>
      match Zcash.Pools.Transparent.Script.step body state.pc with
      | none => 0
      | some ins =>
        let step := PQ.VM.advance ctx body state ins
        let dispatched := PQ.VM.dispatch (fun _ _ => .done (.ok 0)) limit count ins.start ins.opcode step
        let next (n : Nat) (s : PQ.VM.State) (tail : List PQ.VM.Event) :=
          diagnosticEventsLoop ctx limit body fuel n s tail
        match dispatched with
        | .done (.error _) => 0
        | .done (.ok _) =>
          match step with
          | .done (.ok s) => next count s events
          | .check _ sig resume =>
            if !sig.isEmpty then 0 else
            match resume false with
            | .ok s => next count s events
            | .error _ => 0
          | _ => 0
        | .hash _ _ _ _ =>
          match step, events with
          | .hash _ _ resume, .hash _ _ _ output :: tail =>
            let s := resume output
            match PQ.VM.stackFailure s with
            | some _ => 1
            | none => 1 + next count s tail
          | _, _ => 0
        | .verify _ _ _ _ =>
          match step, events with
          | .check _ _ resume, .verify _ _ _ accepted :: tail =>
            if !accepted then 1
            else match resume true with
              | .error _ => 1
              | .ok s =>
                match PQ.VM.stackFailure s with
                | some _ => 1
                | none => 1 + next (count + 1) s tail
          | _, _ => 0

private abbrev DiagnosticOutput := Option (V7PQ.Diagnosis × List PQ.VM.Event)

private def eventMeter (ctx : PQ.VM.Context) (limit : Nat) (body : ByteArray) :
    Nat → Nat → PQ.VM.State → List PQ.VM.Event → Nat × DiagnosticOutput
  | fuel, count, state, events =>
    if state.pc == body.size then
      (0, match PQ.VM.finish count state with
        | .done (.error e) => some (⟨e, "final", none⟩, events)
        | _ => none)
    else match fuel with
    | 0 => (0, some (⟨.malformed, "framing", none⟩, events))
    | fuel + 1 =>
      match Zcash.Pools.Transparent.Script.step body state.pc with
      | none => (0, some (⟨.malformed, "framing", none⟩, events))
      | some ins =>
        let step := PQ.VM.advance ctx body state ins
        let dispatched := PQ.VM.dispatch (fun _ _ => .done (.ok 0)) limit count ins.start ins.opcode step
        let next (n : Nat) (s : PQ.VM.State) (tail : List PQ.VM.Event) :=
          eventMeter ctx limit body fuel n s tail
        let visited (r : Nat × DiagnosticOutput) := (r.1 + 1, r.2)
        match dispatched with
        | .done (.error e) => (0, some (⟨e, "instruction", some ins.start⟩, events))
        | .done (.ok _) =>
          match step with
          | .done (.ok s) => next count s events
          | .check _ sig resume =>
            if !sig.isEmpty then (0, none) else
            match resume false with
            | .ok s => next count s events
            | .error _ => (0, none)
          | _ => (0, none)
        | .hash _ _ _ _ =>
          match step, events with
          | .hash _ _ resume, .hash _ _ _ output :: tail =>
            let s := resume output
            match PQ.VM.stackFailure s with
            | some e => (1, some (⟨e, "instruction", some ins.start⟩, tail))
            | none => visited (next count s tail)
          | _, _ => (0, none)
        | .verify _ _ _ _ =>
          match step, events with
          | .check _ _ resume, .verify _ _ _ accepted :: tail =>
            if !accepted then (1, some (⟨.verify, "instruction", some ins.start⟩, tail))
            else match resume true with
              | .error e => (1, some (⟨e, "instruction", some ins.start⟩, tail))
              | .ok s =>
                match PQ.VM.stackFailure s with
                | some e => (1, some (⟨e, "instruction", some ins.start⟩, tail))
                | none => visited (next (count + 1) s tail)
          | _, _ => (0, none)

private theorem eventMeter_refines (ctx limit body fuel count state events) :
    (eventMeter ctx limit body fuel count state events).1 =
      diagnosticEventsLoop ctx limit body fuel count state events ∧
    (eventMeter ctx limit body fuel count state events).2 =
      V7PQ.diagnoseLoop ctx limit body fuel count state events := by
  induction fuel generalizing count state events with
  | zero =>
    simp only [eventMeter, diagnosticEventsLoop, V7PQ.diagnoseLoop]
    split <;> constructor <;> rfl
  | succ fuel ih =>
    have visit n s tail :
        (eventMeter ctx limit body fuel n s tail).1 + 1 =
          1 + diagnosticEventsLoop ctx limit body fuel n s tail ∧
        (eventMeter ctx limit body fuel n s tail).2 = V7PQ.diagnoseLoop ctx limit body fuel n s tail :=
      ⟨(congrArg (· + 1) (ih n s tail).1).trans (Nat.add_comm _ _), (ih n s tail).2⟩
    simp only [eventMeter, diagnosticEventsLoop, V7PQ.diagnoseLoop]
    split
    · exact ⟨rfl, rfl⟩
    · cases Zcash.Pools.Transparent.Script.step body state.pc with
      | none => exact ⟨rfl, rfl⟩
      | some ins =>
        dsimp only
        generalize PQ.VM.advance ctx body state ins = step
        generalize
          PQ.VM.dispatch (fun _ _ => .done (.ok 0)) limit count ins.start ins.opcode step = plan
        cases plan with
        | done result =>
          cases result with
          | error => exact ⟨rfl, rfl⟩
          | ok =>
            cases step with
            | hash => exact ⟨rfl, rfl⟩
            | done result =>
              cases result with
              | error => exact ⟨rfl, rfl⟩
              | ok next => exact ih count next events
            | check _ sig resume =>
              dsimp only
              cases sig.isEmpty
              · exact ⟨rfl, rfl⟩
              · cases resume false with
                | error => exact ⟨rfl, rfl⟩
                | ok next => exact ih count next events
        | hash =>
          cases step <;> cases events <;> try exact ⟨rfl, rfl⟩
          case hash.cons _ _ resume event tail =>
            cases event with
            | verify => exact ⟨rfl, rfl⟩
            | hash _ _ _ output =>
              dsimp only
              cases PQ.VM.stackFailure (resume output) with
              | some => exact ⟨rfl, rfl⟩
              | none => exact visit count (resume output) tail
        | verify =>
          cases step <;> cases events <;> try exact ⟨rfl, rfl⟩
          case check.cons _ _ resume event tail =>
            cases event with
            | hash => exact ⟨rfl, rfl⟩
            | verify _ _ _ accepted =>
              dsimp only
              cases accepted
              · exact ⟨rfl, rfl⟩
              · cases resume true with
                | error => exact ⟨rfl, rfl⟩
                | ok next =>
                  dsimp only
                  cases PQ.VM.stackFailure next with
                  | some => exact ⟨rfl, rfl⟩
                  | none => exact visit (count + 1) next tail

private theorem diagnosticEventsLoop_bound (ctx limit body fuel count state events) :
    diagnosticEventsLoop ctx limit body fuel count state events ≤ fuel := by
  induction fuel generalizing count state events with
  | zero => simp [diagnosticEventsLoop]
  | succ fuel ih =>
    simp only [diagnosticEventsLoop]
    repeat' first | (solve | simp_all | omega) | split
    all_goals first
      | exact Nat.le_trans (ih _ _ _) (Nat.le_succ _)
      | rw [Nat.add_comm fuel 1]; exact Nat.add_le_add_left (ih _ _ _) 1

/-- Reply visits made after the diagnosis replay and entry checks. -/
@[no_expose] def diagnosisEvents (job : PQ.Job) (opened : PQ.VM.Input)
    (events : List PQ.VM.Event) (reason : PQ.VM.Failure) : Nat :=
  match PQ.VM.replay (PQ.program job opened) events with
  | some (.error actual) =>
    if actual == reason then
      let body := opened.body.data
      let initial : PQ.VM.State := { stack := (opened.arguments.map PQ.VM.Push.data).reverse }
      if body.size > 10000 then 0
      else match PQ.VM.stackFailure initial with
        | some _ => 0
        | none => (eventMeter ⟨job.lockTime, job.sequence⟩ (PQ.VM.budget job.span.length)
            body body.size 0 initial events).1
    else 0
  | _ => 0

theorem diagnosisEvents_bound (job opened events reason) :
    diagnosisEvents job opened events reason ≤ 10000 := by
  unfold diagnosisEvents
  split
  next actual replay =>
    split
    · dsimp only
      split
      · simp
      next size =>
        split
        · simp
        · have h := diagnosticEventsLoop_bound ⟨job.lockTime, job.sequence⟩
            (PQ.VM.budget job.span.length) opened.body.data opened.body.data.size 0
            { stack := (opened.arguments.map PQ.VM.Push.data).reverse } events
          have same := (eventMeter_refines ⟨job.lockTime, job.sequence⟩
            (PQ.VM.budget job.span.length) opened.body.data opened.body.data.size 0
            { stack := (opened.arguments.map PQ.VM.Push.data).reverse } events).1
          omega
    · simp
  simp

def diagnosisCost (job : PQ.Job) (opened : PQ.VM.Input)
    (events : List PQ.VM.Event) (reason : PQ.VM.Failure) : Collector.Cost :=
  Collector.charge (NU8PQDiagnosis.diagnosisAdvances job opened events reason) 0
    (diagnosisEvents job opened events reason)

theorem diagnosisCost_bound (job : PQ.Job) (opened : PQ.VM.Input)
    (events : List PQ.VM.Event) (reason : PQ.VM.Failure) :
    Collector.Below (diagnosisCost job opened events reason) (Collector.pqLimit job) := by
  apply Collector.charge_le
  · exact (NU8PQDiagnosis.diagnosisAdvances_bound job opened events reason).2
  · omega
  · exact diagnosisEvents_bound job opened events reason
  · intro m; exact Nat.le_refl _

theorem diagnosis_replay_cost {job opened events reason}
    (completed : NU8PQDiagnosis.diagnosed job opened events reason = true) :
    ∃ actual n, PQWalk.Runs (PQWalk.program job opened) events (.error actual) n ∧
      Collector.Below (Collector.charge n events.length events.length) (Collector.pqLimit job) := by
  obtain ⟨actual, n, run, _, cap⟩ := NU8PQDiagnosis.diagnosis_replay completed
  have original := PQWalk.runs_erases run
  rw [PQWalk.program, PQWalk.erase_execute] at original
  have eventCap := PQ.execute_event_cap original
  exact ⟨actual, n, run,
    Collector.charge_le cap (Nat.le_succ_of_le eventCap) eventCap (fun _ => Nat.le_refl _)⟩

end Zcash.Runtime.NU8PQDrive
