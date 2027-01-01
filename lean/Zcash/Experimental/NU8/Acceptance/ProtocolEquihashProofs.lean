module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Experimental.NU8.Acceptance.ProtocolEquihash
public import Zcash.Experimental.NU8.Acceptance.Progress
public import Zcash.Experimental.NU8.Acceptance.ReadyIO
public import Zcash.Experimental.NU8.Acceptance.ProtocolPedersenProofs
public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla
public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Meaning
public import Zcash.Experimental.NU8.Acceptance.RedPallas.Meaning
public import Zcash.Header.Wire.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.ProtocolEquihash

open Zcash.Encoding.Fields Zcash.Validation.Historical
open BlockProjection (originalHeaderBytes)
open Zcash.Header
open Zcash.Primitives.Equihash (Profile verifyProfile)
open Zcash.Primitives.Equihash.Counted (Within profile_eq zero)

/-- The selected local computation changes no other primitive interpretation. -/
def meaning (m : Meaning) : Meaning := {m with equihash := Valid}

private theorem exact_cursor {r : Header.Request} {v next}
    (wire : Wire.RawHeaderWireSpec (cursor r) v next) (endAt : next.position = r.raw.size) :
    next = {cursor r with position := (cursor r).limit} := by
  have atLimit : next.position = (cursor r).limit := endAt
  rw [← atLimit]
  exact wire.next_eq

private theorem counted_view {p : Profile} {fuel : Nat} {c v next}
    (adequate : p.count ≤ fuel) (wire : Wire.RawHeaderWireSpec c v next) :
    ((Zcash.Primitives.Equihash.Counted.profile p fuel (Equihash.fixedBytes v)
      (Equihash.solutionBytes v)).1.mapError Equihash.Refusal.verifier) = Equihash.verifyView p fuel v := by
  rw [(profile_eq p fuel (Equihash.fixedBytes v) (Equihash.solutionBytes v)).1]
  obtain ⟨fixed,solution⟩ := Equihash.original_sizes wire
  by_cases width : v.solution.length = p.solutionBytes
  · simp [Equihash.verifyView, Nat.not_lt_of_ge adequate, width]
  · simp [Equihash.verifyView, verifyProfile, Nat.not_lt_of_ge adequate, fixed, solution, width, Except.mapError]

theorem evaluate_iff (r : Header.Request) (budget : Option Nat) :
    (evaluate r budget).result = .ok true ↔ Valid r ∧
      ∃ p, Profile.select r.n r.k = some p ∧ p.count ≤ budget.getD p.count := by
  constructor
  · intro accepted
    cases selected : Profile.select r.n r.k with
    | none => simp [evaluate, selected] at accepted
    | some p =>
      by_cases adequate : p.count ≤ budget.getD p.count
      · cases parsed : Wire.decodeExact (cursor r) with
        | error e => simp [evaluate, selected, Nat.not_lt_of_ge adequate, parsed] at accepted
        | ok v =>
          have wire := (Wire.decodeExact_view_iff _ _).mp parsed
          simp only [evaluate, selected, Nat.not_lt_of_ge adequate, ↓reduceIte, parsed] at accepted
          rw [counted_view adequate wire] at accepted
          exact ⟨⟨p,v,_,selected,rfl,(Equihash.verifyView_iff adequate wire).mp accepted⟩,
            ⟨p,rfl,adequate⟩⟩
      · simp [evaluate, selected, Nat.lt_of_not_ge adequate] at accepted
  · rintro ⟨⟨p,v,next,selected,stop,wire,valid⟩,q,selectQ,adequate⟩
    have hp := Option.some.inj (selected.symm.trans selectQ)
    subst q
    have bound := exact_cursor wire stop
    have parsed := (Wire.decodeExact_view_iff _ _).mpr (bound ▸ wire)
    simp only [evaluate, selected, Nat.not_lt_of_ge adequate, ↓reduceIte, parsed]
    rw [counted_view adequate wire]
    exact (Equihash.verifyView_iff adequate wire).mpr ⟨wire,valid⟩

/-- Exact framing and a sufficient budget for the selected profile guarantee
a Boolean answer, including for a wrong solution length or invalid solution. -/
theorem evaluate_realization {r : Header.Request} {budget : Option Nat} {p : Profile} {v : Wire.View}
    (selected : Profile.select r.n r.k = some p) (adequate : p.count ≤ budget.getD p.count)
    (framed : Wire.decodeExact (cursor r) = .ok v) :
    ∃ value : Bool, (evaluate r budget).result = .ok value ∧ (value = true ↔ Valid r) := by
  have wire := (Wire.decodeExact_view_iff _ _).mp framed
  have total : ∃ value : Bool, (evaluate r budget).result = .ok value := by
    simp only [evaluate, selected, Nat.not_lt_of_ge adequate, ↓reduceIte, framed]
    rw [counted_view adequate wire]
    obtain ⟨fixed,solution⟩ := Equihash.original_sizes wire
    by_cases width : v.solution.length = p.solutionBytes
    · simp [Equihash.verifyView, verifyProfile, Nat.not_lt_of_ge adequate, fixed, solution, width,
        Except.mapError]
    · simp [Equihash.verifyView, Nat.not_lt_of_ge adequate, width]
  obtain ⟨value,result⟩ := total
  refine ⟨value,result,?_⟩
  have positive := evaluate_iff r budget
  rw [result, Except.ok.injEq] at positive
  exact positive.trans ⟨And.left,fun valid => ⟨valid,p,selected,adequate⟩⟩

theorem evaluate_false_iff {r : Header.Request} {budget : Option Nat} {p : Profile} {v : Wire.View}
    (selected : Profile.select r.n r.k = some p) (adequate : p.count ≤ budget.getD p.count)
    (framed : Wire.decodeExact (cursor r) = .ok v) :
    (evaluate r budget).result = .ok false ↔ ¬ Valid r := by
  obtain ⟨value,result,meaning⟩ := evaluate_realization selected adequate framed
  rw [result, Except.ok.injEq, ← meaning]
  cases value <;> simp

theorem unsupported {r : Header.Request} (h : Profile.select r.n r.k = none) (budget : Option Nat) :
    (evaluate r budget).result = .error (.verifier .unsupportedProfile) := by
  simp [evaluate,h]

theorem budget_refusal {r : Header.Request} {p : Profile} {budget : Nat}
    (h : Profile.select r.n r.k = some p) (short : budget < p.count) :
    (evaluate r (some budget)).result = .error (.verifier .budget) := by
  simp [evaluate,h,short]

/-- The modeled charges cover the executed early exits and measured reduction,
not an elapsed-time or memory budget. -/
theorem evaluate_work (r : Header.Request) (budget : Option Nat) :
    Within (evaluate r budget).work ((Profile.select r.n r.k).elim zero Profile.bounds) := by
  unfold evaluate
  cases s : Profile.select r.n r.k with
  | none => simp [Within, Option.elim]
  | some p =>
    simp only [Option.elim]
    split
    · simp [Within, zero]
    · split
      · simp [Within, zero]
      · exact (profile_eq ..).2

private theorem fixed_in_slice {c v next} (h : Wire.RawHeaderWireSpec c v next) :
    (originalHeaderBytes v).extract 0 140 = Equihash.fixedBytes v := by
  obtain ⟨_,solution,_,_,_,_,start,stop⟩ := Equihash.original_extents h
  have room : v.span.start + 140 ≤ v.span.stop := by
    have le := solution.1
    rw [start,stop] at le
    rw [h.start_eq,h.stop_eq]
    omega
  simp only [originalHeaderBytes, Equihash.fixedBytes, Equihash.fixedSpan, Span.extract,
    Wire.View.bytes, Wire.fixedPrefixLength, ByteArray.extract_extract, Nat.add_zero, Nat.min_eq_left room]

/-- Recover the exact header-only frame from the bounded block proof. Both
verifier inputs are transported from the original spans; the surrounding
transaction data and canonical length bytes are not part of the fixed input. -/
theorem original_view {sha blake c b} (block : Block.Commitments sha blake c b) (q : Scope) :
    ∃ (v : Wire.View), Wire.decodeExact (cursor (Header.request q b)) = .ok v ∧
      Equihash.fixedBytes v = Equihash.fixedBytes b.view.header ∧
      Equihash.solutionBytes v = Equihash.solutionBytes b.view.header := by
  obtain ⟨_,_,_,next,wire,_,_⟩ := block.wire
  obtain ⟨v,decoded,fields⟩ := Wire.decodeExact_of_encode _ _ wire.encode_original
  have parsed : Wire.decodeExact (cursor (Header.request q b)) = .ok v := decoded
  have framing := (Wire.decodeExact_view_iff _ _).mp parsed
  have whole : originalHeaderBytes v = originalHeaderBytes b.view.header := by
    simp only [originalHeaderBytes, Span.extract, framing.start_eq, framing.stop_eq,
      framing.cursor_eq, cursor, Header.request, ByteArray.extract_zero_size]
  refine ⟨v,parsed,?_,congrArg Wire.Value.solution fields⟩
  rw [← fixed_in_slice framing, whole, fixed_in_slice wire]

/-- Acceptance's request is fixed by the validated parent deployment and the
original header. SHA identity still covers the full original header, including
the CompactSize framing and solution. -/
theorem original_iff {sha blake c b} (block : Block.Commitments sha blake c b) (q : Scope) :
    Valid (Header.request q b) ↔
      ∃ (p : Profile) (next : Cursor),
        Profile.select q.before.profile.consensus.pow.equihashN
          q.before.profile.consensus.pow.equihashK = some p ∧ Equihash.Source p c b.view.header next := by
  obtain ⟨v,decoded,fixed,solution⟩ := original_view block q
  have parsed := (Wire.decodeExact_view_iff _ _).mp decoded
  obtain ⟨_,_,_,next,wire,_,_⟩ := block.wire
  constructor
  · rintro ⟨p,v',n,hp,stop,framing,valid⟩
    have same := (framing.unique parsed).1
    subst v'
    rw [fixed,solution] at valid
    exact ⟨p,next,hp,wire,valid⟩
  · rintro ⟨p,n,hp,_,valid⟩
    rw [← fixed,← solution] at valid
    exact ⟨p,v,_,hp,rfl,parsed,valid⟩

theorem Transition.original_equihash {m q s build c w r a trees mmr}
    (step : Acceptance.Transition (meaning m) q s build c w r a trees mmr) :
    ∃ (p : Profile) (next : Cursor),
      Profile.select q.before.profile.consensus.pow.equihashN
        q.before.profile.consensus.pow.equihashK = some p ∧
      Equihash.Source p q.input.cursor c.prepared.block.view.header next ∧
      Zcash.Transaction.Identity.PreV5.Identity m.sha
        (originalHeaderBytes c.prepared.block.view.header) c.prepared.block.headerId := by
  have bytes := step.original.bytes.toCommitments
  obtain ⟨p,next,selected,verified⟩ := (original_iff bytes q).mp step.header.2.2.2.1
  exact ⟨p,next,selected,verified,bytes.header⟩

private theorem reply_positive {r owner : Header.Request} {e : Evaluation}
    (positive : e.reply r = .result owner true) : owner = r ∧ e.result = .ok true := by
  cases h : e.result with
  | error why =>
    cases why with
    | verifier why => cases why <;> simp [Evaluation.reply,h] at positive
    | framing _ => simp [Evaluation.reply,h] at positive
  | ok valid =>
    obtain ⟨same,yes⟩ := Header.Reply.result.inj (show Header.Reply.result r valid = _ by
      simpa only [Evaluation.reply,h] using positive)
    exact ⟨same.symm,congrArg Except.ok yes⟩

theorem exchange_id_iff (observe : Observer Id) (r owner : Header.Request) :
    exchange observe r = .result owner true ↔ owner = r ∧ Valid r := by
  constructor
  · intro h
    have ⟨same,ok⟩ := reply_positive (e := evaluate r) h
    exact ⟨same,((evaluate_iff r none).mp ok).1⟩
  · rintro ⟨same,v⟩
    rw [same]
    have sufficient : ∃ p, Profile.select r.n r.k = some p ∧ p.count ≤ (none : Option Nat).getD p.count := by
      obtain ⟨p,_,_,selection,_,_⟩ := v
      exact ⟨p,selection,Nat.le_refl _⟩
    have ok := (evaluate_iff r none).mpr ⟨v,sufficient⟩
    change (evaluate r).reply r = _
    simp [Evaluation.reply,ok]

/-- Actual Lean IO observation and reply on normal return. No liveness or
compiled-runtime equivalence is inferred from this world-token theorem. -/
theorem exchange_returned {observe : Observer IO} {r : Header.Request} {budget reply}
    (ran : Returned (exchange observe r budget) reply) :
    Returned (observe r (evaluate r budget)) () ∧ reply = (evaluate r budget).reply r := by
  obtain ⟨s,t,ran⟩ := ran
  unfold exchange at ran
  obtain ⟨⟨⟩,u,seen,returned⟩ := returned_bind ran
  exact ⟨⟨s,u,seen⟩,(EST.Out.ok.inj returned).1.symm⟩

theorem exchange_io_sound {observe : Observer IO} {r owner : Header.Request} {budget}
    (ran : Returned (exchange observe r budget) (.result owner true)) : owner = r ∧ Valid r := by
  have ⟨same,ok⟩ := reply_positive (exchange_returned ran).2.symm
  exact ⟨same,((evaluate_iff r budget).mp ok).1⟩

private theorem exchange_of_observed {observe : Observer IO} {r : Header.Request} {budget : Option Nat}
    (observed : Returned (observe r (evaluate r budget)) ()) :
    Returned (exchange observe r budget) ((evaluate r budget).reply r) := by
  obtain ⟨s,t,ran⟩ := observed
  refine ⟨s,t,?_⟩
  change EST.bind (observe r (evaluate r budget)) (fun _ => EST.pure ((evaluate r budget).reply r)) s = _
  simp [EST.bind, EST.pure, ran]

theorem exchange_io_progress {observe : Observer IO} {r : Header.Request} {budget : Option Nat}
    (valid : Valid r)
    (adequate : ∃ p, Profile.select r.n r.k = some p ∧ p.count ≤ budget.getD p.count)
    (observed : Returned (observe r (evaluate r budget)) ()) :
    Returned (exchange observe r budget) (.result r true) := by
  have yes := (evaluate_iff r budget).mpr ⟨valid,adequate⟩
  simpa [Evaluation.reply,yes] using exchange_of_observed observed

/-- On the supported exact domain the observer's normal return is both
necessary and sufficient for the associated Boolean reply. It cannot turn
a negative solution into an operational refusal or change the owner. -/
theorem exchange_io_result_iff {observe : Observer IO} {r owner : Header.Request}
    {budget : Option Nat} {p : Profile} {v : Wire.View} {value : Bool}
    (selected : Profile.select r.n r.k = some p) (adequate : p.count ≤ budget.getD p.count)
    (framed : Wire.decodeExact (cursor r) = .ok v) :
    Returned (exchange observe r budget) (.result owner value) ↔
      Returned (observe r (evaluate r budget)) () ∧ owner = r ∧ (value = true ↔ Valid r) := by
  obtain ⟨actual,result,meaning⟩ := evaluate_realization selected adequate framed
  have reply : (evaluate r budget).reply r = .result r actual := by simp [Evaluation.reply,result]
  constructor
  · intro ran
    obtain ⟨observed,same⟩ := exchange_returned ran
    rw [reply] at same
    obtain ⟨rfl,rfl⟩ := Header.Reply.result.inj same
    exact ⟨observed,rfl,meaning⟩
  · rintro ⟨observed,rfl,expected⟩
    have same : value = actual := by
      cases value <;> cases actual <;> simp_all
    simpa [reply,same] using exchange_of_observed observed

/-- Every normal return on this domain reaches `Header.complete` as a verdict:
an invalid solution is the candidate rejection, never a provider failure. -/
theorem header_complete_io {observe : Observer IO} {r : Header.Request} {budget : Option Nat}
    {p : Profile} {v : Wire.View} {reply : Header.Reply} (record : HeaderRecord)
    (selected : Profile.select r.n r.k = some p) (adequate : p.count ≤ budget.getD p.count)
    (framed : Wire.decodeExact (cursor r) = .ok v)
    (ran : Returned (exchange observe r budget) reply) :
    (Header.complete r record reply = .ok record ↔ Valid r) ∧
      (Header.complete r record reply = .error (.rejected (.header .equihash)) ↔ ¬ Valid r) := by
  obtain ⟨value,result,meaning⟩ := evaluate_realization selected adequate framed
  have same := (exchange_returned ran).2
  rw [same]
  cases value <;> simp_all [Evaluation.reply,Header.complete]

private theorem reconcile_positive {r owner : Header.Request} {localResult : Bool} {native}
    (positive : reconcile r localResult native = .result owner true) : owner = r ∧ localResult = true := by
  cases native with
  | unavailable e => simp [reconcile] at positive
  | operational e => simp [reconcile] at positive
  | result issued valid =>
    by_cases h : issued = r
    · by_cases v : valid = localResult
      · simpa [reconcile,h,v,eq_comm] using positive
      · simp [reconcile,h,v] at positive
    · simp [reconcile,h] at positive

/-- Native echo and Boolean agreement are mandatory for operational success;
the native actor is not a premise of the returned Boolean's meaning. -/
theorem compare_io_sound {observe : Observer IO} {native r owner}
    (ran : Returned (compare observe native r) (.result owner true)) : owner = r ∧ Valid r := by
  obtain ⟨s,t,ran⟩ := ran
  unfold compare at ran
  obtain ⟨⟨⟩,_,_,rest⟩ := returned_bind ran
  cases h : (evaluate r).result with
  | error why =>
    rw [h] at rest
    have positive := reply_positive (e := evaluate r) (EST.Out.ok.inj rest).1
    rw [h] at positive
    cases positive.2
  | ok value =>
    rw [h] at rest
    obtain ⟨result,_,_,finished⟩ := returned_bind rest
    have ⟨same,v⟩ := reconcile_positive (native := result) (EST.Out.ok.inj finished).1
    exact ⟨same,((evaluate_iff r none).mp (v ▸ h)).1⟩

/-- Environmental obligations omit exactly the locally realized header field. -/
structure Residual (m : Meaning) (q : Scope) (b : Backend Id) : Prop where
  hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job b.send)
  observations : ∀ c plan r, b.collect c plan = .ok r → Evidence m b.build plan r
  sapling : SaplingTreeStaged.Truthful m.pedersen b.sapling
  action : NoteTreeStaged.Truthful m.sinsemilla b.action

theorem Residual.realizes {m q b} (r : Residual m q b) (observe : Observer Id) :
    Faithful (meaning m) q (withLocalHeader b observe) :=
  ⟨r.hashes,fun r issued h => let result := (exchange_id_iff observe r issued).mp h
      result.1.symm ▸ result.2,
    fun c plan out ok => let e := r.observations c plan out ok
      ⟨e.transparent,e.shielded,e.binding,e.encoding,e.recovery⟩, r.sapling,r.action⟩

theorem installed {m q b out observe} (prior : Fidelity (meaning m) q.before)
    (providers : Residual m q b) (ran : validateM (withLocalHeader b observe) q = .ok out) :
    Source (meaning m) q out.after :=
  validateM_sound prior (providers.realizes observe) ran

structure Available (m : Meaning) (q : Scope) (x : Prescription) (plan : MixedShielded.Plan)
    (r : Answers) (b : Backend Id) : Prop where
  send : b.send = Digest.send m.sha
  collect : ∀ c, Demanded q x c → b.collect c plan = .ok r
  sapling : b.sapling = SaplingTreeStaged.idealExchange m.pedersen
  action : b.action = NoteTreeStaged.idealExchange m.sinsemilla
  job : b.treeJob < 2 ^ 64
  compare : b.compare x.mmr = .ok none

theorem complete {m q x plan r b} (source : Admitted (meaning m) q x plan b.build r)
    (prior : Fidelity (meaning m) q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (time : Header.Eligible q x.block) (available : Available m q x plan r b) (observe : Observer Id) :
    ScopedProgress (meaning m) q x (withLocalHeader b observe) r :=
  scoped_complete source prior initialS initialM time
    ⟨available.send,(exchange_id_iff observe _ _).mpr ⟨rfl,source.header.2.2.2.2.2.2.1⟩,
     available.collect,available.sapling,available.action,available.job,available.compare⟩

/-- Deferral happens before the header exchange, independent of observer,
budget or native availability. Later eligibility still demands a new check. -/
theorem deferred [Monad m] (q : Scope) (b : Block.Result) (record : HeaderRecord)
    (source : Header.Admissible Valid q b record) (early : ¬ Header.Eligible q b)
    (observe : Observer m) :
    Header.checkM (fun r => exchange observe r) q b = pure (.error .timeDeferred) :=
  Header.Admissible.checkM_deferred Valid q b record source early _

theorem with_pedersen [Monad m] (b : Backend m) (header : Observer m) (tree : ProtocolPedersen.Observer m) :
    withLocalHeader (ProtocolPedersen.withLocalTree b tree) header =
      ProtocolPedersen.withLocalTree (withLocalHeader b header) tree := by cases b; rfl

theorem with_sinsemilla [Monad m] (b : Backend m) (header : Observer m)
    (tree : ProtocolSinsemilla.ActionObserver m) :
    withLocalHeader (ProtocolSinsemilla.withLocalTree b tree) header =
      ProtocolSinsemilla.withLocalTree (withLocalHeader b header) tree := by cases b; rfl

theorem meaning_pedersen (m : Meaning) : meaning (ProtocolPedersen.meaning m) = ProtocolPedersen.meaning (meaning m) := rfl

theorem meaning_sinsemilla (m : Meaning) : meaning {m with sinsemilla := Zcash.Primitives.Sinsemilla.tree} =
    {meaning m with sinsemilla := Zcash.Primitives.Sinsemilla.tree} := rfl

theorem meaning_redjubjub (m : Meaning) : meaning (RedJubjub.meaning m) = RedJubjub.meaning (meaning m) := rfl

theorem meaning_redpallas (m : Meaning) : meaning (RedPallas.meaning m) = RedPallas.meaning (meaning m) := rfl

end Zcash.Experimental.NU8.Acceptance.ProtocolEquihash
