module

public import Zcash.Runtime.NU8CapacityIO
public import Zcash.Runtime.NU8Prefix
public import Zcash.Experimental.NU8.Acceptance.Source
public import Zcash.Chain.Historical.BranchProofs
import all Zcash.Runtime.NU8Prefix
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8Capacity

open Zcash.Chain.Historical Zcash.Experimental.NU8 Zcash.Primitives
open Zcash.Runtime.Historical Zcash.Validation.Historical
open NU8Prefix

abbrev HistoricalPrefixSupply := BranchProbe.Providers → HistoricalUse →
  Option BranchProbe.ActionPolicy → Branch.Controller → Branch.Candidate → World → Prop

abbrev HistoricalReceiptSchedule := BranchProbe.Providers → Option BranchProbe.ActionPolicy →
  MixedBlockValidation.ReceiptMode

abbrev HistoricalPrefixEdge (m : Acceptance.Meaning) (mode : MixedBlockValidation.ReceiptMode)
    (edge : Branch.Edge) : Prop :=
  MixedBlockValidation.SourceWith mode m.sha Blake2b256.Model.hash edge.before
    ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt edge.result

/-- The selected historical service is used on the exact decoded candidate and
retained parent, at the world after reading that occurrence's original line.
The line position stays fixed while that candidate is checked. -/
def HistoricalPrefixDelivery (m : Acceptance.Meaning) (mode : HistoricalReceiptSchedule)
    (live : Nat → World → Prop) (supply : HistoricalPrefixSupply) : Prop :=
  ∀ p limit use actions c x s, supply p use actions c x s → c.generation < limit → live (c.generation + 1) s →
    At (BranchProbe.attemptWith p limit use false actions c x) s (fun r t =>
      live (c.generation + 1) t ∧ ∃ ok, r = .ok ok ∧ HistoricalPrefixEdge m (mode p actions) (Branch.recorded ok))

/-- The historical startup spine is the chronological suffix from the checked
initial state. Every real installed record has its own source transition and
its original line, decoded at the generation actually used. This source
annotation also applies to the startup modes with local authorization. -/
structure HistoricalPrefix (m : Acceptance.Meaning) (mode : MixedBlockValidation.ReceiptMode)
    (setup : ReplaySetup) (lines : Nat → String) (c : Branch.Controller) : Prop where
  height : c.active.state.height = c.generation
  profile : c.active.state.profile = setup.deployment
  suffix : Branch.Suffix ⟨setup.initial, []⟩ c.active.records.reverse c.active
  source : ∀ edge ∈ c.active.records, HistoricalPrefixEdge m mode edge ∧
    ∃ x, decodeAdvance edge.issued (edge.issued - 1) (lines edge.issued) = .ok x ∧ edge.source = x.source

/-- File availability neither grants a candidate nor supplies a checker result.
In particular, EOF is an availability assumption on the same handle at the
world produced by the last edge (or at the initial world for an empty cut). -/
structure HistoricalPrefixFile (m : Acceptance.Meaning) (mode : HistoricalReceiptSchedule)
    (setup : ReplaySetup) (file : IO.FS.Handle) (use : HistoricalUse)
    (actions : Option BranchProbe.ActionPolicy) (lines : Nat → String)
    (live : Nat → World → Prop) (supply : HistoricalPrefixSupply) : Prop where
  read : ∀ c s, HistoricalPrefix m (mode setup.providers actions) setup lines c →
    c.generation < setup.last → live c.generation s →
    At file.getLine s (fun row t => row = lines (c.generation + 1) ∧ live (c.generation + 1) t)
  admit : ∀ c s t, HistoricalPrefix m (mode setup.providers actions) setup lines c →
    c.generation < setup.last → live c.generation s → live (c.generation + 1) t →
    file.getLine s = .ok (lines (c.generation + 1)) t →
    ∃ x, decodeAdvance (c.generation + 1) c.generation (lines (c.generation + 1)) = .ok x ∧
      supply setup.providers use actions c x t
  eof : ∀ c s, HistoricalPrefix m (mode setup.providers actions) setup lines c →
    c.generation = setup.last → live setup.last s →
    At file.getLine s (fun row t => row.isEmpty = true ∧ live setup.last t)

/-- The actual returned startup value and the cut opened by the original
startup code; no substitute image or provider is picked at EOF. -/
structure HistoricalReplay (m : Acceptance.Meaning) (mode : MixedBlockValidation.ReceiptMode)
    (setup : ReplaySetup) (lines : Nat → String) (r : Replay) : Prop where
  initial : r.initial = setup.initial
  consensus : r.consensus = setup.consensus
  cut : r.controller.generation = setup.last
  spine : HistoricalPrefix m mode setup lines r.controller

private theorem install_source {m mode setup lines c x} {ok : Branch.Checked c x}
    (prior : HistoricalPrefix m mode setup lines c)
    (decoded : decodeAdvance (c.generation + 1) c.generation (lines (c.generation + 1)) = .ok x)
    (source : HistoricalPrefixEdge m mode (Branch.recorded ok)) :
    HistoricalPrefix m mode setup lines (Branch.install ok) := by
  have parent := source.1.binding.1
  change ok.result.checked.scope.prepared.before = c.active.state at parent
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := source.2.2.2.2
  have profile := effects.1
  have height := effects.2.1
  change ok.result.after.profile = ok.result.checked.scope.prepared.before.profile at profile
  change ok.result.after.height = ok.result.checked.scope.prepared.before.height + 1 at height
  rw [parent] at profile height
  refine ⟨height.trans (congrArg (· + 1) prior.height), profile.trans prior.profile, ?_, ?_⟩
  · change Branch.Suffix _ ((Branch.recorded ok :: c.active.records).reverse) (Branch.install ok).active
    rw [List.reverse_cons]
    exact .next prior.suffix
  · intro edge mem
    change edge ∈ Branch.recorded ok :: c.active.records at mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact ⟨source, x, decoded, rfl⟩
    · exact prior.source edge earlier

/-- The actual singleton switch performs one check and publishes its exact
installation; neither the empty rewind nor the settlement re-runs a provider. -/
theorem historical_switch_one {check : Branch.Checker IO} {c x s}
    {post : Branch.Checked c x → World → Prop}
    (delivered : At (check c x) s (fun r t => ∃ ok, r = .ok ok ∧ post ok t)) :
    At (Branch.switchM check c [] [x]) s (fun result t =>
      ∃ ok, result = ⟨Branch.install ok, none, 1⟩ ∧ post ok t) := by
  cases c
  simp only [Branch.switchM, Zcash.Chain.Retained.switchM, Branch.rewind,
    Zcash.Chain.Retained.rewind, Branch.rebuildM]
  apply At.bind (p := fun r t => ∃ ok, r = .ok (Branch.install ok) ∧ post ok t)
  · apply delivered.bind
    intro r t h
    obtain ⟨ok, rfl, paid⟩ := h
    exact At.pure ⟨ok, rfl, paid⟩
  · intro r t h
    obtain ⟨ok, rfl, paid⟩ := h
    exact At.pure ⟨ok, rfl, paid⟩

private theorem replay_step_complete {m mode setup file use actions lines live supply c s}
    (files : HistoricalPrefixFile m mode setup file use actions lines live supply)
    (deliver : HistoricalPrefixDelivery m mode live supply)
    (prior : HistoricalPrefix m (mode setup.providers actions) setup lines c)
    (room : c.generation < setup.last) (hl : live c.generation s) :
    At (replayStep file setup.providers use actions (c.generation + 1) c) s (fun next t =>
      live next.generation t ∧ next.generation = c.generation + 1 ∧
        HistoricalPrefix m (mode setup.providers actions) setup lines next) := by
  obtain ⟨row, t, ran, rfl, ht⟩ := files.read c s prior room hl
  obtain ⟨x, decoded, service⟩ := files.admit c s t prior room hl ht ran
  unfold replayStep
  refine At.bind (p := fun row u => row = lines (c.generation + 1) ∧ u = t)
    ⟨_, t, ran, rfl, rfl⟩ ?_
  intro row u got
  rw [got.1, got.2, decoded]
  have checked := deliver setup.providers (c.generation + 1) use actions c x t service
    (Nat.lt_succ_self _) ht
  have switched := historical_switch_one (post := fun ok u =>
    live (c.generation + 1) u ∧ HistoricalPrefixEdge m (mode setup.providers actions) (Branch.recorded ok))
    (checked.weaken fun _ _ ⟨l,ok,eq,src⟩ => ⟨ok,eq,l,src⟩)
  change At (Branch.switchM (BranchProbe.attemptWith setup.providers (c.generation + 1) use false actions) c [] [x] >>= _) t _
  apply switched.bind
  intro result u h
  obtain ⟨ok, rfl, liveOut, source⟩ := h
  have next := install_source prior decoded source
  have height : (Branch.install ok).active.state.height = c.generation + 1 := next.height
  simpa only [height, beq_self_eq_true, Bool.not_true, ↓reduceIte] using
    (At.pure (s := u) (a := Branch.install ok) ⟨liveOut, rfl, next⟩)

private theorem replay_range_complete {m mode setup file use actions lines live supply}
    (files : HistoricalPrefixFile m mode setup file use actions lines live supply)
    (deliver : HistoricalPrefixDelivery m mode live supply) (n : Nat) {h c s}
    (start : h = c.generation + 1) (prior : HistoricalPrefix m (mode setup.providers actions) setup lines c)
    (room : c.generation + n ≤ setup.last) (hl : live c.generation s) :
    At (forIn (List.range' h n) c (fun h c => do
      let next ← replayStep file setup.providers use actions h c
      pure (.yield next))) s (fun next t => live next.generation t ∧ next.generation = c.generation + n ∧
        HistoricalPrefix m (mode setup.providers actions) setup lines next) := by
  induction n generalizing h c s with
  | zero => exact At.pure ⟨hl, by simp, prior⟩
  | succ n ih =>
    subst h
    rw [List.range'_succ, List.forIn_cons]
    have step := replay_step_complete files deliver prior (by omega) hl
    apply ((step.bind (fun next t done => At.pure (a := ForInStep.yield next) done) :
      At _ s (fun r t => match r with
        | .yield next => live next.generation t ∧ next.generation = c.generation + 1 ∧
            HistoricalPrefix m (mode setup.providers actions) setup lines next
        | .done _ => False))).bind
    intro result t hr
    cases result with
    | done => exact False.elim hr
    | yield next =>
      obtain ⟨ht, gen, nextHistory⟩ := hr
      have tail := ih (h := c.generation + 1 + 1) (c := next) (s := t)
        (by rw [gen]) nextHistory (by omega) ht
      exact tail.weaken (fun _ _ ⟨l, g, p⟩ => ⟨l, by omega, p⟩)

/-- Complete the same range loop, using the exact post-world of each file
read and singleton install. The real EOF, final height and deployment
checks are still executed. -/
theorem replayFile_complete {m mode setup file use actions lines live supply s}
    (height : setup.initial.height = 0) (profile : setup.initial.profile = setup.deployment)
    (files : HistoricalPrefixFile m mode setup file use actions lines live supply)
    (deliver : HistoricalPrefixDelivery m mode live supply) (hs : live 0 s) :
    At (replayFile setup file use actions) s (fun r t => live setup.last t ∧
      HistoricalReplay m (mode setup.providers actions) setup lines r) := by
  let init : Branch.Controller := ⟨⟨setup.initial, []⟩, 0⟩
  have start : HistoricalPrefix m (mode setup.providers actions) setup lines init :=
    ⟨height, profile, .here, by simp [init]⟩
  unfold replayFile
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one]
  apply (replay_range_complete files deliver setup.last (c := init) (h := 1) rfl start (by simp [init]) hs).bind
  intro c t ⟨ht, cut, prior⟩
  have atCut : c.generation = setup.last := by simpa [init] using cut
  apply (files.eof c t prior atCut (atCut ▸ ht)).bind
  intro row u ⟨empty, hu⟩
  have right : c.active.state.height = setup.last := prior.height.trans atCut
  simp only [empty, ↓reduceIte, right, prior.profile, beq_self_eq_true,
    decide_true, Bool.and_self]
  exact At.pure ⟨hu, rfl, rfl, atCut, prior⟩

private theorem at_finally {α β : Type} {act : IO α} {clean : IO β} {s : World}
    {p q : α → World → Prop} (run : At act s p)
    (cleanup : ∀ a t, p a t → At clean t (fun _ u => q a u)) :
    At (tryFinally act clean) s q := by
  obtain ⟨a,t,ran,ha⟩ := run
  obtain ⟨b,u,done,hb⟩ := cleanup a t ha
  refine ⟨a,u,?_,hb⟩
  change EST.bind (instMonadFinallyEIO._aux_1 act (fun _ => clean)) (fun pair => EST.pure pair.1) s = _
  simp only [EST.bind,instMonadFinallyEIO._aux_1,ran,done,EST.pure]

/-- Startup initialization, file availability, selected mode setup and normal
cleanup are separate operational obligations. The only per-edge check premise
is a source delivery law, not that any prefix or validation already succeeded. -/
theorem replayTo_complete {m mode input legacyH600 cut supervision localSinsemilla localPedersen
    script localSapling actions sprout lines s} {live : World → Prop}
    {positioned : IO.FS.Handle → Nat → World → Prop} {supply : IO.FS.Handle → HistoricalPrefixSupply}
    {finished : World → Prop} {initialized : ReplaySetup → Prop}
    (start : At (prepareReplay input legacyH600 cut supervision localPedersen script localSapling sprout) s
      (fun setup t => live t ∧ setup.initial.height = 0 ∧ setup.initial.profile = setup.deployment ∧
        initialized setup))
    (openFile : ∀ setup t, initialized setup → live t →
      At (IO.FS.Handle.mk input.advance .read) t (fun file u => live u ∧ positioned file 0 u))
    (setupMode : ∀ file t, live t → positioned file 0 t →
      At (historicalUse localSinsemilla localPedersen) t (fun _ u => positioned file 0 u))
    (files : ∀ setup file use t u v, initialized setup →
      IO.FS.Handle.mk input.advance .read t = .ok file u →
      historicalUse localSinsemilla localPedersen u = .ok use v → positioned file 0 v →
      HistoricalPrefixFile m mode setup file use actions lines (positioned file) (supply file))
    (deliver : ∀ file, HistoricalPrefixDelivery m mode (positioned file) (supply file))
    (cleanup : ∀ setup file t, initialized setup → positioned file setup.last t →
      At (stopReplay setup.providers supervision) t (fun _ u => finished u)) :
    At (replayTo input legacyH600 cut supervision localSinsemilla localPedersen script localSapling actions sprout) s
      (fun r t => finished t ∧ ∃ setup, initialized setup ∧
        HistoricalReplay m (mode setup.providers actions) setup lines r) := by
  unfold replayTo
  apply start.bind
  intro setup t ⟨ht, height, profile, ready⟩
  apply at_finally (p := fun r z => ∃ file, positioned file setup.last z ∧
    HistoricalReplay m (mode setup.providers actions) setup lines r)
  · obtain ⟨file,u,opened,hu,hFile⟩ := openFile setup t ready ht
    apply At.bind (p := fun f z => f = file ∧ z = u) ⟨file,u,opened,rfl,rfl⟩
    intro f z h
    rw [h.1,h.2]
    obtain ⟨use,v,realized,hv⟩ := setupMode file u hu hFile
    apply At.bind (p := fun a z => a = use ∧ z = v) ⟨use,v,realized,rfl,rfl⟩
    intro a z h
    rw [h.1,h.2]
    exact (replayFile_complete height profile (files setup file use t u v ready opened realized hv)
      (deliver file) hv).weaken (fun _ _ ⟨endOfFile, completed⟩ => ⟨file, endOfFile, completed⟩)
  · intro r u ⟨file, hu, completed⟩
    exact (cleanup setup file u ready hu).weaken (fun _ _ done => ⟨done, setup, ready, completed⟩)

end Zcash.Runtime.NU8Capacity
