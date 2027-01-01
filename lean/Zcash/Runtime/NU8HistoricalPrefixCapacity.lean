module

public import Zcash.Runtime.NU8CapacityIO
public import Zcash.Runtime.NU8Prefix
public import Zcash.Runtime.Historical.BranchIO
public import Zcash.Experimental.NU8.Acceptance.Source
public import Zcash.Chain.Historical.BranchProofs
public import Zcash.Validation.Historical.LocalHeaderGenesisProofs
import all Zcash.Runtime.NU8Prefix
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8Capacity

open Zcash.Chain.Historical Zcash.Experimental.NU8 Zcash.Primitives
open Zcash.Runtime.Historical Zcash.Validation.Historical
open NU8Prefix

/-- Ordinary admission preserves the complete profile, including its NU8
activation. The fixture overlay is only in the explicitly selected branch. -/
theorem admitReplay_preserves_deployment {bytes cut a profile}
    (admitted : admitReplay bytes false cut = .ok a)
    (decoded : decodeProfile bytes = .ok profile) :
    a.deployment = profile := by
  unfold admitReplay admitReplayTyped decodeProfile at *
  cases doc : NU8Prefix.profileDocument bytes with
  | error e => simp [doc, Functor.map, Except.map] at decoded
  | ok pair =>
    obtain ⟨p, consensus⟩ := pair
    have same : p = profile := by simpa [doc, Functor.map, Except.map] using decoded
    subst profile
    simp only [doc, Except.mapError, bind, Except.bind] at admitted
    cases activation : p.consensus.activations.nu8 with
    | none => simp [NU8Prefix.admit, activation, bind, Except.bind, pure, Except.pure, throw,
        MonadExcept.throw, Except.mapError] at admitted
    | some h =>
      cases selected : Acceptance.Deployment.select p h with
      | error e =>
        cases e <;> simp [NU8Prefix.admit, activation, selected, bind, Except.bind, pure, Except.pure,
          throw, MonadExcept.throw, Except.mapError] at admitted
      | ok chosen =>
        cases chosen with
        | historical =>
          simp [NU8Prefix.admit, activation, selected, bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw, Except.mapError] at admitted
        | modern _ =>
          by_cases before : cut.getD (h - 1) < h
          · have exactAdmission : (⟨consensus,p,cut.getD (h - 1)⟩ : Admission) = a := by
              simpa [NU8Prefix.admit, activation, selected, before, bind, Except.bind, pure, Except.pure,
                throw, throwThe, MonadExceptOf.throw, Except.mapError] using admitted
            exact congrArg Admission.deployment exactAdmission.symm
          · simp [NU8Prefix.admit, activation, selected, before, bind, Except.bind, pure, Except.pure,
              throw, throwThe, MonadExceptOf.throw, Except.mapError] at admitted

/-- Startup source is bound to the exact read buffers and to the one
admission selected before the initializer, not to an initialization JSON. -/
structure RawGenesisSetup (profileBytes raw : ByteArray) (overlay : Bool) (cut : Option Nat)
    (setup : ReplaySetup) : Prop where
  admission : ∃ a, admitReplay profileBytes overlay cut = .ok a ∧
    setup.deployment = a.deployment ∧ setup.consensus = a.consensus ∧ setup.last = a.last
  checked : ∃ execution, setup.providers.execution = some execution ∧
    LocalReplayAdmission execution ⟨setup.consensus, setup.deployment, setup.last⟩
  initialized : LocalHeader.initializeGenesis setup.deployment raw = .ok setup.initial
  genesis : LocalHeader.GenesisSource setup.deployment raw setup.initial

theorem RawGenesisSetup.coordinates {profileBytes raw overlay cut setup}
    (source : RawGenesisSetup profileBytes raw overlay cut setup) :
    setup.initial.height = 0 ∧ setup.initial.profile = setup.deployment := by
  obtain ⟨_,_,_,_,_,origin,_⟩ := source.genesis.original
  exact ⟨origin.2.1, origin.1⟩

/-- The selected startup computes the founding state from the admitted
profile and raw genesis before the key acquisition calls. -/
theorem openLocalReplay_complete {profilePath rawGenesis overlay cut execution profileBytes raw a s}
    {live : World → Prop}
    (profile : At (IO.FS.readBinFile profilePath) s (fun bytes t => bytes = profileBytes ∧ live t))
    (admitted : admitReplay profileBytes overlay cut = .ok a)
    (supported : ∃ checked, checkLocalReplay execution a = .ok checked)
    (genesis : LocalHeader.GenesisInput a.deployment raw)
    (readRaw : ∀ t, live t → At (IO.FS.withFile rawGenesis .read fun file =>
      file.read (USize.ofNat (Zcash.Types.maxBlockBytes + 1))) t (fun bytes u => bytes = raw ∧ live u)) :
    At (openLocalReplay profilePath rawGenesis overlay cut execution) s
      (fun opening t => live t ∧ admitReplay profileBytes overlay cut = .ok opening.admission ∧
        LocalHeader.initializeGenesis opening.admission.deployment raw = .ok opening.initial ∧
        LocalHeader.GenesisSource opening.admission.deployment raw opening.initial) := by
  obtain ⟨checked,supported⟩ := supported
  obtain ⟨state, initialized, source⟩ := LocalHeader.initializeGenesis_complete genesis
  obtain ⟨_,_,_,_,_,origin,_⟩ := source.original
  unfold openLocalReplay
  apply profile.bind
  intro bytes t ⟨rfl, ht⟩
  rw [admitted]
  change At ((pure a : IO Admission) >>= _) t _
  refine (At.pure (post := fun a' t' => a' = a ∧ live t') ⟨rfl,ht⟩).bind ?_
  rintro admittedProfile u ⟨sameAdmission,hu⟩
  subst admittedProfile
  rw [supported]
  change At ((pure checked : IO _) >>= _) u _
  refine (At.pure (post := fun c v => c = checked ∧ live v) ⟨rfl,hu⟩).bind ?_
  rintro checkedProfile v ⟨sameCheck,hv⟩
  subst checkedProfile
  apply (readRaw v hv).bind
  rintro genesisBytes w ⟨sameBytes,hw⟩
  subst genesisBytes
  change localGenesis a raw = .ok state at initialized
  rw [initialized]
  refine At.bind (p := fun st v => st = state ∧ live v) (At.pure ⟨rfl,hw⟩) ?_
  rintro st z ⟨sameState,hz⟩
  subst st
  simp only [origin.1, decide_true, ↓reduceIte]
  exact At.pure ⟨hz,rfl,initialized,source⟩

/-- Allocation keeps the admitted cut and its deployment/tree evidence attached
to the exact providers and founding state. It performs no startup reads. -/
theorem prepareLocalReplay_complete {supervision keys sprout phgr execution profileBytes raw overlay cut s}
    {opening : LocalReplayOpening execution} {live : World → Prop} (initial : live s)
    (admitted : admitReplay profileBytes overlay cut = .ok opening.admission)
    (initialized : LocalHeader.initializeGenesis opening.admission.deployment raw = .ok opening.initial)
    (source : LocalHeader.GenesisSource opening.admission.deployment raw opening.initial)
    (allocate : ∀ t, live t → At (allocateLocalReplayProviders supervision keys sprout phgr execution) t
      (fun _ u => live u)) :
    At (prepareLocalReplay opening supervision keys sprout phgr) s
      (fun setup t => live t ∧ setup.providers.execution = some execution ∧
        setup.providers.localSapling = some keys ∧ RawGenesisSetup profileBytes raw overlay cut setup) := by
  unfold prepareLocalReplay
  obtain ⟨p,v,ran,hv⟩ := allocate s initial
  refine At.bind (p := fun returned z => returned = p ∧ z = v) ⟨p,v,ran,rfl,rfl⟩ ?_
  rintro returned z ⟨sameProvider,sameWorld⟩
  subst returned z
  unfold allocateLocalReplayProviders at ran
  obtain ⟨_,_,_,tail⟩ := BranchProbe.returned_bind ran
  obtain ⟨_,_,_,tail⟩ := BranchProbe.returned_bind tail
  obtain ⟨_,_,_,tail⟩ := BranchProbe.returned_bind tail
  obtain ⟨_,_,_,tail⟩ := BranchProbe.returned_bind tail
  obtain ⟨rfl,_⟩ := EST.Out.ok.inj tail
  exact At.pure ⟨hv, rfl, rfl,
    ⟨⟨opening.admission,admitted,rfl,rfl,rfl⟩,⟨execution,rfl,opening.checked⟩,initialized,source⟩⟩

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
    At (BranchProbe.attemptWith p limit use p.execution.isSome actions c x) s (fun r t =>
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
    ∃ x, decodeReplayAdvance setup.providers edge.issued (edge.issued - 1) (lines edge.issued) =
      .ok x ∧ edge.source = x.source

def historicalPrefixInitial (setup : ReplaySetup) : Branch.Controller := ⟨⟨setup.initial, []⟩, 0⟩

/-- A parent and its file world reached from the opened session. A successor
is the exact installation returned by the prior attempt, not a source-valid
substitute for its after-image. The step uses only the preceding read and
attempt; neither the requested cut nor EOF needs to succeed to reach it. -/
inductive HistoricalPrefixReached (setup : ReplaySetup) (file : IO.FS.Handle) (use : HistoricalUse)
    (actions : Option BranchProbe.ActionPolicy) (lines : Nat → String) (start : World) :
    Branch.Controller → World → Prop where
  | initial : HistoricalPrefixReached setup file use actions lines start (historicalPrefixInitial setup) start
  | next {c s t u x} {ok : Branch.Checked c x} :
      HistoricalPrefixReached setup file use actions lines start c s →
      c.generation < setup.last →
      file.getLine s = .ok (lines (c.generation + 1)) t →
      decodeReplayAdvance setup.providers (c.generation + 1) c.generation (lines (c.generation + 1)) = .ok x →
      BranchProbe.attemptWith setup.providers (c.generation + 1) use setup.providers.execution.isSome actions c x t =
        .ok (.ok ok) u →
      HistoricalPrefixReached setup file use actions lines start (Branch.install ok) u

/-- Fixing the generation fixes both the full parent and its world in this
session. The worlds of the intermediate read and attempt agree separately. -/
theorem HistoricalPrefixReached.determined {setup file use actions lines start c s d v}
    (first : HistoricalPrefixReached setup file use actions lines start c s)
    (second : HistoricalPrefixReached setup file use actions lines start d v)
    (generation : c.generation = d.generation) : c = d ∧ s = v := by
  induction first generalizing d v with
  | initial =>
    cases second with
    | initial => exact ⟨rfl, rfl⟩
    | next => simp [historicalPrefixInitial, Branch.install] at generation
  | @next c s t u x ok prior room read decoded ran ih =>
    cases second with
    | initial => simp [historicalPrefixInitial, Branch.install] at generation
    | @next d v w z y other earlier _ sameRead sameDecode sameRun =>
      obtain ⟨rfl, rfl⟩ := ih earlier (Nat.add_right_cancel generation)
      have world := (EST.Out.ok.inj (read.symm.trans sameRead)).2
      subst w
      have candidate := Except.ok.inj (decoded.symm.trans sameDecode)
      subst y
      obtain ⟨checked, rfl⟩ := EST.Out.ok.inj (ran.symm.trans sameRun)
      cases Except.ok.inj checked
      exact ⟨rfl, rfl⟩

/-- In particular, adding a coin at a vacant key cannot produce an alternate
reached parent at the same line, even with its generation and world intact. -/
theorem HistoricalPrefixReached.excludes_coin {setup file use actions lines start c s d v}
    {point : Zcash.Types.OutPoint} {coin : Utxo}
    (reached : HistoricalPrefixReached setup file use actions lines start c s)
    (generation : c.generation = d.generation) (vacant : c.active.state.utxos[point]? = none)
    (inserted : d.active.state.utxos[point]? = some coin) :
    ¬ HistoricalPrefixReached setup file use actions lines start d v := by
  intro alternative
  obtain ⟨rfl, _⟩ := reached.determined alternative generation
  rw [vacant] at inserted
  contradiction

/-- Read, admission and EOF are required only on this session's actually
reached prefix. Admission uses the post-world of that very read. -/
structure HistoricalPrefixFile (setup : ReplaySetup) (file : IO.FS.Handle) (use : HistoricalUse)
    (actions : Option BranchProbe.ActionPolicy) (lines : Nat → String)
    (live : Nat → World → Prop) (supply : HistoricalPrefixSupply) (start : World) : Prop where
  read : ∀ c s, HistoricalPrefixReached setup file use actions lines start c s →
    c.generation < setup.last → live c.generation s →
    At file.getLine s (fun row t => row = lines (c.generation + 1) ∧ live (c.generation + 1) t)
  admit : ∀ c s t, HistoricalPrefixReached setup file use actions lines start c s →
    c.generation < setup.last → live c.generation s → live (c.generation + 1) t →
    file.getLine s = .ok (lines (c.generation + 1)) t →
    ∃ x, decodeReplayAdvance setup.providers (c.generation + 1) c.generation (lines (c.generation + 1)) = .ok x ∧
      supply setup.providers use actions c x t
  eof : ∀ c s, HistoricalPrefixReached setup file use actions lines start c s →
    c.generation = setup.last → live setup.last s →
    At file.getLine s (fun row t => row.isEmpty = true ∧ live setup.last t)

/-- Construct a two-line file contract from the positioned reads and each
line's service at its actual post-read world. The second service is required
only after the first attempt actually returns its checked edge. -/
theorem HistoricalPrefixFile.ofTwoLines {m mode setup file use actions lines live supply start x₁ x₂}
    (cut : setup.last = 2)
    (decode₁ : decodeReplayAdvance setup.providers 1 0 (lines 1) = .ok x₁)
    (decode₂ : decodeReplayAdvance setup.providers 2 1 (lines 2) = .ok x₂)
    (first : At file.getLine start (fun row t =>
      row = lines 1 ∧ live 1 t ∧ supply setup.providers use actions (historicalPrefixInitial setup) x₁ t))
    (second : ∀ (ok : Branch.Checked (historicalPrefixInitial setup) x₁) t u,
      file.getLine start = .ok (lines 1) t →
      BranchProbe.attemptWith setup.providers 1 use setup.providers.execution.isSome actions (historicalPrefixInitial setup) x₁ t =
        .ok (.ok ok) u →
      live 1 u → At file.getLine u (fun row v =>
        row = lines 2 ∧ live 2 v ∧ supply setup.providers use actions (Branch.install ok) x₂ v))
    (eof : ∀ s, live 2 s → At file.getLine s (fun row t => row.isEmpty = true ∧ live 2 t))
    (deliver : HistoricalPrefixDelivery m mode live supply) :
    HistoricalPrefixFile setup file use actions lines live supply start := by
  obtain ⟨row₁,t₁,read₁,rfl,live₁,service₁⟩ := first
  obtain ⟨_,u,attempt₁,liveOut,ok,rfl,_⟩ := deliver setup.providers 1 use actions
    (historicalPrefixInitial setup) x₁ t₁ service₁ (by change 0 < 1; decide) live₁
  obtain ⟨row₂,t₂,read₂,rfl,live₂,service₂⟩ := second ok t₁ u read₁ attempt₁ liveOut
  have genesis : HistoricalPrefixReached setup file use actions lines start (historicalPrefixInitial setup) start :=
    .initial
  have reached : HistoricalPrefixReached setup file use actions lines start (Branch.install ok) u :=
    .next genesis (by simp [historicalPrefixInitial, cut]) read₁ decode₁ attempt₁
  have earlier : ∀ {c s}, HistoricalPrefixReached setup file use actions lines start c s →
      c.generation < setup.last →
      (c = historicalPrefixInitial setup ∧ s = start) ∨ (c = Branch.install ok ∧ s = u) := by
    intro c s path room
    have choices : c.generation = 0 ∨ c.generation = 1 := by omega
    exact choices.elim (fun h => .inl (path.determined genesis h)) (fun h => .inr (path.determined reached h))
  refine ⟨?_, ?_, ?_⟩
  · intro c s path room _
    rcases earlier path room with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,t₁,read₁,rfl,live₁⟩
    · exact ⟨_,t₂,read₂,rfl,live₂⟩
  · intro c s t path room _ _ ran
    rcases earlier path room with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · cases (EST.Out.ok.inj (ran.symm.trans read₁)).2
      exact ⟨x₁,decode₁,service₁⟩
    · cases (EST.Out.ok.inj (ran.symm.trans read₂)).2
      exact ⟨x₂,decode₂,service₂⟩
  · intro _ s _ _ hs
    simpa only [cut] using (eof s (cut ▸ hs))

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
    (decoded : decodeReplayAdvance setup.providers (c.generation + 1) c.generation (lines (c.generation + 1)) = .ok x)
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

private theorem replay_step_complete {m mode setup file use actions lines live supply start c s}
    (files : HistoricalPrefixFile setup file use actions lines live supply start)
    (deliver : HistoricalPrefixDelivery m mode live supply)
    (prior : HistoricalPrefix m (mode setup.providers actions) setup lines c)
    (reached : HistoricalPrefixReached setup file use actions lines start c s)
    (room : c.generation < setup.last) (hl : live c.generation s) :
    At (replayStep file setup.providers use actions (c.generation + 1) c) s (fun next t =>
      live next.generation t ∧ next.generation = c.generation + 1 ∧
        HistoricalPrefix m (mode setup.providers actions) setup lines next ∧
        HistoricalPrefixReached setup file use actions lines start next t) := by
  obtain ⟨row, t, ran, rfl, ht⟩ := files.read c s reached room hl
  obtain ⟨x, decoded, service⟩ := files.admit c s t reached room hl ht ran
  unfold replayStep
  refine At.bind (p := fun row u => row = lines (c.generation + 1) ∧ u = t)
    ⟨_, t, ran, rfl, rfl⟩ ?_
  intro row u got
  rw [got.1, got.2, decoded]
  obtain ⟨_,v,attempted,liveOut,ok,rfl,source⟩ := deliver setup.providers (c.generation + 1) use actions c x t
    service (Nat.lt_succ_self _) ht
  have switched := historical_switch_one (post := fun ok u =>
    BranchProbe.attemptWith setup.providers (c.generation + 1) use setup.providers.execution.isSome actions c x t =
      .ok (.ok ok) u ∧
      live (c.generation + 1) u ∧ HistoricalPrefixEdge m (mode setup.providers actions) (Branch.recorded ok))
    ⟨.ok ok,v,attempted,ok,rfl,attempted,liveOut,source⟩
  change At (Branch.switchM (BranchProbe.attemptWith setup.providers (c.generation + 1) use
    setup.providers.execution.isSome actions) c [] [x] >>= _) t _
  apply switched.bind
  intro result u h
  obtain ⟨ok, rfl, attemptRun, out, checkedSource⟩ := h
  have next := install_source prior decoded checkedSource
  have height : (Branch.install ok).active.state.height = c.generation + 1 := next.height
  have child := reached.next room ran decoded attemptRun
  simpa only [height, beq_self_eq_true, Bool.not_true, ↓reduceIte] using
    (At.pure (s := u) (a := Branch.install ok) ⟨out, rfl, next, child⟩)

private theorem replay_range_complete {m mode setup file use actions lines live supply start}
    (files : HistoricalPrefixFile setup file use actions lines live supply start)
    (deliver : HistoricalPrefixDelivery m mode live supply) (n : Nat) {h c s}
    (index : h = c.generation + 1) (prior : HistoricalPrefix m (mode setup.providers actions) setup lines c)
    (reached : HistoricalPrefixReached setup file use actions lines start c s)
    (room : c.generation + n ≤ setup.last) (hl : live c.generation s) :
    At (forIn (List.range' h n) c (fun h c => do
      let next ← replayStep file setup.providers use actions h c
      pure (.yield next))) s (fun next t => live next.generation t ∧ next.generation = c.generation + n ∧
        HistoricalPrefix m (mode setup.providers actions) setup lines next ∧
        HistoricalPrefixReached setup file use actions lines start next t) := by
  induction n generalizing h c s with
  | zero => exact At.pure ⟨hl, by simp, prior, reached⟩
  | succ n ih =>
    subst h
    rw [List.range'_succ, List.forIn_cons]
    have step := replay_step_complete files deliver prior reached (by omega) hl
    apply ((step.bind (fun next t done => At.pure (a := ForInStep.yield next) done) :
      At _ s (fun r t => match r with
        | .yield next => live next.generation t ∧ next.generation = c.generation + 1 ∧
            HistoricalPrefix m (mode setup.providers actions) setup lines next ∧
            HistoricalPrefixReached setup file use actions lines start next t
        | .done _ => False))).bind
    intro result t hr
    cases result with
    | done => exact False.elim hr
    | yield next =>
      obtain ⟨ht, gen, nextHistory, child⟩ := hr
      have tail := ih (h := c.generation + 1 + 1) (c := next) (s := t)
        (by rw [gen]) nextHistory child (by omega) ht
      exact tail.weaken (fun _ _ ⟨l, g, p, a⟩ => ⟨l, by omega, p, a⟩)

/-- Complete the actual file loop, exposing the position just before EOF.
The reached spine certifies the controller returned after the final checks. -/
theorem replayFile_reached_complete {m mode setup file use actions lines live supply s}
    (height : setup.initial.height = 0) (profile : setup.initial.profile = setup.deployment)
    (files : HistoricalPrefixFile setup file use actions lines live supply s)
    (deliver : HistoricalPrefixDelivery m mode live supply) (hs : live 0 s) :
    At (replayFile setup file use actions) s (fun r t => live setup.last t ∧
      HistoricalReplay m (mode setup.providers actions) setup lines r ∧
      ∃ beforeEOF, HistoricalPrefixReached setup file use actions lines s r.controller beforeEOF ∧
        live setup.last beforeEOF) := by
  let init := historicalPrefixInitial setup
  have start : HistoricalPrefix m (mode setup.providers actions) setup lines init :=
    ⟨height, profile, .here, by simp [init, historicalPrefixInitial]⟩
  unfold replayFile
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one]
  apply (replay_range_complete files deliver setup.last (c := init) (h := 1) rfl start .initial
    (by simp [init, historicalPrefixInitial]) hs).bind
  intro c t ⟨ht, cut, prior, reached⟩
  have atCut : c.generation = setup.last := by simpa [init, historicalPrefixInitial] using cut
  apply (files.eof c t reached atCut (atCut ▸ ht)).bind
  intro row u ⟨empty, hu⟩
  have right : c.active.state.height = setup.last := prior.height.trans atCut
  simp only [empty, ↓reduceIte, right, prior.profile, beq_self_eq_true,
    decide_true, Bool.and_self]
  exact At.pure ⟨hu, ⟨rfl, rfl, atCut, prior⟩, t, reached, atCut ▸ ht⟩

/-- Complete the same range loop, using the exact post-world of each file
read and singleton install. The real EOF, final height and deployment
checks are still executed. -/
theorem replayFile_complete {m mode setup file use actions lines live supply s}
    (height : setup.initial.height = 0) (profile : setup.initial.profile = setup.deployment)
    (files : HistoricalPrefixFile setup file use actions lines live supply s)
    (deliver : HistoricalPrefixDelivery m mode live supply) (hs : live 0 s) :
    At (replayFile setup file use actions) s (fun r t => live setup.last t ∧
      HistoricalReplay m (mode setup.providers actions) setup lines r) :=
  (replayFile_reached_complete height profile files deliver hs).weaken
    (fun _ _ result => ⟨result.1, result.2.1⟩)

private theorem at_finally {α β : Type} {act : IO α} {clean : IO β} {s : World}
    {p q : α → World → Prop} (run : At act s p)
    (cleanup : ∀ a t, p a t → At clean t (fun _ u => q a u)) :
    At (tryFinally act clean) s q := by
  obtain ⟨a,t,ran,ha⟩ := run
  obtain ⟨b,u,done,hb⟩ := cleanup a t ha
  refine ⟨a,u,?_,hb⟩
  change EST.bind (instMonadFinallyEIO._aux_1 act (fun _ => clean)) (fun pair => EST.pure pair.1) s = _
  simp only [EST.bind,instMonadFinallyEIO._aux_1,ran,done,EST.pure]

/-- Initialization, file availability, selected mode setup and cleanup are
separate obligations. Admission at each step uses only the actual prior
prefix; delivery, not admission, establishes the current attempt's result. -/
theorem replayTo_complete {m mode input legacyH600 cut supervision localSinsemilla localPedersen
    script localSapling actions sprout signatures lines s} {live : World → Prop}
    {positioned : IO.FS.Handle → Nat → World → Prop} {supply : IO.FS.Handle → HistoricalPrefixSupply}
    {finished : World → Prop} {initialized : ReplaySetup → Prop}
    (start : At (prepareReplay input legacyH600 cut supervision localPedersen script localSapling sprout signatures) s
      (fun setup t => live t ∧ setup.initial.height = 0 ∧ setup.initial.profile = setup.deployment ∧
        initialized setup))
    (openFile : ∀ setup t, initialized setup → live t →
      At (IO.FS.Handle.mk input.advance .read) t (fun file u => live u ∧ positioned file 0 u))
    (setupMode : ∀ file t, live t → positioned file 0 t →
      At (historicalUse localSinsemilla localPedersen) t (fun _ u => positioned file 0 u))
    (files : ∀ setup file use t u v, initialized setup →
      IO.FS.Handle.mk input.advance .read t = .ok file u →
      historicalUse localSinsemilla localPedersen u = .ok use v → positioned file 0 v →
      HistoricalPrefixFile setup file use actions lines (positioned file) (supply file) v)
    (deliver : ∀ file, HistoricalPrefixDelivery m mode (positioned file) (supply file))
    (cleanup : ∀ setup file t, initialized setup → positioned file setup.last t →
      At (stopReplay setup.providers supervision) t (fun _ u => finished u)) :
    At (replayTo input legacyH600 cut supervision localSinsemilla localPedersen script localSapling actions sprout
      signatures) s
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
