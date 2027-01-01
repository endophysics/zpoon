module

public import Zcash.Runtime.NU8SourceSupply
public import Zcash.Experimental.NU8.Acceptance.ProtocolEquihashProofs
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8AttemptCapacityBatch
import all Zcash.Runtime.NU8ScriptSupply
import all Zcash.Runtime.NU8ScriptBackend
import all Zcash.Runtime.NU8ProtocolPedersen
import all Zcash.Runtime.NU8ProtocolSinsemilla
import all Zcash.Runtime.V7PQDriver

@[expose] public section

namespace Zcash.Runtime.NU8SourceOperating
open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity NU8AttemptCapacity
open Zcash.Experimental.NU8.Authorization
open Zcash.Pools.Transparent.Script
open Zcash.Validation.Historical hiding State

/-- Component equalities for this local route, not correctness assumptions
about a consensus checker. The shielded equations are fixed independently
at the corresponding source sites. -/
structure ConcreteMeanings (m : Meaning) : Prop where
  sha : m.sha = Digest.sha
  script : m.transparent.script = ScriptLocal.primitives
  bonsai : m.transparent.bonsai = PQ.Bonsai.concrete
  header : m.equihash = ProtocolEquihash.Valid
  pedersen : m.pedersen = Zcash.Primitives.Pedersen.Protocol.tree
  sinsemilla : m.sinsemilla = Zcash.Primitives.Sinsemilla.tree
  recovery : m.recovery = Zcash.Pools.Orchard.Recovery.LocalExec.primitives

/-- The selected runtime profile guard is the executable form of the
source's canonical empty root and frontier, not a new successful check. -/
theorem ConcreteMeanings.pedersenProfile {m p q} (concrete : ConcreteMeanings m)
    (initial : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile) :
    Profile p q := by
  intro _
  have roots := initial.1
  rw [concrete.pedersen,← Zcash.Primitives.Pedersen.Protocol.emptyRoots_reference] at roots
  exact decide_eq_true ⟨roots,(Zcash.Pools.Sapling.NoteTree.Codec.encode_of_format initial.2).symm⟩

/-- The selected observer cells belong to the reached attempt. Primitive
results are pure and are not supplied by these effect capabilities. -/
structure PrimitiveSinks {live : World → Prop} (refs : References live) (a : Setup) : Prop where
  fields : refs.owns a.log.fields
  stages : refs.owns a.stages
  sapling : refs.owns a.sapling
  action : refs.owns a.action

private theorem header_local {live p check session a q x m} {refs : References live}
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (source : PreparedSource m q x) (sink : PrimitiveSinks refs a) :
    Service live (NU8Acceptance.headerExchange p.headerMode p.headerCommand p.headerDeadline session a.log.fields
      (Header.request q x.block)) (.result (Header.request q x.block) true) := by
  let r := Header.request q x.block
  have valid : ProtocolEquihash.Valid r := concrete.header ▸ source.header.2.2.2.2.2.2.1
  have room : ∃ p, Zcash.Primitives.Equihash.Profile.select r.n r.k = some p ∧
      p.count ≤ (none : Option Nat).getD p.count := by
    obtain ⟨p,_,_,hp,_,_⟩ := valid
    exact ⟨p,hp,Nat.le_refl _⟩
  have eval := (ProtocolEquihash.evaluate_iff r none).mpr ⟨valid,room⟩
  simp only [profile.header_eq, NU8Acceptance.headerExchange, ProtocolEquihash.exchange, NU8Acceptance.observeEquihash]
  intro s hs
  apply (refs.modify _ _ sink.fields s hs).bind
  intro _ t ht
  exact At.pure ⟨by change (ProtocolEquihash.evaluate r).reply r = .result r true; simp [ProtocolEquihash.Evaluation.reply, eval], ht⟩

private theorem setup_services {live p check session a q x m job} {refs : References live}
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (source : PreparedSource m q x) (sink : PrimitiveSinks refs a)
    (width : job < 2 ^ 64) (atJob : a.job = job) :
    Services live m (a.actionTree p (a.base p (some check) session)) q x := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [Setup.actionTree, Setup.base, profile.pedersen, profile.sinsemilla, concrete.sha]
  · simpa [Setup.actionTree, Setup.base, profile.pedersen, profile.sinsemilla, atJob] using width
  · simpa [Setup.actionTree, Setup.base, profile.pedersen, profile.sinsemilla] using
      (header_local (session := session) profile concrete source sink)
  · intro milestone s hs
    simp only [Setup.actionTree, Setup.base, profile.pedersen, profile.sinsemilla, ↓reduceIte,
      ProtocolSinsemilla.withLocalTree, ProtocolPedersen.withLocalTree]
    exact (refs.modify _ _ sink.stages s hs).weaken fun _ _ alive => ⟨trivial,alive⟩
  · intro s hs
    simp only [Setup.actionTree, Setup.base, profile.pedersen, profile.sinsemilla, ↓reduceIte,
      ProtocolSinsemilla.withLocalTree, ProtocolPedersen.withLocalTree, NU8Acceptance.Log.modify]
    exact (refs.modify _ _ sink.fields s hs).bind fun _ _ ht => At.pure ⟨rfl,ht⟩

private theorem setup_trees {live p check a b m sc mc inputs s session} {refs : References live}
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (sink : PrimitiveSinks refs a) (backend : b = a.actionTree p (a.base p (some check) session)) :
    SelectedTreeTurns live m p a b sc mc inputs s := by
  constructor
  · intro _ _ _ _ start _ alive request _ _ _ _
    simp only [profile.pedersen, ↓reduceIte, backend, Setup.actionTree, Setup.base, profile.sinsemilla,
      ProtocolPedersen.withLocalTree, ProtocolSinsemilla.withLocalTree, ProtocolPedersen.sapling,
      NU8ProtocolPedersen.observe]
    apply (refs.modify _ _ sink.sapling start alive).bind
    intro _ _ ht
    exact At.pure ⟨by rw [concrete.pedersen, ConcretePedersen.exchange_eq],ht⟩
  · intro _ _ _ _ _ _ _ start _ alive request _ _ _ _
    simp only [profile.sinsemilla, ↓reduceIte, backend, Setup.actionTree, Setup.base, profile.pedersen,
      ProtocolPedersen.withLocalTree, ProtocolSinsemilla.withLocalTree, ProtocolSinsemilla.action,
      NU8ProtocolSinsemilla.observe]
    apply (refs.modify _ _ sink.action start alive).bind
    intro _ _ ht
    exact At.pure ⟨by rw [concrete.sinsemilla, ConcreteSinsemilla.exchange_eq]; rfl,ht⟩

/-- Derive the ordinary SHA, Equihash, Sapling and Action tree turns, at the
actual round and allocated sinks. The calculations receive original scopes. -/
theorem workerPrimitives {live p check m q x session job start} {refs : References live}
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (source : PreparedSource m q x)
    (sinks : ∀ entry, Individual.Entered p start entry → ∀ a u, SetupReach p live q entry job a u →
      PrimitiveSinks refs a) : WorkerPrimitives live p (some check) m q x session job start := by
  intro entry entered a u reached obs t observed
  have eq : a.backend p (some check) session obs = a.actionTree p (a.base p (some check) session) := by
    simp [Setup.backend, Setup.earlyGate]
  obtain ⟨round,_⟩ := reached.allocated
  have sink := sinks entry entered a u reached
  refine ⟨?_,?_⟩
  · rw [eq]
    exact setup_services profile concrete source sink round.width reached.job_eq
  · intro _ _ _ _ _ _
    exact setup_trees profile concrete sink eq

/-- The enabled branch has the same local computations, with setup now
indexed by the *reached* owner mode read and batch limits. -/
theorem batchPrimitives {live p check h mode m q x session job start} {refs : References live}
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (source : PreparedSource m q x)
    (sinks : ∀ entry, NU8BatchOwner.mode h start = .ok (some mode) entry → ∀ config u,
      BatchSetup.Reached config p live q entry job u → PrimitiveSinks refs config.toSetup) :
    BatchPrimitives live p h mode (some check) session m q x start job := by
  intro entry read config u formed
  have eq : (config.backend p session h (some check) mode).ordinary =
      config.toSetup.actionTree p (config.toSetup.base p (some check) session) := rfl
  obtain ⟨_,_,reached,_,_⟩ := formed.formed
  obtain ⟨round,_⟩ := reached.allocated
  have sink := sinks entry read config u formed
  refine ⟨?_,?_⟩
  · rw [eq]
    exact setup_services profile concrete source sink round.width reached.job_eq
  · intro _ _ _ _ _ _
    exact setup_trees profile concrete sink eq

private theorem scriptTurn {live p check context e} (profile : NU8SourceSupply.LocalProfile p check)
    (meaning : VM.Meaning ScriptLocal.primitives e) :
    NU8ScriptSupply.FramedPrimitive live p.scripts.legacy context e := by
  cases e with
  | attempt => trivial
  | hash site alg input output =>
    simpa [NU8ScriptSupply.FramedPrimitive, profile.script_eq, ScriptLocal.combined, ScriptLocal.hashes,
      ScriptLocal.withHashes, ScriptLocal.withEcdsa, ScriptLocal.Profile.answer, VM.Meaning,
      ScriptLocal.primitives, Zcash.Validation.Historical.ScriptHashes.primitives,
      Zcash.Validation.Historical.ScriptHashes.hash, ScriptSha.primitives] using meaning.symm
  | verify trial digest valid =>
    simpa [NU8ScriptSupply.FramedPrimitive, profile.script_eq, ScriptLocal.combined, ScriptLocal.hashes,
      ScriptLocal.withHashes, ScriptLocal.withEcdsa, ScriptLocal.Profile.answer, VM.Meaning,
      ScriptLocal.primitives, Zcash.Validation.Historical.ScriptHashes.primitives,
      Zcash.Validation.Historical.ScriptHashes.hash, ScriptSha.primitives] using meaning.symm

private theorem pqTurn {live p check m q x plan r id}
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (source : Obligations m q x plan p.scripts.pq.identity r)
    {row : PQ.Record} (atRow : row ∈ r.scripts.pq.records) {call : PQ.Receipt} (atCall : call ∈ row.calls) :
    NU8ScriptSupply.PQReply live p.scripts.pq id call.header call.event := by
  have truth := source.truth.transparent.pq row atRow call atCall
  have refinePQ := source.truth.transparent.refinement
  obtain ⟨opened,_,_,_,headers,_⟩ := (source.modern.pqRun row atRow).execution_complete
  have owner := headers call atCall
  cases h : call.event with
  | hash site double input output =>
    simp only [Transparent.CallMeaning,h] at truth
    simp only [NU8ScriptSupply.PQReply,profile.pq_eq,V7PQ.VerifyMode.localHash,↓reduceIte,V7PQ.localDigest]
    simp only [refinePQ.sha256,concrete.sha,Digest.sha] at truth
    cases double <;> simpa [Zcash.Primitives.Sha256.double] using truth.symm
  | verify site key signature accepted =>
    simp only [Transparent.CallMeaning,h] at truth
    simp only [NU8ScriptSupply.PQReply,profile.pq_eq,owner,PQ.header]
    have refl := refinePQ.verify key row.input.message.val PQ.context signature
    rw [concrete.bonsai] at refl
    have same : m.transparent.pq.verify p.scripts.pq.identity key row.input.message.val PQ.context signature =
        PQ.Bonsai.verify PQ.Bonsai.concrete key row.input.message.val PQ.context signature :=
      Bool.eq_iff_iff.mpr (refl.trans (PQ.Bonsai.verify_iff _ _ _ _ _).symm)
    exact same.symm.trans truth.symm

/-- All legacy and PQ opcodes are interpreted locally; only clearing the
actual Script fault cell is a host effect. This applies to every source
occurrence, including the old-format Script signing replay. -/
@[no_expose] def scriptTurns {live p check m q x plan r id origin}
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (source : Obligations m q x plan p.scripts.pq.identity r)
    (clear : Live live p.scripts.legacy.takeFailure) :
    NU8ScriptSupply.Turns live p.scripts id origin (x.view q) r where
  modern := source.modern
  primitives := m.transparent.script
  historical := source.historical
  association := NU8ScriptBackend.combined_association profile.script_eq
  clearFailure := clear
  legacyTurn row member _ e atEvent :=
    scriptTurn profile (concrete.script ▸ source.truth.transparent.legacy row member e (List.mem_of_getElem? atEvent))
  pqTurn _ member _ atCall _ := pqTurn profile concrete source member atCall
  oldTurn _ _ _ _ _ _ old _ e atEvent :=
    scriptTurn profile (concrete.script ▸ old.2.2.2.1 e (List.mem_of_getElem? atEvent))

/-- The selected parallel Script consumer recomputes from these same
source events. Its only remaining service is the reached pool transport. -/
def waveSource {p check m q x plan r}
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (source : Obligations m q x plan p.scripts.pq.identity r) :
    NU8ScriptSupply.WaveSource p.scripts (x.view q) r where
  modern := source.modern
  primitives := m.transparent.script
  legacyTruth := source.truth.transparent.legacy
  historical := source.historical
  profile := by
    constructor <;> intro f found
    · rw [concrete.script]
      simp [profile.script_eq, ScriptLocal.combined, ScriptLocal.hashes, ScriptLocal.withHashes,
        ScriptLocal.withEcdsa] at found
      subst f
      rfl
    · rw [concrete.script]
      simp [profile.script_eq, ScriptLocal.combined, ScriptLocal.hashes, ScriptLocal.withHashes,
        ScriptLocal.withEcdsa] at found
      subst f
      rfl

end Zcash.Runtime.NU8SourceOperating
