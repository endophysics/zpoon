module

public import Zcash.Runtime.NU8SelectedSource
public import Zcash.Runtime.NU8SourceSapling
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8SelectedMixedCapacity
import all Zcash.Runtime.V7PQDriver
public import Zcash.Validation.Historical.ScriptLocal

@[expose] public section

namespace Zcash.Runtime.NU8SourceSupply
open Zcash.Experimental.NU8 Acceptance NU8Capacity
open Zcash.Validation.Historical hiding State

/-- The selected local operations of this very provider record. The key pair
and PQ identity are obtained at startup; all subsequent turns retain them.
Neither the number of workers nor an optional batch owner is fixed here. -/
structure LocalProfile (p : NU8Acceptance.Providers) (check : LocalActionCheck.Checker) where
  keys : SaplingGroth16.Keys
  keys_eq : p.localSapling = some keys
  script_eq : p.scripts.legacy.script = ScriptLocal.combined
  pqBuild : Authorization.PQ.Build
  pq_eq : p.scripts.pq.mode = .local pqBuild
  header_eq : p.headerMode = .lean
  recovery_eq : p.recoveryMode.mode = .lean
  pedersen : p.localPedersen = true
  sinsemilla : p.localSinsemilla = true
  jubjub : p.localRedJubjub = false
  pallas : p.redpallas = none
  supervision : p.sapling.supervision = none

theorem LocalProfile.identity {p check} (profile : LocalProfile p check) :
    p.scripts.pq.identity = profile.pqBuild := by
  simp [V7PQ.Backend.identity, profile.pq_eq]

theorem LocalProfile.noConflict {p check} (profile : LocalProfile p check) :
    (p.localRedJubjub && p.localSapling.isSome) = false := by simp [profile.jubjub]

theorem LocalProfile.actionMode {p check} (profile : LocalProfile p check) :
    NU8AttemptCapacity.ActionMode p (some check) := .ordinary profile.pallas

theorem LocalProfile.ready {p check} (profile : LocalProfile p check) : Selection.ModernReady p := by
  simp [Selection.ModernReady, profile.pq_eq, V7PQ.VerifyMode.localHash]

theorem LocalProfile.wholeLocal {p check} (profile : LocalProfile p check) :
    NU8Capacity.wholeLocal p (some check) = true := by
  simp [NU8Capacity.wholeLocal, NU8Acceptance.externalOperations, profile.header_eq, profile.script_eq,
    profile.pq_eq, profile.keys_eq, profile.pedersen, profile.sinsemilla, profile.recovery_eq,
    V7PQ.VerifyMode.localHash, ScriptLocal.combined, ScriptLocal.hashes, ScriptLocal.withHashes, ScriptLocal.withEcdsa]

theorem LocalProfile.localSlot {p check} (profile : LocalProfile p check) (j : MixedShielded.Job) :
    Transport.localSlot p.localSapling.isSome true j = true := by
  by_cases pool : j.pool = .sapling <;>
    simp [Transport.localSlot, Transport.localCovers, LocalActionCheck.covers, profile.keys_eq, pool]

/-- The selected Action relation and its component correspondence. A concrete
executable supplies this once; it is not an operating callback on a block or
a reached IO world. -/
structure ActionRules (m : Meaning) (check : LocalActionCheck.Checker) where
  ValidAt : MixedShielded.Job → Prop
  primitive : ∀ j, ValidAt j → PrimitiveSource m j
  realize : ∀ j, ValidAt j → ∀ owner,
    ∃ x : NU8SelectedEvidence.ActionInput check j, NU8SelectedEvidence.Material m j
      x.prepared.bindingPoint.representation (x.residual owner).calls

/-- Validity for every actual occurrence of the derived inventory. Looking up
an equal-valued job elsewhere does not discharge a positioned obligation. -/
structure ShieldedSource (m : Meaning) {p check} (profile : LocalProfile p check)
    (action : ActionRules m check) (plan : MixedShielded.Plan) : Prop where
  sapling : ∀ (i : Nat) j, (MixedShielded.jobs plan)[i]? = some j → j.pool = .sapling →
    NU8SourceSapling.ValidAt m profile.keys j
  action : ∀ (i : Nat) j, (MixedShielded.jobs plan)[i]? = some j → LocalActionCheck.covers j = true →
    action.ValidAt j

theorem ShieldedSource.realization {m p check profile action plan}
    (source : ShieldedSource m (p := p) (check := check) profile action plan) :
    NU8SelectedEvidence.Realization m p.localSapling (some check) plan := by
  constructor
  · intro i j k job keys pool
    have same := Option.some.inj (keys.symm.trans profile.keys_eq)
    subst k
    exact (source.sapling i j job pool).realize
  · intro i j checker job selected covered
    cases Option.some.inj selected
    exact action.realize j (source.action i j job covered) _

theorem ShieldedSource.primitive {m p check profile action prepared rows}
    (source : ShieldedSource m (p := p) (check := check) profile action ⟨prepared,rows⟩) :
    Acceptance.ShieldedSource m prepared rows := by
  intro j mem
  obtain ⟨i,atJob⟩ := List.getElem?_of_mem mem
  by_cases pool : j.pool = .sapling
  · exact (source.sapling i j atJob pool).primitive
  · exact action.primitive j (source.action i j atJob (by simp [LocalActionCheck.covers,pool]))

/-- Source validity before entering a validator: original bytes and time,
the represented parent, and the per-job relations on the canonical schedule.
The caller supplies neither that schedule's realization nor a receipt list. -/
structure SourceCandidate (m : Meaning) {p check} (profile : LocalProfile p check)
    (action : ActionRules m check) (parent : State) (generation : Nat)
    (raw : Zcash.Chain.Historical.Branch.Input) (i : SourceHistory.Input) : Prop where
  domain : SupportedSource m parent generation raw i
  allowed : SourceAllowed m parent generation raw i p.scripts.pq.identity
  shielded : ∀ trees mmr plan original,
    SourceHistory.Canonical m parent generation raw i trees mmr →
    Admitted m (scope parent generation raw) (i.fill trees mmr) plan p.scripts.pq.identity original →
    ShieldedSource m profile action plan

/-- Construct the source candidate from independent schedules and original
per-site validity. The generic old source's primitive inventory is produced
from those same predicates, not supplied twice by the caller. -/
theorem SourceCandidate.ofSourceRows {m p check profile action parent generation raw i rows}
    (domain : SupportedSource m parent generation raw i)
    (time : Header.Eligible (scope parent generation raw) i.block)
    (transparent : SourceReplies.TransparentSource m.transparent
      ((i.retained parent).view (scope parent generation raw)) p.scripts.pq.identity)
    (recovery : RecoverySource m ((i.retained parent).view (scope parent generation raw)))
    (schedule : AuthorizationProgress.ShieldedPreparation.Planned
      ((i.retained parent).view (scope parent generation raw))
      ⟨(i.retained parent).view (scope parent generation raw), rows⟩)
    (shielded : ShieldedSource m (p := p) (check := check) profile action
      ⟨(i.retained parent).view (scope parent generation raw), rows⟩) :
    SourceCandidate m profile action parent generation raw i := by
  refine ⟨domain,⟨⟨transparent,⟨rows,schedule.rows,shielded.primitive⟩,recovery⟩,time⟩,?_⟩
  intro trees mmr plan original canonical admitted
  have passed := AuthorizationProgress.ShieldedPreparation.planned_complete schedule
  have reached := AuthorizationProgress.ShieldedPreparation.planned_complete admitted.obligations.schedule
  exact Except.ok.inj (passed.symm.trans reached) ▸ shielded

theorem SourceCandidate.selected {m p check profile action parent generation raw i}
    (source : SourceCandidate m (p := p) (check := check) profile action parent generation raw i)
    (session : Nat) :
    ∃ trees mmr plan original r,
      SourceHistory.Canonical m parent generation raw i trees mmr ∧
      NU8SelectedEvidence.Realization m p.localSapling (some check) plan ∧
      NU8SelectedEvidence.Selected m p.localSapling (some check) session (scope parent generation raw)
        (i.fill trees mmr) plan p.scripts.pq.identity original r := by
  obtain ⟨trees,mmr,plan,original,canonical,admitted⟩ := source.domain.admitted source.allowed
  have realization := (source.shielded trees mmr plan original canonical admitted).realization
  obtain ⟨r,selected⟩ := realization.admitted session admitted
  exact ⟨trees,mmr,plan,original,r,canonical,realization,selected⟩

end Zcash.Runtime.NU8SourceSupply
