import Zcash.Runtime.NU8SourceOperatingModes
import Zcash.Runtime.NU8SourceSupplyStartup
import Zcash.Runtime.NU8SourceAction

namespace Zcash.Runtime.NU8SourceSupply
open Zcash.Experimental.NU8 Acceptance NU8Capacity
open Zcash.Validation.Historical.Ironwood
open Zcash.Experimental.NU8.Authorization
open Zcash.Validation.Historical hiding State

/-- The selected Ironwood rules are fixed by the executable. Every proof or
signature premise is the independent original-byte relation at its site. -/
def ActionRules.concrete (m : Meaning) : ActionRules m LocalDecision.check where
  ValidAt := NU8SourceAction.ValidAt m
  primitive := fun _ h => h.primitive
  realize := fun _ h owner => h.realize owner

private def concreteNonShielded (residual : Meaning) : Meaning :=
  {
    residual with
    transparent := {
      script := Zcash.Validation.Historical.ScriptLocal.primitives
      pq := ⟨fun _ => PQ.Bonsai.verify PQ.Bonsai.concrete, fun _ => Digest.sha⟩
      bonsai := PQ.Bonsai.concrete
      sha := Digest.sha
    }
    equihash := ProtocolEquihash.Valid
    pedersen := Zcash.Primitives.Pedersen.Protocol.tree
    sinsemilla := Zcash.Primitives.Sinsemilla.tree
    recovery := Zcash.Pools.Orchard.Recovery.LocalExec.primitives
  }

/-- Fix every primitive interpreted by the selected modern executor.
`residual` is inherited for any primitive family not selected; it cannot
replace an original Sapling, Action, transparent, header, tree or recovery
equation at a reached scope. -/
def concreteMeaning (keys : SaplingGroth16.Keys) (residual : Meaning) : Meaning :=
  ActionLocal.meaning LocalDecision.check (some keys) (concreteNonShielded residual)

theorem concreteMeaning.operations (keys : SaplingGroth16.Keys) (residual : Meaning) :
    NU8SourceOperating.ConcreteMeanings (concreteMeaning keys residual) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem concreteMeaning.pq (keys : SaplingGroth16.Keys) (residual : Meaning) (build : PQ.Build) :
    let m := concreteMeaning keys residual
    PQ.Refines m.transparent.pq build m.transparent.bonsai m.sha :=
  ⟨PQ.Bonsai.verify_iff _,fun _ => rfl⟩

theorem concreteMeaning.action {keys residual j} (encoding : NU8SourceAction.JobEncoding j)
    (valid : NU8SourceAction.SourceValid j) : NU8SourceAction.ValidAt (concreteMeaning keys residual) j :=
  NU8SourceAction.ValidAt.concrete _ _ encoding valid

theorem concreteMeaning.sapling (keys : SaplingGroth16.Keys) (residual : Meaning) :
    NU8SourceSapling.Compatible (concreteMeaning keys residual) keys :=
  NU8SourceSapling.Compatible.concrete keys
    (ActionLocal.meaning LocalDecision.check none (concreteNonShielded residual))

/-- The selected shielded predicate says which original circuit/signature
equations and byte representations hold, separately for the two pools.
The concrete interpretation and correspondence are not individual fields
that a caller has to re-establish for each occurrence. -/
structure ConcreteShieldedSource (keys : SaplingGroth16.Keys) (plan : MixedShielded.Plan) : Prop where
  sapling : ∀ (i : Nat) j, (MixedShielded.jobs plan)[i]? = some j → j.pool = .sapling →
    NU8SourceSapling.SelectedSource j ∧
      ∃ key calls, SourceArguments.Layout j key calls ∧ ∀ c ∈ calls, NU8SourceSapling.CallEquation keys c
  action : ∀ (i : Nat) j, (MixedShielded.jobs plan)[i]? = some j → LocalActionCheck.covers j = true →
    NU8SourceAction.JobEncoding j ∧ NU8SourceAction.SourceValid j

theorem ConcreteShieldedSource.source {p} {profile : LocalProfile p LocalDecision.check} {plan}
    (proofs : ConcreteShieldedSource profile.keys plan) (residual : Meaning) :
    ShieldedSource (concreteMeaning profile.keys residual) profile (ActionRules.concrete _) plan := by
  constructor
  · intro i j job pool
    obtain ⟨selected,equations⟩ := proofs.sapling i j job pool
    exact ⟨selected,concreteMeaning.sapling profile.keys residual,equations⟩
  · intro i j job covered
    obtain ⟨encoding,valid⟩ := proofs.action i j job covered
    exact concreteMeaning.action encoding valid

/-- Source candidate for the dedicated local executable. The Action and
Sapling witnesses are the two independent source predicates, checked on the
same derived mixed schedule and on the same provider identities. -/
abbrev ConcreteCandidate (m : Meaning) {p : NU8Acceptance.Providers}
    (profile : LocalProfile p LocalDecision.check) (parent : State) (generation : Nat)
    (raw : Zcash.Chain.Historical.Branch.Input) (i : SourceHistory.Input) : Prop :=
  SourceCandidate m profile (ActionRules.concrete m) parent generation raw i

theorem ConcreteCandidate.ofSourceRows {p parent generation raw i rows residual}
    {profile : LocalProfile p LocalDecision.check}
    (domain : SupportedSource (concreteMeaning profile.keys residual) parent generation raw i)
    (time : Header.Eligible (scope parent generation raw) i.block)
    (transparent : SourceReplies.TransparentSource (concreteMeaning profile.keys residual).transparent
      ((i.retained parent).view (scope parent generation raw)) p.scripts.pq.identity)
    (recovery : RecoverySource (concreteMeaning profile.keys residual)
      ((i.retained parent).view (scope parent generation raw)))
    (schedule : AuthorizationProgress.ShieldedPreparation.Planned
      ((i.retained parent).view (scope parent generation raw))
      ⟨(i.retained parent).view (scope parent generation raw), rows⟩)
    (shielded : ConcreteShieldedSource profile.keys ⟨(i.retained parent).view (scope parent generation raw), rows⟩) :
    ConcreteCandidate (concreteMeaning profile.keys residual) profile parent generation raw i :=
  SourceCandidate.ofSourceRows domain time transparent recovery schedule (shielded.source residual)

end Zcash.Runtime.NU8SourceSupply
