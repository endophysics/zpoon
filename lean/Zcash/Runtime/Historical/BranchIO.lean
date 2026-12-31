module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Runtime.Historical.BranchRuntime
public import Zcash.Runtime.Historical.BranchRuntime

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical

/-- The actual IO computation returned this value. This does not assert
provider availability or termination from a supplied world. -/
def Returned (action : IO α) (value : α) : Prop := ∃ s t, action s = .ok value t

abbrev Returns {failure : Type} (action : ExceptT failure IO α) (value : α) : Prop :=
  Returned action.run (.ok value)

theorem returned_bind {x : IO α} {f : α → IO β} {s b t} (ok : (x >>= f) s = .ok b t) :
    ∃ a w, x s = .ok a w ∧ f a w = .ok b t := by
  change EST.bind x f s = _ at ok
  cases h : x s with
  | error => simp [EST.bind, h] at ok
  | ok a w => exact ⟨a, w, rfl, by simpa only [EST.bind, h] using ok⟩

/-- Both returned values came from one sequential IO execution. -/
theorem returned_then {first : IO α} {next : α → IO β} {a b}
    (ran : Returned (do let x ← first; let y ← next x; pure (x,y)) (a,b)) :
    Returned first a ∧ Returned (next a) b := by
  obtain ⟨s,t,ran⟩ := ran
  obtain ⟨x,u,entered,ran⟩ := returned_bind ran
  obtain ⟨y,v,continued,done⟩ := returned_bind ran
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (EST.Out.ok.inj done).1
  exact ⟨⟨s,u,entered⟩,⟨u,v,continued⟩⟩

theorem transport_bind {failure : Type} {x : ExceptT failure IO α} {f : α → ExceptT failure IO β} {b}
    (r : Returns (x >>= f) b) : ∃ a, Returns x a ∧ Returns (f a) b := by
  obtain ⟨s,t,r⟩ := r
  obtain ⟨a,w,first,rest⟩ := returned_bind (x := x.run) r
  cases a with
  | error => cases rest
  | ok a => exact ⟨a,⟨s,w,first⟩,⟨w,t,rest⟩⟩

theorem pure_returns {failure : Type} {a b : α} : Returns (failure := failure) (pure a) b → a = b := by
  rintro ⟨_,_,r⟩
  exact Except.ok.inj (EST.Out.ok.inj r).1

/-- A backend decorator must use the selected checker, not replace the
authorizer with supplied positive proof receipts. -/
def JoinSplitProofAuthorizer (p : Providers) (backend : Backend Transport) : Prop :=
  ∀ scope receipts e, Returns (backend.authorize scope receipts) e →
    ∀ result, Returns (e.inspect (.ok result)) () →
      p.sproutGroth16.mode ≠ .native ∧ JoinSplitPlan.Groth16Verified scope

theorem withSproutGroth16_returned {p base scope supplied calls}
    (selected : p.sproutGroth16.mode ≠ .native)
    (ran : Returns ((withSproutGroth16 p base).authorize scope supplied) calls) :
    ∃ rows original,
      p.sproutGroth16.normalize scope
        (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope)))
        supplied = .ok rows ∧ Returns (base.authorize scope rows) original ∧
      calls = sealSproutProofSchedule rows original := by
  simp only [withSproutGroth16, selected, ↓reduceIte] at ran
  obtain ⟨rows, made, issued⟩ := transport_bind ran
  obtain ⟨original, authorized, sealed⟩ := transport_bind issued
  obtain ⟨s,t,made⟩ := made
  have mapped := (EST.Out.ok.inj made).1
  change (p.sproutGroth16.normalize scope _ supplied).mapError _ = .ok rows at mapped
  refine ⟨rows, original, ?_, authorized, (pure_returns sealed).symm⟩
  cases normalized : p.sproutGroth16.normalize scope
      (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope))) supplied with
  | error err => simp [normalized, Except.mapError] at mapped
  | ok checked => simpa [normalized, Except.mapError] using mapped

theorem withSproutGroth16_authorizer {p base} (selected : p.sproutGroth16.mode ≠ .native) :
    JoinSplitProofAuthorizer p (withSproutGroth16 p base) := by
  intro scope receipts e ran result inspected
  obtain ⟨rows, original, checked, _, same⟩ := withSproutGroth16_returned selected ran
  have positive : rows.all (·.ok) = true := by
    by_cases valid : rows.all (·.ok) = true
    · exact valid
    · simp only [same, sealSproutProofSchedule, valid, ↓reduceIte] at inspected
      obtain ⟨_, _, impossible⟩ := inspected
      cases impossible
  exact ⟨selected, JoinSplitPlan.Groth16Route.normalize_verified selected checked positive⟩

theorem backend_sproutAuthorizer {p base} (selected : p.sproutGroth16.mode ≠ .native)
    (ran : Returned (backend p) base) : JoinSplitProofAuthorizer p base := by
  obtain ⟨s,t,ran⟩ := ran
  unfold backend at ran
  obtain ⟨core,_,_,ran⟩ := returned_bind (x := backendCore p) ran
  have same : withSproutGroth16 p core = base := (EST.Out.ok.inj ran).1
  exact same ▸ withSproutGroth16_authorizer selected

theorem withEquihash_authorize_returned {base scope rows calls}
    (ran : Returns ((withEquihash base).authorize scope rows) calls) :
    Returns (base.authorize scope rows) calls := by
  cases gate : ConcreteEquihash.checkCandidate scope rows with
  | error e =>
    simp only [withEquihash, gate] at ran
    obtain ⟨_,_,bad⟩ := ran
    cases bad
  | ok unit =>
    cases unit
    simpa only [withEquihash, gate] using ran

theorem withEquihash_sproutAuthorizer {p base} (owned : JoinSplitProofAuthorizer p base) :
    JoinSplitProofAuthorizer p (withEquihash base) :=
  fun scope rows calls ran => owned scope rows calls (withEquihash_authorize_returned ran)

open JoinSplitPlan (Ed25519Deployment Ed25519Adapter signatureRevision)

/-- Only independently checked signature rows are asserted here. No
successful receipt of another job, including a Sprout proof, has to be
interpreted by a signature authority. -/
def JoinSplitSignatureAuthorizer (deployment : Ed25519Deployment) (backend : Backend Transport) : Prop :=
  ∀ scope receipts e, Returns (backend.authorize scope receipts) e →
    ∀ row ∈ e.receipts, ∀ observation, row.sproutSignature = some observation →
      deployment.supports scope.prepared.era = true ∧
        (deployment.adapter scope.prepared.era).Valid Zcash.Pools.Sprout.Statement.Ed25519.concreteSha512
          ⟨signatureRevision scope.prepared.era, observation.publicKey, observation.signature, observation.sighash⟩

private theorem backendCore_signatureAuthorizer {p base mode}
    (selected : p.joinSplitSignatures = some mode) (issued : Returned (backendCore p) base) :
    JoinSplitSignatureAuthorizer mode.deployment base := by
  obtain ⟨_, _, issued⟩ := issued
  unfold backendCore at issued
  obtain ⟨_, _, _, continuation⟩ := returned_bind issued
  obtain ⟨_, _, _, returned⟩ := returned_bind continuation
  cases (EST.Out.ok.inj returned).1
  intro scope supplied calls returned row member observation seen
  obtain ⟨result, _, returned⟩ := transport_bind returned
  cases pure_returns returned
  obtain ⟨rows, made, enriched⟩ := result.property mode selected
  obtain ⟨original, listed, observed⟩ := enriched.signature member seen
  let jobs := externalJobs p.state (p.receiptMode.jobs scope)
  have normalized : JoinSplitPlan.normalizeSignatures Ed25519Adapter.verify mode scope.prepared
      scope.commitments.projection supplied jobs = .ok rows := by
    change (JoinSplitPlan.normalizeSignatures Ed25519Adapter.verify mode scope.prepared
      scope.commitments.projection supplied jobs).mapError _ = .ok rows at made
    cases checked : JoinSplitPlan.normalizeSignatures Ed25519Adapter.verify mode scope.prepared
        scope.commitments.projection supplied jobs with
    | error err => simp [checked, Except.mapError] at made
    | ok output => simpa [checked, Except.mapError] using made
  have verified := JoinSplitPlan.normalizeSignatures_verified normalized listed observed
  exact ⟨verified.1, (Ed25519Adapter.verify_eq_true_iff _ _).mp verified.2⟩

/-- The actual issued backend runs the configured Ed25519 gate, and Script
may only attach its own transcript to those already checked receipts. -/
theorem backend_signatureAuthorizer {p base mode}
    (selected : p.joinSplitSignatures = some mode)
    (issued : Returned (backend p) base) :
    JoinSplitSignatureAuthorizer mode.deployment base := by
  obtain ⟨s,t,issued⟩ := issued
  unfold backend at issued
  obtain ⟨core,u,concrete,returned⟩ := returned_bind (x := backendCore p) issued
  cases (EST.Out.ok.inj returned).1
  have owned := backendCore_signatureAuthorizer selected ⟨s,u,concrete⟩
  by_cases proof : p.sproutGroth16.mode = .native
  · simpa only [withSproutGroth16, proof, ↓reduceIte] using owned
  · intro scope supplied calls returned row member observation seen
    obtain ⟨rows, original, _, authorized, same⟩ := withSproutGroth16_returned proof returned
    have receipts : calls.receipts = original.receipts := by
      rw [same]
      unfold sealSproutProofSchedule
      split <;> rfl
    exact owned scope rows original authorized row (receipts ▸ member) observation seen

theorem withEquihash_signatureAuthorizer {deployment base} (owned : JoinSplitSignatureAuthorizer deployment base) :
    JoinSplitSignatureAuthorizer deployment (withEquihash base) :=
  fun scope rows calls ran => owned scope rows calls (withEquihash_authorize_returned ran)

/-- The live attempt obtained its backend from the configured provider and
ran the selected validator with the realized backend. In particular neither
a caught IO exception nor an exhausted budget can produce a checked child. -/
theorem attemptWith_selectedLocal_returned {p limit realize c x ok}
    (selected : (p.actionMode != .native || p.localSapling.isSome) = true)
    (ran : Returned (attemptWith p limit realize c x) (.ok ok)) :
    ∃ original, Returned (backend p) original ∧
      Returns (validateLocalProofsM p.checkAction p.actionMode p.localSapling
        (realize original) p.script p.localSprout c x) (.ok ok) := by
  obtain ⟨s,t,ran⟩ := ran
  unfold attemptWith at ran
  by_cases blocked : c.generation ≥ limit
  · simp only [blocked, ↓reduceIte] at ran
    cases ran
  · simp only [blocked, ↓reduceIte] at ran
    obtain ⟨ret,_,ran,done⟩ := returned_bind ran
    have eq : ret = .error (.ok ok) ∨ ret = .ok (.ok ok) := by
      cases ret <;> cases (EST.Out.ok.inj done).1 <;> simp
    change EST.tryCatch _ _ s = _ at ran
    unfold EST.tryCatch at ran
    split at ran
    · rename_i result w entered
      cases ran
      obtain ⟨b,u,host,after⟩ := returned_bind entered
      simp only [selected, ↓reduceIte] at after
      obtain ⟨out,v,validate,done⟩ := returned_bind after
      cases out with
      | error => cases (EST.Out.ok.inj done).1; simp at eq
      | ok result =>
        cases result with
        | error => cases (EST.Out.ok.inj done).1; simp at eq
        | ok accepted =>
          have same : .error (.ok accepted) = ret := by
            dsimp only at done
            repeat' first
              | exact (EST.Out.ok.inj done).1
              | (obtain ⟨⟨⟩,_,_,last⟩ := returned_bind done; exact (EST.Out.ok.inj last).1)
              | split at done
          rcases eq with eq | eq
          · have owned := Except.ok.inj (Except.error.inj (same.trans eq))
            cases owned
            exact ⟨b,⟨s,u,host⟩,⟨u,v,validate⟩⟩
          · cases same.trans eq
    · obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      cases (EST.Out.ok.inj ran).1
      simp at eq

theorem attemptWith_local_returned {p limit realize c x ok} (localMode : p.actionMode ≠ .native)
    (ran : Returned (attemptWith p limit realize c x) (.ok ok)) :
    ∃ original, Returned (backend p) original ∧
      Returns (validateLocalProofsM p.checkAction p.actionMode p.localSapling
        (realize original) p.script p.localSprout c x) (.ok ok) :=
  attemptWith_selectedLocal_returned (by
    cases mode : p.actionMode with
    | native => exact False.elim (localMode mode)
    | localOnly | fullLocal | compare => rfl) ran

/-- Read the original preparation, the authorizer's actual exchange bundle,
the selected finisher and its successful postflight from the same return.
Both attached inventories are carried by the returned `Checked` value. -/
theorem validateLocalProofsM_returned {b check mode keys script localSprout c x} {ok : Checked c x}
    (ran : Returns (validateLocalProofsM check mode keys b script localSprout c x) (.ok ok)) :
    ∃ (scope : MixedBlockValidation.Prepared) (e : Exchanges Transport)
      (sprout : Option (MixedBlockValidation.SproutReady scope)) (token : Ironwood.Preauthorized check mode scope)
      (out : Ironwood.Finished check),
      Returns (prepareM b c x.source) (.ok scope) ∧
      (if localSprout then some <$> MixedBlockValidation.prepareSprout scope else .ok none) = .ok sprout ∧
      Ironwood.preauthorize check mode scope = .ok token ∧
      Returns (b.authorize scope x.receipts) e ∧ script.check e.receipts = true ∧
      Returns (Ironwood.finishLocalProofsM check mode keys e.blake e.history e.note e.sapling
        b.job e.noteJob scope e.receipts sprout) (.ok out) ∧
      Returns (e.inspect (.ok out.result)) () ∧
      ∃ same : out.result = ok.result,
        ok.localAuthorization = same ▸ out.sapling ∧
        ok.localAction = same ▸ out.action.map (⟨check, ·⟩) := by
  unfold validateLocalProofsM at ran
  obtain ⟨prep,ready,ran⟩ := transport_bind ran
  cases prep with
  | error => cases pure_returns ran
  | ok scope =>
    dsimp only at ran
    split at ran
    · cases pure_returns ran
    · rename_i sprout sprouted
      split at ran
      · cases pure_returns ran
      · rename_i token preauthorized
        obtain ⟨e,auth,ran⟩ := transport_bind ran
        by_cases gate : script.check e.receipts = true
        · simp only [gate, ↓reduceIte] at ran
          obtain ⟨result,finished,ran⟩ := transport_bind ran
          cases result with
          | error err =>
            cases err with
            | sapling | action => cases pure_returns ran
            | validation =>
              obtain ⟨⟨⟩,_,ran⟩ := transport_bind ran
              cases pure_returns ran
          | ok out =>
            obtain ⟨⟨⟩,inspected,ran⟩ := transport_bind ran
            cases Except.ok.inj (pure_returns ran)
            rw [Ironwood.finishPreauthorizedM_eq token] at finished
            exact ⟨scope,e,sprout,token,out,ready,sprouted,preauthorized,auth,gate,finished,inspected,rfl,rfl,rfl⟩
        · simp only [gate] at ran
          cases pure_returns ran

end Zcash.Runtime.Historical.BranchProbe
