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
    p.sproutGroth16.mode ≠ .native ∧ JoinSplitPlan.Groth16Verified scope

theorem withSproutGroth16_returned {p base scope supplied calls}
    (selected : p.sproutGroth16.mode ≠ .native)
    (ran : Returns ((withSproutGroth16 p base).authorize scope supplied) calls) :
    ∃ rows,
      p.sproutGroth16.normalize scope
        (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope)))
        supplied = .ok rows ∧ Returns (base.authorize scope rows) calls := by
  simp only [withSproutGroth16, selected, ↓reduceIte] at ran
  obtain ⟨rows, made, issued⟩ := transport_bind ran
  obtain ⟨s,t,made⟩ := made
  have mapped := (EST.Out.ok.inj made).1
  change (p.sproutGroth16.normalize scope _ supplied).mapError _ = .ok rows at mapped
  refine ⟨rows, ?_, issued⟩
  cases normalized : p.sproutGroth16.normalize scope
      (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope))) supplied with
  | error err => simp [normalized, Except.mapError] at mapped
  | ok checked => simpa [normalized, Except.mapError] using mapped

theorem withSproutGroth16_authorizer {p base} (selected : p.sproutGroth16.mode ≠ .native) :
    JoinSplitProofAuthorizer p (withSproutGroth16 p base) := by
  intro scope receipts e ran
  obtain ⟨rows, checked, _⟩ := withSproutGroth16_returned selected ran
  exact ⟨selected, JoinSplitPlan.Groth16Route.normalize_verified selected checked⟩

theorem backend_sproutAuthorizer {p base} (selected : p.sproutGroth16.mode ≠ .native)
    (ran : Returned (backend p) base) : JoinSplitProofAuthorizer p base := by
  obtain ⟨s,t,ran⟩ := ran
  unfold backend at ran
  obtain ⟨core,_,_,ran⟩ := returned_bind (x := backendCore p) ran
  have same : withSproutGroth16 p core = base := (EST.Out.ok.inj ran).1
  exact same ▸ withSproutGroth16_authorizer selected

theorem withEquihash_sproutAuthorizer {p base} (owned : JoinSplitProofAuthorizer p base) :
    JoinSplitProofAuthorizer p (withEquihash base) := by
  intro scope rows calls ran
  cases gate : ConcreteEquihash.checkCandidate scope rows with
  | error e =>
    simp only [withEquihash, gate] at ran
    obtain ⟨_,_,bad⟩ := ran
    cases bad
  | ok unit =>
    cases unit
    exact owned scope rows calls (by simpa only [withEquihash, gate] using ran)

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
