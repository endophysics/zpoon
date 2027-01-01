module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.Historical.ScriptBackend
public import Zcash.Runtime.NU8ScriptBackend
public import Zcash.Experimental.NU8.Authorization.LegacyExec

public section

namespace Zcash.Runtime.NU8ScriptBackend

open Zcash.Experimental.NU8.Authorization Zcash.Pools.Transparent.Script
open Zcash.Runtime.Historical Zcash.Validation.Historical

private theorem owned_reply {backend profile context request reply actual s t}
    (selected : profile.answer request = some reply)
    (ran : ScriptBackend.ownedFor backend profile context request s = .ok actual t) :
    actual = reply := by
  unfold ScriptBackend.ownedFor at ran
  change EST.bind _ _ _ = _ at ran
  cases h : ScriptBackend.checkOwned backend profile context request s with
  | error => simp [EST.bind, h] at ran
  | ok u w =>
    cases u
    simp only [EST.bind, h, selected] at ran
    exact (EST.Out.ok.inj ran).1.symm

/-- The selected hash was already computed when the VM received this reply.
The equation includes the original site, operand and algorithm. -/
theorem local_hash {backend hash context site a bytes s reply t}
    (owner : backend.script.hash = some hash)
    (ran : call backend context (.hash site a bytes .empty) s = .ok reply t) :
    reply = .hash site a bytes (hash a bytes).val := by
  apply owned_reply (backend := backend) (profile := backend.script)
    (context := context) (request := .hash site a bytes .empty) (s := s) (t := t)
  · simp [ScriptLocal.Profile.answer, owner]
  · simpa [call, owner] using ran

/-- Negative results have the same direct return equation as positive ones. -/
theorem local_verify {backend verify context trial digest s reply t}
    (owner : backend.script.verify = some verify)
    (ran : call backend context (.verify trial digest false) s = .ok reply t) :
    reply = .verify trial digest (verify trial.candidate.key trial.der digest) := by
  apply owned_reply (backend := backend) (profile := backend.script)
    (context := context) (request := .verify trial digest false) (s := s) (t := t)
  · simp [ScriptLocal.Profile.answer, owner]
  · simpa [call, owner] using ran

/-- Only response shape from operations not owned by Lean. No primitive
correctness or provider availability is assumed by this IO relation. -/
def ResidualAssociation (backend : ScriptBackend.Backend) : Prop :=
  (backend.script.hash = none → ∀ context s a input world answer nextWorld,
    backend.call context (.hash s a input .empty) world = .ok answer nextWorld →
    ∃ output, answer = .hash s a input output ∧ output.size = a.width) ∧
  (backend.script.verify = none → ∀ context trial digest world answer nextWorld,
    backend.call context (.verify trial digest false) world = .ok answer nextWorld →
    ∃ valid, answer = .verify trial digest valid)

/-- Equality of actions, not just of successful answers: failure validation
and a false ECDSA result both stay entirely on the local branch. -/
theorem combined_calls {backend : ScriptBackend.Backend} (selected : backend.script = ScriptLocal.combined) :
    (∀ context site a bytes, call backend context (.hash site a bytes .empty) =
      ScriptBackend.ownedFor backend ScriptLocal.combined context (.hash site a bytes .empty)) ∧
    (∀ context trial digest, call backend context (.verify trial digest false) =
      ScriptBackend.ownedFor backend ScriptLocal.combined context (.verify trial digest false)) := by
  constructor <;> intros <;> simp [call, selected, ScriptLocal.combined, ScriptLocal.hashes,
    ScriptLocal.withHashes, ScriptLocal.withEcdsa]

theorem combined_association {backend : ScriptBackend.Backend} (selected : backend.script = ScriptLocal.combined) :
    ResidualAssociation backend := by
  constructor <;> intro missing <;> simp [selected, ScriptLocal.combined, ScriptLocal.hashes,
    ScriptLocal.withHashes, ScriptLocal.withEcdsa] at missing

theorem hash_reply {backend : ScriptBackend.Backend} (assoc : ResidualAssociation backend)
    {context site a input s reply t}
    (ran : call backend context (.hash site a input .empty) s = .ok reply t) :
    ∃ output, reply = .hash site a input output ∧ output.size = a.width ∧
      Legacy.scriptEventCheck backend.script reply = true := by
  cases h : backend.script.hash with
  | none =>
    obtain ⟨output, rfl, width⟩ := assoc.1 h _ _ _ _ _ _ _ (by simpa [call, h] using ran)
    exact ⟨output, rfl, width, by simp [Legacy.scriptEventCheck, h]⟩
  | some hash =>
    obtain rfl := local_hash h ran
    exact ⟨_, rfl, (hash a input).property, by simp [Legacy.scriptEventCheck, h]⟩

theorem verify_reply {backend : ScriptBackend.Backend} (assoc : ResidualAssociation backend)
    {context trial digest s reply t} (width : digest.size = 32)
    (ran : call backend context (.verify trial digest false) s = .ok reply t) :
    ∃ valid, reply = .verify trial digest valid ∧ Legacy.scriptEventCheck backend.script reply = true := by
  cases h : backend.script.verify with
  | none =>
    obtain ⟨valid, rfl⟩ := assoc.2 h _ _ _ _ _ _ (by simpa [call, h] using ran)
    exact ⟨valid, rfl, by simp [Legacy.scriptEventCheck, h]⟩
  | some verify =>
    obtain rfl := local_verify h ran
    exact ⟨_, rfl, by simp [Legacy.scriptEventCheck, h, width]⟩

end Zcash.Runtime.NU8ScriptBackend
