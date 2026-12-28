module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.Historical.ScriptBackend
import all Zcash.Runtime.Historical.ScriptTrace
public import Zcash.Runtime.Historical.ScriptTrace
public import Zcash.Validation.Historical.ScriptLocalProofs

@[expose] public section

namespace Zcash.Runtime.Historical.ScriptTrace

open Zcash.Validation.Historical Zcash.Pools.Transparent.Script Zcash.Primitives.Historical
open ScriptLocal (combined primitives)

/-- Actual IO success; no assumption about liveness, provider availability,
or the state of a child's pipes. -/
def Returned (x : IO α) (a : α) : Prop := ∃ s t, x s = .ok a t

private theorem bind_ok {x : IO α} {f : α → IO β} {s b t} (ok : (x >>= f) s = .ok b t) :
    ∃ a w, x s = .ok a w ∧ f a w = .ok b t := by
  change EST.bind x f s = _ at ok
  cases h : x s with
  | error => simp [EST.bind,h] at ok
  | ok a w => exact ⟨a,w,rfl,by simpa only [EST.bind,h] using ok⟩

private theorem local_hash {backend : ScriptBackend.Backend} {ctx site a input s reply t}
    (ok : ScriptBackend.ownedFor backend combined ctx (.hash site a input .empty) s = .ok reply t) :
    reply = .hash site a input (ScriptHashes.hash a input).val := by
  unfold ScriptBackend.ownedFor at ok
  obtain ⟨⟨⟩,_,_,ok⟩ := bind_ok ok
  exact (EST.Out.ok.inj ok).1.symm

private theorem local_verify {backend : ScriptBackend.Backend} {ctx trial digest s reply t}
    (ok : ScriptBackend.ownedFor backend combined ctx (.verify trial digest false) s = .ok reply t) :
    reply = .verify trial digest (ScriptEcdsa.verify trial.candidate.key trial.der digest) := by
  unfold ScriptBackend.ownedFor at ok
  obtain ⟨⟨⟩,_,_,ok⟩ := bind_ok ok
  exact (EST.Out.ok.inj ok).1.symm

variable {backend : ScriptBackend.Backend} {batches : Batches} {signing : IO.Ref (Array VM.Event)}
  {job txIndex input : Nat} {tx : ScriptDigest.TxView} {previous : List Output} {identity : Lean.Json}
  {concrete localSha : Bool} {retained : Option (IO.Ref (Array VM.Event))}

/-- Association at the callback actually used by `attach`. The optional
HASH160 log cannot answer the request or select another continuation. -/
theorem answer_hash {ordinal s site a bytes reply t}
    (ok : answer backend batches signing job txIndex tx previous input identity ordinal
      (.hash site a bytes .empty) concrete localSha retained combined s = .ok reply t) :
    reply = .hash site a bytes (ScriptHashes.hash a bytes).val := by
  simp only [answer, show combined.hash.isSome = true from rfl, ↓reduceIte] at ok
  obtain ⟨r,u,issued,ok⟩ := bind_ok ok
  have actual := local_hash issued
  split at ok
  · split at ok
    · obtain ⟨⟨⟩,_,_,returned⟩ := bind_ok ok
      exact (EST.Out.ok.inj returned).1.symm.trans actual
    · exact (EST.Out.ok.inj ok).1.symm.trans actual
  · exact (EST.Out.ok.inj ok).1.symm.trans actual

/-- The selected message is produced before verification. Both real paths
preserve the trial, including the original site, operand and key indices. -/
theorem answer_verify {ordinal s trial reply t}
    (ok : answer backend batches signing job txIndex tx previous input identity ordinal
      (.verify trial .empty false) concrete localSha retained combined s = .ok reply t) :
    ∃ digest : ByteArray, digest.size = 32 ∧
      reply = .verify trial digest (ScriptEcdsa.verify trial.candidate.key trial.der digest) := by
  simp only [answer, show combined.hash.isSome = true from rfl, show combined.verify.isSome = true from rfl,
    ↓reduceIte] at ok
  obtain ⟨d,u,_,ok⟩ := bind_ok ok
  cases d with
  | error e =>
    cases e with
    | zip err => cases err with
      | batch why => cases why <;> contradiction
      | _ => contradiction
    | schedule err => cases err with
      | batch why => cases why <;> contradiction
      | schedule => contradiction
    | _ => contradiction
  | ok demand =>
    cases demand with
    | ready digest => exact ⟨_,digest.property,local_verify ok⟩
    | sha256d bytes =>
      obtain ⟨hash,v,issued,ok⟩ := bind_ok ok
      rw [local_hash issued] at ok
      obtain ⟨⟨⟩,_,_,returned⟩ := bind_ok ok
      exact ⟨_,(ScriptHashes.hash .hash256 bytes).property,local_verify returned⟩

private theorem drive_tail (plan : VM.Plan Unit) (prior : Array VM.Event) {events result s t}
    (ok : drive (fun ordinal event => answer backend batches signing job txIndex tx previous input identity
      ordinal event concrete localSha retained combined) plan prior s = .ok (events,result) t) :
    ∃ tail, events = prior.toList ++ tail ∧ VM.Runs plan tail result ∧ ∀ e ∈ tail, VM.Meaning primitives e := by
  induction plan generalizing prior s with
  | done r =>
    rw [drive] at ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (EST.Out.ok.inj ok).1
    exact ⟨[],by simp,.done,by simp⟩
  | attempt candidate next ih =>
    rw [drive] at ok
    obtain ⟨tail,eq,path,meaning⟩ := ih _ ok
    exact ⟨.attempt candidate :: tail, by simpa using eq, .attempt path,
      List.forall_mem_cons.mpr ⟨trivial,meaning⟩⟩
  | hash site a bytes next ih =>
    rw [drive] at ok
    obtain ⟨r,u,issued,ok⟩ := bind_ok ok
    rw [answer_hash issued] at ok
    obtain ⟨tail,eq,path,meaning⟩ := ih (ScriptHashes.hash a bytes).val _ ok
    exact ⟨.hash site a bytes (ScriptHashes.hash a bytes).val :: tail, by simpa using eq,
      .hash (ScriptHashes.hash a bytes).property path,
      List.forall_mem_cons.mpr ⟨ScriptHashes.hash_meaning _ _ _ _,meaning⟩⟩
  | verify trial next ih =>
    rw [drive] at ok
    obtain ⟨r,u,issued,ok⟩ := bind_ok ok
    obtain ⟨digest,width,eq⟩ := answer_verify issued
    rw [eq] at ok
    let b := ScriptEcdsa.verify trial.candidate.key trial.der digest
    obtain ⟨tail,same,path,meaning⟩ := ih b _ ok
    exact ⟨.verify trial digest b :: tail, by simpa using same, .verify width path,
      List.forall_mem_cons.mpr ⟨rfl,meaning⟩⟩

/-- Full replay of the actual IO loop, on either VM outcome. In particular
`false` enters `next false`; it neither terminates the driver early nor
licenses a second answer. `ScriptDigest.checkM` separately binds the messages
of this path to the historical transaction and spent coins. -/
theorem drive_replay {plan : VM.Plan Unit} {events result}
    (ran : Returned (drive (fun ordinal event => answer backend batches signing job txIndex tx previous input
      identity ordinal event concrete localSha retained combined) plan) (events,result)) :
    VM.replay plan events = .ok result ∧ ∀ e ∈ events, VM.Meaning primitives e := by
  obtain ⟨_,_,ok⟩ := ran
  obtain ⟨tail,eq,path,meaning⟩ := drive_tail plan #[] ok
  have same : events = tail := by simpa using eq
  rw [same]
  exact ⟨(VM.replay_iff ..).mpr path,meaning⟩

end Zcash.Runtime.Historical.ScriptTrace
