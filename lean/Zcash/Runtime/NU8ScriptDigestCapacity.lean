module

import all Init.System.ST
import all Zcash.Transaction.Digest.V5.StagedProofs
import all Zcash.Runtime.Historical.ScriptBackend
public import Zcash.Experimental.NU8.Resources.OldDigest
public import Zcash.Runtime.NU8OldScript
public import Zcash.Validation.Historical.ConcreteBlakeProofs

@[expose] public section

namespace Zcash.Runtime.NU8ScriptDigestCapacity

open Zcash.Encoding.Fields (varBytesVectorWidth varBytesWidth varBytesVector_size)
open Zcash.Experimental.NU8.Acceptance
open Zcash.Experimental.NU8.Resources.OldDigest
open Zcash.Pools.Transparent.Script
open Zcash.Primitives.Blake2b256
open Zcash.Runtime.Historical
open Zcash.Transaction.Digest.V5 Zcash.Transaction.Digest.V5.Staged
open Zcash.Validation.Historical

/-- Each resolved outer script contributes its own canonical CompactSize
prefix and all of its bytes. In particular this is not bounded by the current
unlocking script, nor does the VM's executed-program limit cap this vector. -/
theorem previous_script_widths (j : OldScript.Job) (tag : Int) :
    let previous := (V5SignatureDigest.signingContext (.transparent j.input tag) j.previous).previousOutputs
    let extent := varBytesVectorWidth j.previous (·.scriptPubKey)
    (Zcash.Transaction.SignatureDigest.V5.scriptPubKeysMessage previous).size = extent ∧
      (Zcash.Transaction.SignatureDigest.V6.scriptPubKeysMessage previous).size = extent := by
  have projected (outputs : List Output) (initial : Nat) :
      ((V5SignatureDigest.spentOutputs outputs).foldl
        (fun n o => n + varBytesWidth o.scriptPubKey.size) initial) =
      outputs.foldl (fun n o => n + varBytesWidth o.scriptPubKey.size) initial := by
    induction outputs generalizing initial with
    | nil => rfl
    | cons o rest ih =>
      simpa only [V5SignatureDigest.spentOutputs, List.map_cons, List.foldl_cons, V5SignatureDigest.spentOutput]
        using ih (initial + varBytesWidth o.scriptPubKey.size)
  constructor <;> simp only [Zcash.Transaction.SignatureDigest.V5.scriptPubKeysMessage,
    Zcash.Transaction.SignatureDigest.V6.scriptPubKeysMessage, varBytesVector_size, varBytesVectorWidth,
    V5SignatureDigest.signingContext, projected]

/-- All four historical formats use the same staged signing producer in the
selected startup route. ZIP-143/243 uses typed local replies without a wire
batch limit; the pre-Overwinter case still requests its exact double-SHA
preimage as a separate Script primitive. -/
theorem historical_local_plan (job occurrence input ordinal : Nat) (tx : ScriptDigest.TxView)
    (previous : List Output) (trial : VM.Trial) :
    ScriptDigest.messageM (m := Id) ConcreteBlake.exchange job occurrence tx previous input ordinal trial =
      ScriptDigest.message Model.hash tx previous input trial := by
  cases plan : ScriptDigest.plan tx previous input trial with
  | error e => simp [ScriptDigest.messageM, ScriptDigest.message, plan, bind, Except.bind, pure, Except.pure]
  | ok selected =>
    cases selected with
    | sprout bytes =>
      simp [ScriptDigest.messageM, ScriptDigest.message, plan, bind, Except.bind, pure, Except.pure]
    | zip view ctx =>
      simp [ScriptDigest.messageM, ScriptDigest.message, plan, bind, Except.bind, pure, Except.pure,
        Zcash.Transaction.SignatureDigest.ScriptZip.digestM_eq Model.hash ConcreteBlake.exchange ConcreteBlake.exchange_truth]
      cases Zcash.Transaction.SignatureDigest.ScriptZip.digest Model.hash view ctx <;> rfl
    | modern node =>
      rw [ScriptDigest.messageM_modern_complete Model.hash ConcreteBlake.exchange ConcreteBlake.exchange_truth
        job occurrence tx previous input ordinal trial plan]
      simp [ScriptDigest.message, plan, bind, Except.bind, pure, Except.pure]

/-- The historical prefix's selected digest demand, including the actual
pre-ZIP SHA preimage when present, is obtained from the independently reached
trial on the resolved previous-output vector. -/
theorem historical_trial {prim tx previous input trial digest} (wire : tx.Wire)
    (source : ScriptDigest.DigestSpec Model.hash prim tx previous input trial digest)
    (job occurrence ordinal : Nat) :
    ∃ demand, ScriptDigest.messageM (m := Id) ConcreteBlake.exchange job occurrence tx previous input ordinal trial =
      .ok demand ∧ demand.value prim = digest := by
  rw [historical_local_plan]
  exact (ScriptDigest.message_iff wire).mpr source

/-- The selected workspace is computed before a frontier is assembled. Both
already computed children and newly returned digests have the same width. -/
theorem frontier_size {work : Work} {limit : Nat} (fits : work.Fits limit) (scope : Scope)
    {request : Batch.Request} (member : request ∈ (work.layer scope).requests) :
    request.input.size ≤ limit := by
  obtain ⟨_, _, _, _, _, adequate⟩ := layer_correct Model.hash scope limit work
  exact (adequate fits).1 request.input (List.mem_map_of_mem member)

/-- The local service does not serialize, count, or narrow requests. In
particular a frontier's actual input, not a 16 MiB surrogate, is hashed. -/
private theorem local_run (scope : Scope) (limit fuel : Nat) (work : Work) :
    runWorkM ScriptBackend.Backend.localBlake scope limit fuel work =
      pure (runWorkM (m := Id) ConcreteBlake.exchange scope limit fuel work) := by
  induction fuel generalizing work with
  | zero => cases work <;> rfl
  | succ fuel ih =>
    cases work with
    | done => rfl
    | hash stage person leading children suffix =>
      rw [runWorkM, runWorkM]
      dsimp only
      cases Batch.planWithin ((Work.hash stage person leading children suffix).layer scope).requests limit with
      | error => rfl
      | ok requests =>
        cases requests with
        | nil => rfl
        | cons h t =>
          let layer := (Work.hash stage person leading children suffix).layer scope
          change (match Batch.check (h :: t) (ConcreteBlake.exchange (h :: t)) with
            | .error error => pure (Except.error (.batch error) : Except Error RawDigest)
            | .ok digests => match layer.fill digests with
              | some (remaining, []) => runWorkM ScriptBackend.Backend.localBlake scope limit fuel remaining
              | _ => pure (.error .schedule)) = pure
            (match Batch.check (h :: t) (ConcreteBlake.exchange (h :: t)) with
            | .error error => .error (.batch error)
            | .ok digests => match layer.fill digests with
              | some (remaining, []) => runWorkM (m := Id) ConcreteBlake.exchange scope limit fuel remaining
              | _ => .error .schedule)
          cases Batch.check (h :: t) (ConcreteBlake.exchange (h :: t)) with
          | error => rfl
          | ok digests =>
            dsimp only
            cases filledAt : layer.fill digests with
            | none => simp only [filledAt]
            | some filled =>
              rcases filled with ⟨remaining, rest⟩
              cases rest with
              | nil => simpa only [filledAt] using ih remaining
              | cons => simp only [filledAt]

/-- For either source format that uses ZIP-244, the *actual* local IO arm
answers before any primitive/session availability premise. The plan includes
all resolved previous scripts selected by the original signature tag. -/
theorem local_modern {tx : ScriptDigest.TxView} {previous input trial node}
    (built : ScriptDigest.plan tx previous input trial = .ok (.modern node))
    (job occurrence ordinal : Nat) :
    ScriptDigest.messageM ScriptBackend.Backend.localBlake job occurrence tx previous input ordinal trial =
      pure (.ok (.ready (node.eval Model.hash))) := by
  rw [ScriptDigest.messageM_modern _ _ _ _ _ _ _ _ built]
  unfold runSelectedM
  rw [local_run, runWork_truthful Model.hash ConcreteBlake.exchange ConcreteBlake.exchange_truth
    _ _ _ _ (Nat.le_refl _) ((compile node).fits_of_required _ (Nat.le_refl _)), compile_eval]
  rfl

/-- The retained old job provides its own transaction/coin relation. Its
reached verify supplies semantic digest existence, not delivery success or a
hypothesis that either the preimage or transport fits. -/
theorem old_source_digest {prim j row trial bytes accepted}
    (wire : j.tx.Wire) (source : OldScript.InputSource Model.hash prim j row)
    (event : VM.Event.verify trial bytes accepted ∈ row.events) (job ordinal : Nat) :
    ∃ digest : Digest, digest.val = bytes ∧
      ScriptDigest.messageM ScriptBackend.Backend.localBlake job j.occurrence j.signing j.previous
        j.input ordinal trial = pure (.ok (.ready digest)) := by
  obtain ⟨demand, computed, same⟩ :=
    (ScriptDigest.message_iff (j.signing_wire wire)).mpr (source.2.2.2.2 _ _ _ event)
  cases planned : ScriptDigest.plan j.signing j.previous j.input trial with
  | error e => simp [ScriptDigest.message, planned, bind, Except.bind] at computed
  | ok plan =>
    obtain ⟨node, rfl⟩ := trialPlan_modern j trial planned
    simp [ScriptDigest.message, planned, bind, Except.bind, pure, Except.pure] at computed
    subst demand
    exact ⟨node.eval Model.hash, same, local_modern planned job j.occurrence ordinal⟩

/-- Focused caller use: obtain the exact old worker digest from one planned
input and a reached verification, using the original tied previous outputs. -/
theorem planned_verify {prepared jobs prim j row trial bytes accepted}
    (plan : OldScript.plan prepared = .ok jobs) (member : j ∈ jobs)
    (source : OldScript.InputSource Model.hash prim j row)
    (event : VM.Event.verify trial bytes accepted ∈ row.events) (ordinal : Nat) :
    ∃ digest : Digest, digest.val = bytes ∧
      ScriptDigest.messageM ScriptBackend.Backend.localBlake prepared.request.parameters.job
        j.occurrence j.signing j.previous j.input ordinal trial = pure (.ok (.ready digest)) :=
  old_source_digest ((OldScript.planRows_sound plan).wire j member) source event _ ordinal

end Zcash.Runtime.NU8ScriptDigestCapacity
