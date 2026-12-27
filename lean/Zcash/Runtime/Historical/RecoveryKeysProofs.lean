module

import all Zcash.Runtime.Historical.RecoveryKeys
public import Zcash.Runtime.Historical.RecoveryKeys
public import Zcash.Validation.Historical.RecoveryKeysProofs

namespace Zcash.Runtime.Historical.RecoveryKeys

open Zcash.Validation.Historical Zcash.Validation.Historical.RecoveryKeys
open Zcash.Primitives.Historical

/- The observer can change its log, including on failure, but it never
   returns a provider answer. Relate the entire decision, not just success. -/
private def Keeps {σ α : Type} (logged : StateM σ α) (plain : Id α) : Prop :=
  ∀ s, (logged s).1 = plain

private theorem keepPure {σ α : Type} {x : α} : Keeps (σ := σ) (pure x) (pure x) := fun _ => rfl

private theorem keepBind {σ α β : Type} {a : StateM σ α} {b : Id α}
    {f : α → StateM σ β} {g : α → Id β}
    (first : Keeps a b) (next : ∀ x, Keeps (f x) (g x)) : Keeps (a >>= f) (b >>= g) := by
  intro s
  change (f (a s).1 (a s).2).1 = g b
  rw [first s]
  exact next _ _

variable {σ : Type}

private theorem keepLog {α : Type} {logged : StateM σ α} {plain : Id α}
    {record : StateM σ Unit} (step : Keeps logged plain) :
    Keeps (record >>= fun _ => logged) plain := fun s => step (record s).2

open Zcash.Pools.Sapling.Recovery in
private theorem saplingPlan {α : Type} (p : Plan α) (calls : List Call)
    (log : Operation → ByteArray → Option ByteArray → StateM σ Unit) :
    Keeps (p.replayKeysM log calls) (p.replayKeysM (m := Id) (fun _ _ _ => ()) calls) := by
  induction p generalizing calls with
  | done a => cases calls <;> exact fun _ => rfl
  | failed e => exact fun _ => rfl
  | request op next ih =>
    cases calls with
    | nil => exact fun _ => rfl
    | cons c cs =>
      rw [Plan.replayKeysM, Plan.replayKeysM]
      split
      · cases recoveryAnswer op <;> simp only [pure_bind]
        · split <;> first | exact ih _ _ | exact keepPure
        · apply keepLog
          split <;> first | exact ih _ _ | exact keepPure
      · exact keepPure

open Zcash.Pools.Orchard.Recovery in
private theorem ironwoodPlan {α : Type} (p : Plan α) (calls : List Call)
    (log : Operation → ByteArray → Option ByteArray → StateM σ Unit) :
    Keeps (p.replayKeysM log calls) (p.replayKeysM (m := Id) (fun _ _ _ => ()) calls) := by
  induction p generalizing calls with
  | done a => cases calls <;> exact fun _ => rfl
  | failed e => exact fun _ => rfl
  | request op next ih =>
    cases calls with
    | nil => exact fun _ => rfl
    | cons c cs =>
      rw [Plan.replayKeysM, Plan.replayKeysM]
      split
      · cases keyAnswer op <;> simp only [pure_bind]
        · split <;> first | exact ih _ _ | exact keepPure
        · apply keepLog
          split <;> first | exact ih _ _ | exact keepPure
      · exact keepPure

private theorem saplingRows (log : Observe (StateM σ)) (job v digest i as ts os) :
    Keeps (saplingRowsM log job v digest i as ts os) (saplingRowsM silent job v digest i as ts os) := by
  induction as generalizing i ts os with
  | nil => cases ts <;> cases os <;> exact fun _ => rfl
  | cons a as ih =>
    cases ts <;> cases os <;> try exact fun _ => rfl
    simp only [saplingRowsM]
    split
    · apply keepBind
      · exact saplingPlan _ _ _
      · intro answer
        cases answer <;> repeat' first | exact keepPure | exact ih _ _ _ | split
    · exact keepPure

private theorem ironwoodRows (log : Observe (StateM σ)) (job v digest i as ts os) :
    Keeps (ironwoodRowsM log job v digest i as ts os) (ironwoodRowsM silent job v digest i as ts os) := by
  induction as generalizing i ts os with
  | nil => cases ts <;> cases os <;> exact fun _ => rfl
  | cons a as ih =>
    cases ts <;> cases os <;> try exact fun _ => rfl
    simp only [ironwoodRowsM]
    split
    · apply keepBind
      · exact ironwoodPlan _ _ _
      · intro answer
        cases answer <;> repeat' first | exact keepPure | exact ih _ _ _ | split
    · exact keepPure

private theorem saplingGate (log : Observe (StateM σ)) (scope receipts) :
    Keeps (checkSaplingM log scope receipts) (checkSaplingM silent scope receipts) := by
  simp only [checkSaplingM]
  repeat' first | exact keepPure | exact saplingRows _ _ _ _ _ _ _ _ | split

private theorem ironwoodGate (log : Observe (StateM σ)) (scope receipts) :
    Keeps (checkIronwoodM log scope receipts) (checkIronwoodM silent scope receipts) := by
  simp only [checkIronwoodM]
  repeat' first | exact keepPure | exact ironwoodRows _ _ _ _ _ _ _ _ | split

/-- The stateful decision is independent of every log update. In particular
    an owned refusal cannot become permission to use a native answer. -/
public theorem checkM_decision (log : Observe (StateM σ)) (scope receipts) (s : σ) :
    (checkM log scope receipts s).1 = check scope receipts := by
  suffices same : Keeps (checkM log scope receipts) (checkM silent scope receipts) from same s
  unfold checkM
  split
  · apply keepBind (saplingGate _ _ _)
    intro answer
    cases answer with
    | error => exact keepPure
    | ok => exact keepBind (ironwoodGate _ _ _) (fun _ => keepPure)
  · exact keepPure

/-- The concrete observer passed by both historical workers returns exactly
    the check used by the pure, staged and retained-edge consumers. -/
public theorem recover_eq_check (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) :
    (recover scope receipts).1 = check scope receipts := by
  unfold recover StateT.run
  exact checkM_decision _ _ _ _

end Zcash.Runtime.Historical.RecoveryKeys
