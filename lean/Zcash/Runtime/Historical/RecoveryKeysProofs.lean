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
    (log : Operation → ByteArray → Option ByteArray → StateM σ Unit) (more : Answers) :
    Keeps (p.replayKeysM log calls more) (p.replayKeysM (m := Id) (fun _ _ _ => ()) calls more) := by
  induction p generalizing calls with
  | done a => cases calls <;> exact fun _ => rfl
  | failed e => exact fun _ => rfl
  | request op next ih =>
    cases calls with
    | nil => exact fun _ => rfl
    | cons c cs =>
      rw [Plan.replayKeysM, Plan.replayKeysM]
      split
      · cases selectedAnswer more op <;> simp only [pure_bind]
        · split <;> first | exact ih _ _ | exact keepPure
        · apply keepLog
          split <;> first | exact ih _ _ | exact keepPure
      · exact keepPure

open Zcash.Pools.Orchard.Recovery in
private theorem ironwoodPlan {α : Type} (p : Plan α) (calls : List Call)
    (log : Operation → ByteArray → Option ByteArray → StateM σ Unit) (more : Answers) :
    Keeps (p.replayKeysM log calls more) (p.replayKeysM (m := Id) (fun _ _ _ => ()) calls more) := by
  induction p generalizing calls with
  | done a => cases calls <;> exact fun _ => rfl
  | failed e => exact fun _ => rfl
  | request op next ih =>
    cases calls with
    | nil => exact fun _ => rfl
    | cons c cs =>
      rw [Plan.replayKeysM, Plan.replayKeysM]
      split
      · cases selectedAnswer more op <;> simp only [pure_bind]
        · split <;> first | exact ih _ _ | exact keepPure
        · apply keepLog
          split <;> first | exact ih _ _ | exact keepPure
      · exact keepPure

private theorem saplingRows (log : Observe (StateM σ)) (job v digest i as ts os more) :
    Keeps (saplingRowsM log job v digest i as ts os more) (saplingRowsM silent job v digest i as ts os more) := by
  induction as generalizing i ts os with
  | nil => cases ts <;> cases os <;> exact fun _ => rfl
  | cons a as ih =>
    cases ts <;> cases os <;> try exact fun _ => rfl
    simp only [saplingRowsM]
    split
    · apply keepBind
      · exact saplingPlan _ _ _ _
      · intro answer
        cases answer <;> repeat' first | exact keepPure | exact ih _ _ _ | split
    · exact keepPure

private theorem ironwoodRows (log : Observe (StateM σ)) (job v digest i as ts os more) :
    Keeps (ironwoodRowsM log job v digest i as ts os more) (ironwoodRowsM silent job v digest i as ts os more) := by
  induction as generalizing i ts os with
  | nil => cases ts <;> cases os <;> exact fun _ => rfl
  | cons a as ih =>
    cases ts <;> cases os <;> try exact fun _ => rfl
    simp only [ironwoodRowsM]
    split
    · apply keepBind
      · exact ironwoodPlan _ _ _ _
      · intro answer
        cases answer <;> repeat' first | exact keepPure | exact ih _ _ _ | split
    · exact keepPure

private theorem saplingGate (log : Observe (StateM σ)) (scope receipts profile mode) :
    Keeps (checkSaplingM log scope receipts profile mode) (checkSaplingM silent scope receipts profile mode) := by
  simp only [checkSaplingM]
  repeat' first | exact keepPure | exact saplingRows _ _ _ _ _ _ _ _ _ | split

private theorem ironwoodGate (log : Observe (StateM σ)) (scope receipts profile mode) :
    Keeps (checkIronwoodM log scope receipts profile mode) (checkIronwoodM silent scope receipts profile mode) := by
  simp only [checkIronwoodM]
  repeat' first | exact keepPure | exact ironwoodRows _ _ _ _ _ _ _ _ _ | split

/-- The stateful decision is independent of every log update. In particular
    an owned refusal cannot become permission to use a native answer. -/
public theorem checkM_decision (log : Observe (StateM σ)) (scope receipts) (s : σ) (profile : Profile := {})
    (mode : MixedBlockValidation.ReceiptMode := .native) :
    (checkM log scope receipts profile mode s).1 = check scope receipts profile mode := by
  suffices same : Keeps (checkM log scope receipts profile mode) (checkM silent scope receipts profile mode) from same s
  simp only [checkM]
  split
  · apply keepBind (saplingGate _ _ _ _ _)
    intro answer
    cases answer with
    | error => exact keepPure
    | ok => exact keepBind (ironwoodGate _ _ _ _ _) (fun _ => keepPure)
  · exact keepPure

/-- The concrete observer passed by both historical workers returns exactly
    the check used by the pure, staged and retained-edge consumers. -/
public theorem recover_eq_check (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) (profile : Profile := {})
    (mode : MixedBlockValidation.ReceiptMode := .native) :
    (recover scope receipts profile mode).1 = check scope receipts profile mode := by
  unfold recover StateT.run
  exact checkM_decision _ _ _ _ profile mode

end Zcash.Runtime.Historical.RecoveryKeys
