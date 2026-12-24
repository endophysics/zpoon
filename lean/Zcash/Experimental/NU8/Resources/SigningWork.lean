module

public import Zcash.Experimental.NU8.Resources.Vector
public import Zcash.Experimental.NU8.Resources.PreflightSchedule

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.SigningWork
open Zcash.Transaction.Digest.V7 Zcash.Primitives.Blake2b256

/-- Logical bytes combined at each `.cat`, with both operands counted.
Widths come from the actual interpreted children, including nested hashes. -/
def copies (hash : Interpretation) (scope : Scope) : Message → Nat
  | .bytes _ => 0
  | .cat a b => copies hash scope a + copies hash scope b +
      ((Staged.pureMessage hash scope a).1.size + (Staged.pureMessage hash scope b).1.size)
  | .hash _ _ b => copies hash scope b

theorem copies_eq (hash scope msg) : copies hash scope msg = appendVolume msg := by
  induction msg with
  | bytes => rfl
  | cat a b ha hb => simp [copies,appendVolume,ha,hb]
  | hash _ _ b ih => exact ih

inductive Axis where
  | planBytes | rootAppends | calls | bytes | blocks

abbrev Cost := Axis → Nat
def zero : Cost := fun _ => 0
def add (a b : Cost) : Cost := fun i => a i + b i
def Below (a b : Cost) := ∀ i, a i ≤ b i

def measure (fragments append : Nat) (lengths : List Nat) : Cost
  | .planBytes => fragments
  | .rootAppends => append
  | .calls => Hash.calls lengths
  | .bytes => Hash.bytes lengths
  | .blocks => Hash.blocks lengths

def roots (s : SignPlan) (f : Message → Nat) := f s.amounts.body + f s.scripts.body + f s.pqSpent.body

def cap (s : SignPlan) (plan : Plan) :=
  measure (PreflightSchedule.planFragments ByteArray.size plan)
    (roots s (fun m => cats m * Capacity.space m)) (Hash.signingLengths s)

/-- Root observations cached in the frame are NOT visits by the signing
owner. A failing fit guard still materializes its selected plan literals. -/
def entered (scope : Scope) (cached : Result) (s : SignPlan) (plan : Plan) (ok : Bool) : Cost :=
  let bytes := PreflightSchedule.planFragments ByteArray.size plan
  if ok then
    let log := (Coins.signCached scope cached s).trace.map (·.request.input.size)
    measure bytes (roots s (copies hash scope)) (log.drop cached.trace.length)
  else measure bytes 0 []

theorem entered_bound (scope cached s plan ok) : Below (entered scope cached s plan ok) (cap s plan) := by
  intro i
  cases ok with
  | false => cases i <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
  | true =>
    have tail : (((Coins.signCached scope cached s).trace.map (·.request.input.size)).drop cached.trace.length) =
        Hash.signingLengths s := by
      rw [Hash.signCached_lengths]
      simpa only [List.length_map] using List.drop_left (l₁ := cached.trace.map (·.request.input.size))
        (l₂ := Hash.signingLengths s)
    simp only [entered,↓reduceIte,tail,cap,roots,copies_eq]
    cases i <;> try exact Nat.le_refl _
    exact Nat.add_le_add (Nat.add_le_add (append_bound _) (append_bound _)) (append_bound _)

structure Run (α : Type) where
  result : Except String α
  spent : Cost
  limit : Cost

def stop (r : Except String α) : Run α := ⟨r,zero,zero⟩

/-- Every branch agrees with `Coins.sign`, including a selection failure
before any plan has been formed. Both sides share the selected signing plan. -/
def sign (p : Coins.Parameters) (r : Coins.Resolved) : Run (Option Computed) :=
  match r.frame.body with
  | .old _ => stop (.ok none)
  | .modern view cached =>
    let q := Coins.signingQuery p r
    if Agrees q.branch view.envelope.header.branch then
      match Zcash.Transaction.Digest.V7.select view q.scope.occurrence (Coins.signingCoins r) r.frame.request.selection with
      | .error e => stop (.error (Coins.signingError e))
      | .ok rows =>
        let s := Build.sign (Coins.signingCoins r) rows
        let plan := Build.plan (fields view) (some (Coins.signingCoins r,rows))
        ⟨if Fits plan q.budget then
            .ok (some ⟨q,view,some (Coins.signingCoins r,rows),Coins.signCached q.scope cached s⟩)
          else .error "budget",
          entered q.scope cached s plan (decide (Fits plan q.budget)),cap s plan⟩
    else stop (.error "branch")

theorem sign_result (p r) : (sign p r).result = Coins.sign p r := by
  simp only [sign,Coins.sign,bind,Except.bind,Except.mapError]
  cases r.frame.body with
  | old => rfl
  | modern v cached =>
    dsimp only
    by_cases h : Agrees (Coins.signingQuery p r).branch v.envelope.header.branch
    · simp only [h,↓reduceIte]
      cases Zcash.Transaction.Digest.V7.select v (Coins.signingQuery p r).scope.occurrence
        (Coins.signingCoins r) r.frame.request.selection <;> rfl
    · simp only [h,↓reduceIte]; rfl

theorem sign_bound (p r) : Below (sign p r).spent (sign p r).limit := by
  unfold sign
  split
  · exact fun _ => Nat.le_refl _
  · dsimp only
    split
    · split
      · exact fun _ => Nat.le_refl _
      · exact entered_bound _ _ _ _ _
    · exact fun _ => Nat.le_refl _

def scan (p : Coins.Parameters) : List Coins.Resolved → Run (List (Option Computed))
  | [] => stop (.ok [])
  | r :: rs =>
    let x := sign p r
    let tail := scan p rs
    let allowance := add x.limit tail.limit
    match x.result with
    | .error e => ⟨.error e,x.spent,allowance⟩
    | .ok s => ⟨tail.result.map (s :: ·),add x.spent tail.spent,allowance⟩

/-- The ceiling is selected on all resolved rows even though a failed row
stops the charged traversal. No `Proposal` or receipts need exist yet. -/
theorem scan_bound (p rs) :
    (scan p rs).result = rs.mapM (Coins.sign p) ∧
    (scan p rs).limit = (fun i => (rs.map fun r => (sign p r).limit i).sum) ∧
    Below (scan p rs).spent (scan p rs).limit := by
  induction rs with
  | nil => exact ⟨rfl,rfl,fun _ => Nat.le_refl _⟩
  | cons r rs ih =>
    have lim : add (sign p r).limit (scan p rs).limit =
        fun i => ((r :: rs).map fun x => (sign p x).limit i).sum := by rw [ih.2.1]; rfl
    simp only [scan,List.mapM_cons,← sign_result,bind,Except.bind]
    cases h : (sign p r).result with
    | error => exact ⟨rfl,lim,fun i => Nat.le_trans (sign_bound p r i) (Nat.le_add_right ..)⟩
    | ok s =>
      refine ⟨?_,lim,fun i => Nat.add_le_add (sign_bound p r i) (ih.2.2 i)⟩
      simp only [ih.1]
      cases rs.mapM (Coins.sign p) <;> rfl

end Zcash.Experimental.NU8.Resources.SigningWork
