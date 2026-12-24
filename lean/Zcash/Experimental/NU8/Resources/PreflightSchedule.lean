module

public import Zcash.Experimental.NU8.Resources.SourceWalk
public import Zcash.Experimental.NU8.Resources.OldDigest

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.PreflightSchedule

open Zcash.Transaction
open Zcash.Validation.Historical

/-- Inputs of the actual preparation loop, selected before any preparation
    or Fits check. Failure of wire decoding gives no loop inputs. -/
def candidates (q : Block.Input) : List (Block.Wire.Tx × Nat) :=
  match Block.Wire.decodeExactWithBudget q.countBudget q.cursor with
  | .error _ => []
  | .ok view => view.transactions.zipIdx

/-- All the guards preceding the preparation loop, in policy order. -/
def entered (d : Policy.Deployment) (q : Block.Input) : Bool :=
  if q.cursor.remaining > 2_000_000 then false else
  match Block.Wire.decodeExactWithBudget q.countBudget q.cursor with
  | .error _ => false
  | .ok view =>
    match Policy.select d q.cursor view.header with
    | .error _ => false
    | .ok c =>
      if view.transactions.isEmpty then false else
      if view.transactions.length.nextPowerOfTwo > MixedBlockCommitments.maxPaddedLeaves then false else
      match Policy.inspectAll (Policy.checkFormat c) view.transactions with
      | .error _ => false
      | .ok _ => true

/-- Source-selected *complete schedule* for the plans built by preparation.
    Old admission failure and V7 decode failure build no digest plan. This
    selection does not consult the subsequent oldFits or V7.Fits guards.
    Lengths are prospective hash-input sizes, not executed primitive calls. -/
def lengths (budget : Nat) (p : Block.Wire.Tx × Nat) : List Nat :=
  match p with
  | (.old v, i) =>
    match MixedBlockProjection.planTransaction i v with
    | .error _ => []
    | .ok (.preV5 ..) => []
    | .ok (.v5 x _) => OldDigest.transactionLengths (.v5 x)
    | .ok (.v6 x _) => OldDigest.transactionLengths (.v6 x)
  | (.v7 v, _) =>
    match Digest.V7.decode budget (Block.Wire.Tx.v7 v).source with
    | .error _ => []
    | .ok joined => Hash.planLengths (Digest.V7.Build.plan (Digest.V7.fields joined) none)

/- Logical literal fragments in the constructed V5/V6 plan, not allocator
   copies or intermediate serialization buffers. -/
mutual
  def oldFragments (weight : ByteArray → Nat) :
      Digest.V5.Node → Nat
    | .hash _ _ leading children suffix =>
      weight leading + oldChildrenFragments weight children + weight suffix
  termination_by structural node => node

  def oldChildrenFragments (weight : ByteArray → Nat) :
      List Digest.V5.Node → Nat
    | [] => 0
    | x :: xs => oldFragments weight x + oldChildrenFragments weight xs
  termination_by structural nodes => nodes
end

/-- Literal leaves in a V7 plan; hash nodes are only schedule constructors,
    not invocations of a cryptographic primitive. -/
def messageFragments (weight : ByteArray → Nat) : Digest.V7.Message → Nat
  | .bytes b => weight b
  | .cat a b => messageFragments weight a + messageFragments weight b
  | .hash _ _ body => messageFragments weight body

def planFragments (weight : ByteArray → Nat) (plan : Digest.V7.Plan) : Nat :=
  messageFragments weight plan.txid.body + messageFragments weight plan.auth.body +
    match plan.signing with
    | none => 0
    | some s =>
      messageFragments weight s.amounts.body + messageFragments weight s.scripts.body +
      messageFragments weight s.pqSpent.body + (s.suffixes.map fun x => weight x.bytes).sum

/-- The two prices agree except when the identity Fits check rejects an old
    plan: then the actual path never constructs the authorization tree.
    The full price is selected without consulting either Fits result. -/
def fragments (full : Bool) (weight : ByteArray → Nat) (budget : Nat)
    (p : Block.Wire.Tx × Nat) : Nat :=
  match p with
  | (.old v, i) =>
    match MixedBlockProjection.planTransaction i v with
    | .error _ => 0
    | .ok (.preV5 ..) => 0
    | .ok (.v5 x _) =>
      let id := Identity.V5.tree x
      oldFragments weight id +
        if full || MixedBlockCommitments.Staged.v5Fits id then
          oldFragments weight (AuthorizationCommitment.V5.tree x) else 0
    | .ok (.v6 x _) =>
      let id := Identity.V6.tree x
      oldFragments weight id +
        if full || MixedBlockCommitments.Staged.v5Fits id then
          oldFragments weight (AuthorizationCommitment.V6.tree x) else 0
  | (.v7 v, _) =>
    match Digest.V7.decode budget (Block.Wire.Tx.v7 v).source with
    | .error _ => 0
    | .ok joined =>
      planFragments weight (Digest.V7.Build.plan (Digest.V7.fields joined) none)

theorem fragments_bound (weight : ByteArray → Nat) (budget : Nat)
    (p : Block.Wire.Tx × Nat) :
    fragments false weight budget p ≤ fragments true weight budget p := by
  rcases p with ⟨tx, i⟩
  cases tx with
  | v7 v => simp [fragments]
  | old v =>
    cases h : MixedBlockProjection.planTransaction i v with
    | error e => simp [fragments, h]
    | ok plan =>
      cases plan with
      | preV5 => simp [fragments, h]
      | v5 x admission =>
        simp only [fragments, h, Bool.true_or, ↓reduceIte, Bool.false_or]
        split <;> omega
      | v6 x admission =>
        simp only [fragments, h, Bool.true_or, ↓reduceIte, Bool.false_or]
        split <;> omega

def decodeEntry : Block.Wire.Tx × Nat → Nat
  | (.v7 _, _) => 1
  | _ => 0

def oldAdmissionEntry : Block.Wire.Tx × Nat → Nat
  | (.old _, _) => 1
  | _ => 0

/-- Weights are retained for the first failed prepare call and no later call.
    The tree weights conservatively include the whole constructed plan even
    when a short-circuiting Fits check inspects only a prefix. -/
def prefixWork (budget : Nat) (weight : Block.Wire.Tx × Nat → Nat) :
    List (Block.Wire.Tx × Nat) → Nat
  | [] => 0
  | x :: xs => weight x + match Block.prepare budget x with
    | .error _ => 0
    | .ok _ => prefixWork budget weight xs

/-- The weighted recursion has exactly the same entered prefix as the
    independently erased `mapM` instrumentation. -/
theorem prefix_entries (budget : Nat) (xs : List (Block.Wire.Tx × Nat)) :
    prefixWork budget (fun _ => 1) xs =
      (SourceWalk.mapM (Block.prepare budget) xs).2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : Block.prepare budget x with
    | error e => simp [prefixWork, SourceWalk.mapM, h]
    | ok y => simp [prefixWork, SourceWalk.mapM, h, ih, Nat.add_comm]

/-- The measured preparation driver erases to the maintained `mapM`, and
    its entered-call count is exactly the prefix used for fragment charges. -/
theorem preparation_erasure (budget : Nat) (xs : List (Block.Wire.Tx × Nat)) :
    (SourceWalk.mapM (Block.prepare budget) xs).1 =
      xs.mapM (Block.prepare budget) ∧
    (SourceWalk.mapM (Block.prepare budget) xs).2 =
      prefixWork budget (fun _ => 1) xs :=
  ⟨(SourceWalk.prepare_prefix budget xs).1, (prefix_entries budget xs).symm⟩

theorem prefix_first_error (budget : Nat) (weight : Block.Wire.Tx × Nat → Nat)
    (x : Block.Wire.Tx × Nat) (xs : List (Block.Wire.Tx × Nat)) (e : Block.Error)
    (h : Block.prepare budget x = .error e) :
    prefixWork budget weight (x :: xs) = weight x := by
  simp [prefixWork, h]

theorem prefix_bound (budget : Nat) (weight : Block.Wire.Tx × Nat → Nat)
    (xs : List (Block.Wire.Tx × Nat)) :
    prefixWork budget weight xs ≤ (xs.map weight).sum := by
  induction xs with
  | nil => simp [prefixWork]
  | cons x xs ih =>
    cases h : Block.prepare budget x with
    | error e => simp [prefixWork, h]
    | ok y => simp only [prefixWork, h, List.map_cons, List.sum_cons]; omega

theorem prefix_weight_bound (budget : Nat) (actual upper : Block.Wire.Tx × Nat → Nat)
    (h : ∀ x, actual x ≤ upper x) (xs : List (Block.Wire.Tx × Nat)) :
    prefixWork budget actual xs ≤ (xs.map upper).sum := by
  induction xs with
  | nil => simp [prefixWork]
  | cons x xs ih =>
    cases e : Block.prepare budget x with
    | error err => simp only [prefixWork, e, List.map_cons, List.sum_cons]; have := h x; omega
    | ok y => simp only [prefixWork, e, List.map_cons, List.sum_cons]; have := h x; omega

def spent (d : Policy.Deployment) (q : Block.Input)
    (weight : Block.Wire.Tx × Nat → Nat) : Nat :=
  if entered d q then prefixWork q.budget weight (candidates q) else 0

def envelope (q : Block.Input) (weight : Block.Wire.Tx × Nat → Nat) : Nat :=
  ((candidates q).map weight).sum

theorem spent_bound (d : Policy.Deployment) (q : Block.Input)
    (weight : Block.Wire.Tx × Nat → Nat) :
    spent d q weight ≤ envelope q weight := by
  unfold spent envelope
  split
  · exact prefix_bound _ _ _
  · exact Nat.zero_le _

theorem fragment_spent_bound (d : Policy.Deployment) (q : Block.Input)
    (weight : ByteArray → Nat) :
    spent d q (fragments false weight q.budget) ≤
      envelope q (fragments true weight q.budget) := by
  unfold spent envelope
  split
  · exact prefix_weight_bound _ _ _ (fragments_bound weight q.budget) _
  · exact Nat.zero_le _

end Zcash.Experimental.NU8.Resources.PreflightSchedule
