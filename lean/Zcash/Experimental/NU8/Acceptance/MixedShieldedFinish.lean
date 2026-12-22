module

public import Zcash.Experimental.NU8.Acceptance.MixedShieldedSapling
public import Zcash.Experimental.NU8.Acceptance.MixedShieldedAction

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.MixedShielded
open Zcash.Types Zcash.Experimental.NU8.Authorization.Shielded

inductive Job where
  | old (row : OldRow) (pool : OldPool)
  | modern (job : Zcash.Experimental.NU8.Authorization.Shielded.Job)

def jobs (p : Plan) : List Job := p.rows.flatMap fun row => match row with
  | .old r => r.pools.map (Job.old r)
  | .modern js => js.map Job.modern

structure Evidence where
  derived : Hash32
  receipts : List Receipt

def association : Job → Evidence → Bool
  | .old r .sapling, e => checkOldSapling r e.derived e.receipts
  | .old r .orchard, e => checkOldAction r false e.derived e.receipts
  | .old r .ironwood, e => checkOldAction r true e.derived e.receipts
  | .modern j, e => (Answer.mk j e.derived e.receipts).checked

inductive Failure where
  | association | invalid
  deriving DecidableEq, Repr

/-- The order and cardinality are fixed by the prepared block, not by the
provider. A negative primitive verdict is distinct from a foreign transcript. -/
def scan : List Job → List Evidence → Except Failure Unit
  | [], [] => .ok ()
  | j :: js, e :: es =>
    if association j e then
      if e.receipts.all Receipt.accepted then scan js es else .error .invalid
    else .error .association
  | _, _ => .error .association

def finish (p : Plan) (es : List Evidence) : Except Failure Unit := scan (jobs p) es

/-- Every scheduled job consumes exactly one completely associated,
accepted ordered receipt vector. -/
inductive Covered : List Job → List Evidence → Prop where
  | nil : Covered [] []
  | cons : association j e = true → e.receipts.all Receipt.accepted = true →
      Covered js es → Covered (j :: js) (e :: es)

theorem scan_sound {js es} (ok : scan js es = .ok ()) : Covered js es := by
  induction js generalizing es with
  | nil => cases es <;> simp_all [scan, Covered.nil]
  | cons j js ih =>
    cases es with
    | nil => simp [scan] at ok
    | cons e es =>
      simp only [scan] at ok
      split at ok
      · rename_i associated
        split at ok
        · rename_i accepted
          exact .cons associated accepted (ih ok)
        · contradiction
      · contradiction

theorem finish_sound {p es} (ok : finish p es = .ok ()) : Covered (jobs p) es :=
  scan_sound ok

theorem Covered.length {js es} (h : Covered js es) : js.length = es.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

/-- Granular interpretation of one accepted primitive call. The relation is
indexed by its complete scheduled job, including the original occurrence. -/
abbrev CallMeaning := Job → Call → Prop

/-- The native boundary supplies separate meanings for the two Sapling proof
systems, aggregate proofs in each Action pool, and the distinct spend and
binding signature roles. No predicate ranges over an entire transaction. -/
structure Primitives where
  saplingSpendProof : List (List Hash32) → ByteArray → Prop
  saplingOutputProof : List (List Hash32) → ByteArray → Prop
  saplingSpendSignature : Hash32 → Zcash.Primitives.Blake2b256.Digest → ByteArray → Prop
  saplingBinding : Hash32 → Zcash.Primitives.Blake2b256.Digest → ByteArray → Prop
  actionProof : OldPool → List (List Hash32) → ByteArray → Prop
  actionSignature : OldPool → Hash32 → Zcash.Primitives.Blake2b256.Digest → ByteArray → Prop
  actionBinding : OldPool → Hash32 → Zcash.Primitives.Blake2b256.Digest → ByteArray → Prop

def Job.pool : Job → OldPool
  | .old _ pool => pool
  | .modern j => match j.bundle with
    | .sapling _ => .sapling
    | .protocol p => match p.pool with
      | .orchard => .orchard
      | .ironwood => .ironwood

def Primitives.meaning (p : Primitives) (job : Job) (call : Call) : Prop :=
  match job.pool, call.role, call.args with
  | .sapling, .spendProof _, .proof rows bytes => p.saplingSpendProof rows bytes
  | .sapling, .outputProof _, .proof rows bytes => p.saplingOutputProof rows bytes
  | .sapling, .spendSignature _, .signature key msg bytes => p.saplingSpendSignature key msg bytes
  | .sapling, .binding, .signature key msg bytes => p.saplingBinding key msg bytes
  | pool@(.orchard), .aggregateProof, .proof rows bytes => p.actionProof pool rows bytes
  | pool@(.ironwood), .aggregateProof, .proof rows bytes => p.actionProof pool rows bytes
  | pool@(.orchard), .actionSignature _, .signature key msg bytes => p.actionSignature pool key msg bytes
  | pool@(.ironwood), .actionSignature _, .signature key msg bytes => p.actionSignature pool key msg bytes
  | pool@(.orchard), .binding, .signature key msg bytes => p.actionBinding pool key msg bytes
  | pool@(.ironwood), .binding, .signature key msg bytes => p.actionBinding pool key msg bytes
  | _, _, _ => False

def NativeMeaning (meaning : CallMeaning) (js : List Job) (es : List Evidence) : Prop :=
  ∀ (i : Nat) (j : Job) (e : Evidence), js[i]? = some j → es[i]? = some e →
    ∀ (receipt : Receipt), receipt ∈ e.receipts → receipt.accepted = true → meaning j receipt.call

inductive Verified (meaning : CallMeaning) : List Job → List Evidence → Prop where
  | nil : Verified meaning [] []
  | cons : association j e = true →
      (∀ receipt ∈ e.receipts, meaning j receipt.call) →
      Verified meaning js es → Verified meaning (j :: js) (e :: es)

theorem Covered.verified {meaning js es} (covered : Covered js es)
    (native : NativeMeaning meaning js es) : Verified meaning js es := by
  induction covered with
  | nil => exact .nil
  | @cons j e js es associated accepted covered ih =>
    apply Verified.cons associated
    · intro receipt member
      exact native 0 j e rfl rfl receipt member (List.all_eq_true.mp accepted receipt member)
    · apply ih
      intro i j e hj he receipt member truth
      exact native (i+1) j e (by simpa using hj) (by simpa using he) receipt member truth

/-- Only per-call native meanings remain; neither a whole-authorization
predicate nor a caller-selected subset of the jobs is assumed. -/
theorem finish_verified {p es meaning} (ok : finish p es = .ok ())
    (native : NativeMeaning meaning (jobs p) es) :
    Verified meaning (jobs p) es :=
  (finish_sound ok).verified native

theorem finish_primitives {plan es} {primitives : Primitives} (ok : finish plan es = .ok ())
    (native : NativeMeaning primitives.meaning (jobs plan) es) :
    Verified primitives.meaning (jobs plan) es :=
  finish_verified ok native

/-- Ordered decoding of exactly the value commitments in one Action bundle. -/
def ActionCommitments : List Hash32 → List Zcash.Pools.Orchard.Statement.Point → Prop
  | [], [] => True
  | raw :: raws, point :: points =>
      Zcash.Pools.Orchard.Statement.Point.Decodes raw point ∧ ActionCommitments raws points
  | _, _ => False

/-- The Action binding key is the mathematical value-commitment fold, never a
key selected from a receipt. This is a granular native point/fold boundary;
it asserts no proof, signature, transaction validity, or whole source plan. -/
def ActionFold (group : Zcash.Pools.Orchard.Statement.GroupOps)
    (raws : List Hash32) (balance : Int) (derived : Hash32) : Prop :=
  ∃ points, ActionCommitments raws points ∧
    (group.bindingKey points balance).representation = derived

def Job.KeyFold (group : Zcash.Pools.Orchard.Statement.GroupOps) (j : Job) (key : Hash32) : Prop :=
  match j with
  | .old _ .sapling => True
  | .old r pool =>
    let p := match pool with
      | .ironwood => Zcash.Validation.Historical.ActionAuthorization.Pool.ironwood
      | _ => Zcash.Validation.Historical.ActionAuthorization.Pool.orchard
    match r.view.region p with
    | none => False
    | some component => match component.tail with
      | none => False
      | some tail => ActionFold group (component.actions.map (·.cv)) tail.balance key
  | .modern j => match j.bundle with
    | .sapling _ => True
    | .protocol p => ActionFold group (p.actions.map (fun a => a.effect.cv))
        p.source.owner.balance key

def Job.BindingFold (group : Zcash.Pools.Orchard.Statement.GroupOps) (j : Job) (e : Evidence) : Prop :=
  j.KeyFold group e.derived

def NativeFoldMeaning (group : Zcash.Pools.Orchard.Statement.GroupOps)
    (js : List Job) (es : List Evidence) : Prop :=
  ∀ (i : Nat) (j : Job) (e : Evidence), js[i]? = some j → es[i]? = some e →
    j.BindingFold group e

def ActionEphemerals : List Hash32 → Prop
  | [] => True
  | raw :: rest =>
      (∃ point : Zcash.Pools.Orchard.Statement.Point,
        Zcash.Pools.Orchard.Statement.Point.Decodes raw point ∧ point ≠ .identity) ∧
        ActionEphemerals rest

/-- Ephemeral-key encoding is checked by the native Action parser, but is
not an aggregate-circuit input and therefore does not occur in the receipt's
proof row. Its correctness is a distinct granular provider premise. -/
def Job.EphemeralMeaning (j : Job) : Prop :=
  match j with
  | .old _ .sapling => True
  | .old r pool =>
    let p := match pool with
      | .ironwood => Zcash.Validation.Historical.ActionAuthorization.Pool.ironwood
      | _ => Zcash.Validation.Historical.ActionAuthorization.Pool.orchard
    match r.view.region p with
    | none => False
    | some component => ActionEphemerals (component.actions.map (·.ephemeralKey))
  | .modern j => match j.bundle with
    | .sapling _ => True
    | .protocol p => ActionEphemerals (p.actions.map (fun a => a.effect.ephemeralKey))

def NativeEncodingMeaning (js : List Job) (es : List Evidence) : Prop :=
  ∀ (i : Nat) (j : Job) (e : Evidence), js[i]? = some j → es[i]? = some e →
    association j e = true → e.receipts.all Receipt.accepted = true → j.EphemeralMeaning

/-- Success with individually interpreted calls and the actual Action
commitment folds. Sapling folds are computed by `checkOldSapling` /
`checkSapling`, not supplied as a premise. -/
theorem finish_primitives_context {plan es} {primitives : Primitives}
    {group : Zcash.Pools.Orchard.Statement.GroupOps}
    (ok : finish plan es = .ok ())
    (native : NativeMeaning primitives.meaning (jobs plan) es)
    (fold : NativeFoldMeaning group (jobs plan) es)
    (encoding : NativeEncodingMeaning (jobs plan) es) :
    Verified primitives.meaning (jobs plan) es ∧ NativeFoldMeaning group (jobs plan) es ∧
      NativeEncodingMeaning (jobs plan) es :=
  ⟨finish_primitives ok native, fold, encoding⟩

theorem finish_primitives_folded {plan es} {primitives : Primitives}
    {group : Zcash.Pools.Orchard.Statement.GroupOps}
    (ok : finish plan es = .ok ())
    (native : NativeMeaning primitives.meaning (jobs plan) es)
    (fold : NativeFoldMeaning group (jobs plan) es) :
    Verified primitives.meaning (jobs plan) es ∧ NativeFoldMeaning group (jobs plan) es :=
  ⟨finish_primitives ok native, fold⟩

theorem Covered.member {js es} (h : Covered js es) {j : Job}
    (member : j ∈ js) :
    ∃ e ∈ es, association j e = true ∧
      ∀ receipt ∈ e.receipts, receipt.accepted = true := by
  induction h with
  | nil => simp at member
  | @cons first evidence rest answers associated accepted covered ih =>
    rcases List.mem_cons.mp member with same | later
    · subst j
      exact ⟨evidence, List.mem_cons_self, associated, List.all_eq_true.mp accepted⟩
    · obtain ⟨e, mem, assoc, valid⟩ := ih later
      exact ⟨e, List.mem_cons_of_mem _ mem, assoc, valid⟩

theorem Covered.at {js es} (h : Covered js es) {i : Nat} {j : Job}
    (found : js[i]? = some j) :
    ∃ e, es[i]? = some e ∧ association j e = true ∧
      ∀ receipt ∈ e.receipts, receipt.accepted = true := by
  induction h generalizing i j with
  | nil => simp at found
  | @cons first evidence rest answers associated accepted covered ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst j
      exact ⟨evidence, rfl, associated, List.all_eq_true.mp accepted⟩
    | succ i => exact ih found

end Zcash.Experimental.NU8.Acceptance.MixedShielded
