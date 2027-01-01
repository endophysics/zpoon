module

public import Zcash.Experimental.NU8.Acceptance.MixedShieldedSapling
public import Zcash.Experimental.NU8.Acceptance.MixedShieldedAction
public import Zcash.Experimental.NU8.Acceptance.LocalSaplingCheck
public import Zcash.Experimental.NU8.Acceptance.LocalActionCheck

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.MixedShielded
open Zcash.Types Zcash.Experimental.NU8.Authorization.Shielded

/-- Retained local authorization. A conditional row retains the actually
    checked proof and binding; its SpendAuth tickets are in `Assurance`. -/
inductive ActionEvidence where
  | individual (checked : LocalActionCheck.Evidence)
  | conditional (residual : LocalActionCheck.Residual)

def ActionEvidence.residual : ActionEvidence → LocalActionCheck.Residual
  | .individual a => a.residual
  | .conditional a => a

/-- Native wire data and checked authorization have distinct constructors. -/
inductive Evidence where
  | mk (derived : Hash32) (receipts : List Receipt)
  | localSapling (checked : LocalSaplingCheck.Evidence)
  | localAction (checked : LocalActionCheck.Evidence)
  | conditionalAction (residual : LocalActionCheck.Residual) (spends : List Receipt)
      (sound : ∀ r ∈ spends, r.accepted = true → LocalActionCheck.ValidSpend r.call)

def Evidence.derived : Evidence → Hash32
  | .mk key _ => key
  | .localSapling a => a.checked.bindingKey
  | .localAction a => a.residual.bindingKey
  | .conditionalAction a .. => a.bindingKey

/-- The compatibility view is an ordered observation of actual calls.
    In the local constructor each decision follows from the proof-bearing
    `Checked` value, not from a fabricated native response. -/
def Evidence.receipts : Evidence → List Receipt
  | .mk _ receipts => receipts
  | .localSapling a => a.checked.calls.map (⟨·, true⟩)
  | .localAction a => a.calls.map (⟨·, true⟩)
  | .conditionalAction a spends _ => ⟨a.proofCall,true⟩ :: spends ++ [⟨a.bindingCall,true⟩]

def Evidence.local? : Evidence → Option LocalSaplingCheck.Evidence
  | .localSapling a => some a
  | _ => none

def Evidence.action? : Evidence → Option ActionEvidence
  | .localAction a => some (.individual a)
  | .conditionalAction a .. => some (.conditional a)
  | _ => none

def association : Job → Evidence → Bool
  | .old r .sapling, e => checkOldSapling r e.derived e.receipts
  | .old r .orchard, e => checkOldAction r false e.derived e.receipts
  | .old r .ironwood, e => checkOldAction r true e.derived e.receipts
  | .modern j, e => (Answer.mk j e.derived e.receipts).checked

inductive Failure where
  | association | invalid (ordinal : Nat) | invalidSpend (ordinal index : Nat)
  deriving DecidableEq, Repr

/-- The order and cardinality are fixed by the prepared block, not by the
provider. A negative primitive verdict is distinct from a foreign transcript. -/
def scan : List Job → List Evidence → Except Failure Unit
  | [], [] => .ok ()
  | j :: js, e :: es =>
    if association j e then
      if e.receipts.all Receipt.accepted then scan js es else .error (.invalid j.occurrence)
    else .error .association
  | _, _ => .error .association

/-- The locally checked data must belong to this candidate and this physical
    job, not another occurrence whose call arguments happen to agree. -/
def owned (p : Policy.Prepared) (i : Nat) (j : Job) : Option LocalSaplingCheck.Evidence → Bool
  | none => true
  | some a => decide (a.owner = LocalSaplingCheck.owner a.owner.session p i) && a.associated j

def owners (p : Policy.Prepared) (read : α → Option LocalSaplingCheck.Evidence) :
    Nat → List Job → List α → Bool
  | i, j :: js, e :: es => owned p i j (read e) && owners p read (i+1) js es
  | _, _, _ => true -- `scan` independently rejects missing or surplus rows.

theorem owners_map {p : Policy.Prepared} {read : β → Option LocalSaplingCheck.Evidence}
    (f : α → β) (i : Nat) (js : List Job) (es : List α) :
    owners p read i js (es.map f) = owners p (read ∘ f) i js es := by
  induction js generalizing es i with
  | nil => rfl
  | cons j js ih =>
    cases es with
    | nil => rfl
    | cons e es => simp [owners, ih]

theorem owners_at {p : Policy.Prepared} {read : α → Option LocalSaplingCheck.Evidence}
    {start : Nat} {js : List Job} {es : List α}
    (ok : owners p read start js es = true) {i j e}
    (jobAt : js[i]? = some j) (itemAt : es[i]? = some e) : owned p (start+i) j (read e) = true := by
  induction js generalizing start es i with
  | nil => simp at jobAt
  | cons j₀ js ih =>
    cases es with
    | nil => simp at itemAt
    | cons e₀ es =>
      have pair := Bool.and_eq_true_iff.mp ok
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at jobAt itemAt
        subst j; subst e
        simpa using pair.1
      | succ i =>
        simpa only [show start+1+i = start+(i+1) by omega] using ih pair.2 jobAt itemAt

theorem owners_complete {p : Policy.Prepared} {read : α → Option LocalSaplingCheck.Evidence}
    {start : Nat} {js : List Job} {es : List α}
    (source : ∀ (i : Nat) (j : Job) (e : α), js[i]? = some j → es[i]? = some e →
      owned p (start+i) j (read e) = true) : owners p read start js es = true := by
  induction js generalizing es start with
  | nil => rfl
  | cons j js ih =>
    cases es with
    | nil => rfl
    | cons e es =>
      have head := source 0 j e rfl rfl
      simp only [owners,Bool.and_eq_true]
      refine ⟨by simpa using head,ih ?_⟩
      intro i j e hj he
      simpa only [show start+(i+1) = start+1+i by omega] using
        source (i+1) j e (by simpa using hj) (by simpa using he)

/-- A source contract for supplied local decisions: the decision comes from
    the exact selected job and candidate, not another branch's transcript. -/
def Addresses (p : Plan) (es : List Evidence) : Prop :=
  ∀ (i : Nat) (j : Job) (a : LocalSaplingCheck.Evidence),
    (jobs p)[i]? = some j → es[i]? = some (.localSapling a) →
    a.owner = LocalSaplingCheck.owner a.owner.session p.prepared i ∧
      LocalSaplingCheck.select j = .ok (some a.site)

theorem Addresses.owners {p es} (source : Addresses p es) :
    owners p.prepared Evidence.local? 0 (jobs p) es = true := by
  apply owners_complete
  intro i j e hj he
  cases e with
  | mk | localAction | conditionalAction => rfl
  | localSapling a =>
    obtain ⟨owner,site⟩ := source i j a hj he
    apply Bool.and_eq_true_iff.mpr
    exact ⟨decide_eq_true (by simpa using owner),by simp [LocalSaplingCheck.Evidence.associated,site]⟩

def actionOwned (p : Policy.Prepared) (session : Option Nat) (i : Nat) (j : Job)
    (e : Option ActionEvidence) : Bool :=
  match e with
  | none => true
  | some a =>
    let r := a.residual
    decide (r.owner = LocalActionCheck.owner (session.getD r.owner.session) p i) && r.associated j

def actionOwners (p : Policy.Prepared) (session : Option Nat) (read : α → Option ActionEvidence) :
    Nat → List Job → List α → Bool
  | i, j :: js, e :: es => actionOwned p session i j (read e) && actionOwners p session read (i+1) js es
  | _, _, _ => true

theorem actionOwners_map {p : Policy.Prepared} {session} {read : β → Option ActionEvidence}
    (f : α → β) (i : Nat) (js : List Job) (es : List α) :
    actionOwners p session read i js (es.map f) = actionOwners p session (read ∘ f) i js es := by
  induction js generalizing es i with
  | nil => rfl
  | cons j js ih =>
    cases es with
    | nil => rfl
    | cons e es => simp [actionOwners, ih]

theorem actionOwners_at {p : Policy.Prepared} {session} {read : α → Option ActionEvidence}
    {start : Nat} {js : List Job} {es : List α}
    (ok : actionOwners p session read start js es = true) {i j e}
    (jobAt : js[i]? = some j) (itemAt : es[i]? = some e) :
    actionOwned p session (start+i) j (read e) = true := by
  induction js generalizing start es i with
  | nil => simp at jobAt
  | cons j₀ js ih =>
    cases es with
    | nil => simp at itemAt
    | cons e₀ es =>
      have pair := Bool.and_eq_true_iff.mp ok
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at jobAt itemAt
        subst j; subst e
        simpa using pair.1
      | succ i =>
        simpa only [show start+1+i = start+(i+1) by omega] using ih pair.2 jobAt itemAt

theorem actionOwners_complete {p : Policy.Prepared} {session} {read : α → Option ActionEvidence}
    {start : Nat} {js : List Job} {es : List α}
    (source : ∀ (i : Nat) (j : Job) (e : α), js[i]? = some j → es[i]? = some e →
      actionOwned p session (start+i) j (read e) = true) : actionOwners p session read start js es = true := by
  induction js generalizing es start with
  | nil => rfl
  | cons j js ih =>
    cases es with
    | nil => rfl
    | cons e es =>
      have head := source 0 j e rfl rfl
      simp only [actionOwners,Bool.and_eq_true]
      refine ⟨by simpa using head,ih ?_⟩
      intro i j e hj he
      simpa only [show start+(i+1) = start+1+i by omega] using
        source (i+1) j e (by simpa using hj) (by simpa using he)

theorem actionOwners_any_session {p : Policy.Prepared} {read : α → Option ActionEvidence}
    {session start js es} (ok : actionOwners p (some session) read start js es = true) :
    actionOwners p none read start js es = true := by
  apply actionOwners_complete
  intro i j e hj he
  have atJob := actionOwners_at ok hj he
  cases h : read e with
  | none => simp [actionOwned]
  | some a =>
    simp only [h,actionOwned,Option.getD_some,Bool.and_eq_true,decide_eq_true_eq] at atJob
    have same := congrArg (·.session) atJob.1
    change a.residual.owner.session = session at same
    simpa [h,actionOwned,same] using atJob

/-- Rows in a strict/ordinary comparison refer to the same worker session. -/
def ActionSessions (session : Nat) (es : List Evidence) : Prop :=
  ∀ e ∈ es, ∀ a, e.action? = some a → a.residual.owner.session = session

theorem actionOwners_session_eq {p : Policy.Prepared} {session start js es}
    (sessions : ActionSessions session es) :
    actionOwners p (some session) Evidence.action? start js es =
      actionOwners p none Evidence.action? start js es := by
  induction js generalizing es start with
  | nil => rfl
  | cons j js ih =>
    cases es with
    | nil => rfl
    | cons e es =>
      have later : ActionSessions session es := fun e he => sessions e (List.mem_cons_of_mem _ he)
      simp only [actionOwners,ih later]
      cases ha : e.action? with
      | none => simp [actionOwned]
      | some a =>
        have same := sessions e List.mem_cons_self a ha
        simp [actionOwned,same]

def finish (p : Plan) (es : List Evidence) : Except Failure Unit := do
  let js := jobs p
  let _ ← scan js es
  if owners p.prepared Evidence.local? 0 js es &&
      actionOwners p.prepared none Evidence.action? 0 js es then .ok () else .error .association

theorem finish_scan {p es} (ok : finish p es = .ok ()) : scan (jobs p) es = .ok () := by
  cases h : scan (jobs p) es with
  | ok u => cases u; rfl
  | error f => simp [finish,h,bind,Except.bind] at ok

theorem finish_owners {p es} (ok : finish p es = .ok ()) :
    owners p.prepared Evidence.local? 0 (jobs p) es = true := by
  have scanned := finish_scan ok
  have both : owners p.prepared Evidence.local? 0 (jobs p) es &&
      actionOwners p.prepared none Evidence.action? 0 (jobs p) es := by
    simpa [finish,scanned,bind,Except.bind] using ok
  exact (Bool.and_eq_true_iff.mp both).1

theorem finish_actionOwners {p es} (ok : finish p es = .ok ()) :
    actionOwners p.prepared none Evidence.action? 0 (jobs p) es = true := by
  have scanned := finish_scan ok
  have both : owners p.prepared Evidence.local? 0 (jobs p) es &&
      actionOwners p.prepared none Evidence.action? 0 (jobs p) es := by
    simpa [finish,scanned,bind,Except.bind] using ok
  exact (Bool.and_eq_true_iff.mp both).2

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
  scan_sound (finish_scan ok)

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
