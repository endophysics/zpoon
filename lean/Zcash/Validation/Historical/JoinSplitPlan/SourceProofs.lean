module

public import Zcash.Validation.Historical.JoinSplitPlan.Exec
public import Zcash.Validation.Historical.SproutSourceProofs
public import Zcash.Transaction.SignatureDigest.Sprout.WireBounds
public import Zcash.Transaction.SignatureDigest.V3.Proofs
public import Zcash.Transaction.SignatureDigest.V4.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Transaction
open Zcash.Transaction.SignatureDigest
open Zcash.Transaction.JoinSplitAuthorization (AuthorizationView AuthorizationWireSpec)

attribute [local simp] pure bind Except.bind Except.map Except.mapError

/-- Independent signing semantics selected by the wire format, with the
branch taken from the parent-derived policy era and the fixed no-input ALL
context. In particular legacy `DigestSpec` includes the 64 zero bytes. -/
def SigningSource (sha : Sha) (blake : Blake) (era : Zcash.Upgrades.Historical.Era)
    (view : TransactionView) (message : ByteArray) : Prop :=
  let context := signingContext era
  match view with
  | .effectiveV2 body => ∃ d, SignatureDigest.Sprout.DigestSpec sha (.effectiveV2 body) context d ∧ d.val = message
  | .v3 body => ∃ d, SignatureDigest.V3.DigestSpec blake body context d ∧ d.val = message
  | .v4 body => ∃ d, SignatureDigest.V4.DigestSpec blake body context d ∧ d.val = message

private theorem raw_digest_iff {α : Type} {digest : Except α {x : ByteArray // x.size = 32}}
    {message : ByteArray} {spec : {x : ByteArray // x.size = 32} → Prop}
    (h : ∀ d, digest = .ok d ↔ spec d) (error : Error) :
    ((digest.map Subtype.val).mapError (fun _ => error)) = .ok message ↔
      ∃ d, spec d ∧ d.val = message := by
  cases digest with
  | error e => simp [← h]
  | ok d => simp [← h]

theorem signingMessage_source (sha : Sha) (blake : Blake) (era : Zcash.Upgrades.Historical.Era)
    (target : Target)
    (wire : Supported.ViewWireSpec target.view.supported.cursor target.view.supported target.view.supported.next)
    (message : ByteArray) :
    signingMessage sha blake era target = .ok message ↔ SigningSource sha blake era target.view message := by
  cases target with
  | mk index view auth =>
    cases view with
    | effectiveV2 view =>
      let v : Legacy.View := .effectiveV2 view
      let ctx := signingContext era
      change Legacy.ViewWireSpec v.cursor v v.next at wire
      have bounds : SignatureDigest.Sprout.Bounds v ctx :=
        SignatureDigest.Sprout.bounds_of_wire wire (by change 0 ≤ _; omega)
      have same : signingMessage sha blake era ⟨index, .effectiveV2 view, auth⟩ =
          ((SignatureDigest.Sprout.digest sha v ctx).map Subtype.val).mapError (fun _ => .signatureDigest index) := by
        cases encoded : SignatureDigest.Sprout.preimage v ctx <;>
          simp [signingMessage, signingSchedule, SignatureDigest.Sprout.digest, SigningSchedule.evaluate,
            show Legacy.View.effectiveV2 view = v from rfl, show signingContext era = ctx from rfl, encoded] <;> rfl
      rw [same]
      exact raw_digest_iff (fun _ => SignatureDigest.Sprout.digest_iff sha bounds) _
    | v3 view =>
      let ctx := signingContext era
      change V3.ViewWireSpec view.cursor view view.next at wire
      have same : signingMessage sha blake era ⟨index, .v3 view, auth⟩ =
          ((SignatureDigest.V3.digest blake view ctx).map Subtype.val).mapError (fun _ => .signatureDigest index) := by
        cases plan : SignatureDigest.V3.plan view ctx with
        | error e =>
          simp [signingMessage, signingSchedule, SignatureDigest.V3.digest,
            show signingContext era = ctx from rfl, plan]
        | ok schedule =>
          cases final : schedule.finalMessage (schedule.componentMessages.map fun x => blake x.2.1 x.2.2) <;>
            simp [signingMessage, signingSchedule, SigningSchedule.evaluate, SignatureDigest.V3.digest,
              show signingContext era = ctx from rfl, plan, final] <;> rfl
      rw [same]
      exact raw_digest_iff (SignatureDigest.V3.digest_iff blake view ctx wire) _
    | v4 view =>
      let ctx := signingContext era
      change V4.ViewWireSpec view.cursor view view.next at wire
      have same : signingMessage sha blake era ⟨index, .v4 view, auth⟩ =
          ((SignatureDigest.V4.digest blake view ctx).map Subtype.val).mapError (fun _ => .signatureDigest index) := by
        cases plan : SignatureDigest.V4.plan view ctx with
        | error e =>
          simp [signingMessage, signingSchedule, SignatureDigest.V4.digest,
            show signingContext era = ctx from rfl, plan]
        | ok schedule =>
          cases final : schedule.finalMessage (schedule.componentMessages.map fun x => blake x.2.1 x.2.2) <;>
            simp [signingMessage, signingSchedule, SigningSchedule.evaluate, SignatureDigest.V4.digest,
              show signingContext era = ctx from rfl, plan, final] <;> rfl
      rw [same]
      exact raw_digest_iff (SignatureDigest.V4.digest_iff blake view ctx wire) _

private theorem signing_progress (sha : Sha) (blake : Blake) (era : Zcash.Upgrades.Historical.Era)
    (target : Target) (authPresent : target.view.authorization = some target.authorization) :
    ∃ message, signingMessage sha blake era target = .ok message := by
  cases target with
  | mk index view auth =>
    cases view with
    | effectiveV2 body =>
      change body.authorization = some auth at authPresent
      let v : Legacy.View := .effectiveV2 body
      let ctx := signingContext era
      have valid : SignatureDigest.Sprout.ContextValid v ctx := by
        simp [SignatureDigest.Sprout.ContextValid, v, ctx, signingContext, authPresent,
          SignatureDigest.V3.anyoneCanPay, SignatureDigest.V3.isSingle, SignatureDigest.V3.rawBase]
      obtain ⟨bytes, encoded⟩ := SignatureDigest.Sprout.preimage_progress valid
      exact ⟨(sha (sha bytes).val).val, by
        simp [signingMessage, signingSchedule, SigningSchedule.evaluate,
          show Legacy.View.effectiveV2 body = v from rfl, show signingContext era = ctx from rfl, encoded]⟩
    | v3 body =>
      change body.authorization = some auth at authPresent
      let ctx := signingContext era
      have valid : SignatureDigest.V3.ContextValid body ctx := by
        simp [SignatureDigest.V3.ContextValid, ctx, signingContext, authPresent]
      obtain ⟨p, planned⟩ := (SignatureDigest.V3.plan_context_iff body ctx).mpr valid
      obtain ⟨bytes, final⟩ := SignatureDigest.V3.plan_finalMessage blake planned
      exact ⟨(blake p.finalPerson bytes).val, by
        simp [signingMessage, signingSchedule, ← show ctx = signingContext era from rfl, planned,
          SigningSchedule.evaluate, final]⟩
    | v4 body =>
      change body.authorization = some auth at authPresent
      let ctx := signingContext era
      have valid : SignatureDigest.V4.ContextValid body ctx := by
        simp [SignatureDigest.V4.ContextValid, ctx, signingContext, authPresent]
      obtain ⟨p, planned⟩ := (SignatureDigest.V4.plan_context_iff body ctx).mpr valid
      obtain ⟨bytes, final⟩ := SignatureDigest.V4.plan_finalMessage blake planned
      exact ⟨(blake p.finalPerson bytes).val, by
        simp [signingMessage, signingSchedule, ← show ctx = signingContext era from rfl, planned,
          SigningSchedule.evaluate, final]⟩

/-- Original transaction and layout selection, with one original transaction
authorization tail. The indexed site never crosses a block ordinal. -/
def Target.At (views : List Supported.View) (start : Nat) (target : Target) : Prop :=
  ∃ index, target.txIndex = start + index ∧ views[index]? = some target.view.supported ∧
    target.view.isEmpty = false ∧ target.view.authorization = some target.authorization

private theorem select_supported {view : Supported.View} {selected : TransactionView}
    (ok : TransactionView.select view = some selected) : view = selected.supported := by
  cases view with
  | legacy v => cases v <;> simp [TransactionView.select] at ok <;> cases ok <;> rfl
  | v3 | v4 | v5 | v6 => simp [TransactionView.select] at ok <;> cases ok <;> rfl

private theorem supported_select (v : TransactionView) : TransactionView.select v.supported = some v := by
  cases v <;> rfl

theorem targetsFrom_members {views : List Supported.View} {start : Nat} {out : List Target}
    (built : targetsFrom start views = .ok out) (target : Target) : target ∈ out ↔ target.At views start := by
  induction views generalizing start out with
  | nil =>
    have same : out = [] := (Except.ok.inj built).symm
    subst out
    simp [Target.At]
  | cons view rest ih =>
    have later (targetAfter : target.At rest (start + 1)) : target.At (view :: rest) start := by
      obtain ⟨i, index, atView, nonempty, auth⟩ := targetAfter
      exact ⟨i + 1, by omega, by simpa using atView, nonempty, auth⟩
    have atHeadOrTail (atTarget : target.At (view :: rest) start) :
        (target.txIndex = start ∧ view = target.view.supported ∧ target.view.isEmpty = false ∧
          target.view.authorization = some target.authorization) ∨ target.At rest (start + 1) := by
      obtain ⟨i, index, atView, nonempty, auth⟩ := atTarget
      cases i with
      | zero => exact .inl ⟨by omega, by simpa using atView, nonempty, auth⟩
      | succ i => exact .inr ⟨i, by omega, by simpa using atView, nonempty, auth⟩
    cases selected : TransactionView.select view with
    | none =>
      rw [targetsFrom, selected] at built
      rw [ih built]
      refine ⟨later, fun atTarget => ?_⟩
      rcases atHeadOrTail atTarget with ⟨_, eq, _⟩ | tail
      · rw [eq, supported_select] at selected
        cases selected
      · exact tail
    | some chosen =>
      cases empty : chosen.isEmpty with
      | true =>
        simp only [targetsFrom, selected, empty, ite_true] at built
        rw [ih built]
        refine ⟨later, fun atTarget => ?_⟩
        rcases atHeadOrTail atTarget with ⟨_, eq, nonempty, _⟩ | tail
        · have same : chosen = target.view := by
            rw [eq, supported_select] at selected
            exact (Option.some.inj selected).symm
          subst chosen
          rw [empty] at nonempty
          cases nonempty
        · exact tail
      | false =>
        cases authorization : chosen.authorization with
        | none => simp [targetsFrom, selected, empty, authorization] at built
        | some a =>
          cases restBuilt : targetsFrom (start + 1) rest with
          | error e => simp [targetsFrom, selected, empty, authorization, restBuilt] at built
          | ok tail =>
            have result : (⟨start, chosen, a⟩ : Target) :: tail = out := by
              simpa [targetsFrom, selected, empty, authorization, restBuilt] using built
            rw [← result, List.mem_cons, ih restBuilt]
            constructor
            · rintro (rfl | tailMember)
              · exact ⟨0, by simp, by simp [select_supported selected], empty, authorization⟩
              · exact later tailMember
            · intro atTarget
              rcases atHeadOrTail atTarget with ⟨index, eq, _, auth⟩ | tailMember
              · have viewEq : chosen = target.view := by
                  rw [eq, supported_select] at selected
                  exact (Option.some.inj selected).symm
                subst chosen
                have authEq : a = target.authorization := Option.some.inj (authorization.symm.trans auth)
                exact .inl (by cases target; simp_all)
              · exact .inr tailMember

private theorem auth_present_of_wire {view : TransactionView}
    (wire : Supported.ViewWireSpec view.supported.cursor view.supported view.supported.next)
    (nonempty : view.isEmpty = false) : ∃ a, view.authorization = some a := by
  cases view with
  | effectiveV2 v =>
    change EffectiveV2.ViewWireSpec v.cursor v _ at wire
    have haveAuth := wire.authorization_iff_nonempty.mpr (by simpa [TransactionView.isEmpty] using nonempty)
    cases auth : v.authorization with
    | none => simp [auth] at haveAuth
    | some a => exact ⟨a, auth⟩
  | v3 v =>
    change V3.ViewWireSpec v.cursor v v.next at wire
    have haveAuth := wire.authorization_iff_nonempty.mpr (by simpa [TransactionView.isEmpty] using nonempty)
    cases auth : v.authorization with
    | none => simp [auth] at haveAuth
    | some a => exact ⟨a, auth⟩
  | v4 v =>
    change V4.ViewWireSpec v.cursor v v.next at wire
    have haveAuth := wire.authorization_iff_nonempty.mpr (by simpa [TransactionView.isEmpty] using nonempty)
    cases auth : v.authorization with
    | none => simp [auth] at haveAuth
    | some a => exact ⟨a, auth⟩

private theorem targets_progress (views : List Supported.View) (start : Nat)
    (wire : ∀ view ∈ views, Supported.ViewWireSpec view.cursor view view.next) :
    ∃ output, targetsFrom start views = .ok output := by
  induction views generalizing start with
  | nil => exact ⟨[], rfl⟩
  | cons view rest ih =>
    obtain ⟨tail, tailOk⟩ := ih (start + 1) (fun v mem => wire v (List.mem_cons_of_mem _ mem))
    cases selected : TransactionView.select view with
    | none => exact ⟨tail, by simp [targetsFrom, selected, tailOk]⟩
    | some chosen =>
      cases empty : chosen.isEmpty with
      | true => exact ⟨tail, by simp [targetsFrom, selected, empty, tailOk]⟩
      | false =>
        have original := wire view (by simp)
        rw [select_supported selected] at original
        obtain ⟨auth, authOk⟩ := auth_present_of_wire original empty
        exact ⟨⟨start, chosen, auth⟩ :: tail, by simp [targetsFrom, selected, empty, authOk, tailOk]⟩

private theorem collect_ok {f : α → Except Error β} (xs : List α)
    (progress : ∀ x ∈ xs, ∃ y, f x = .ok y) :
    ∃ ys, collectM (m := Id) f xs = .ok ys ∧
      (∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y) ∧ (∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y) := by
  induction xs with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨y, head⟩ := progress x (by simp)
    obtain ⟨ys, tail, only, all⟩ := ih (fun x mem => progress x (List.mem_cons_of_mem _ mem))
    refine ⟨y :: ys, by simp [collectM, head, tail], ?_, ?_⟩
    · intro result mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨x, by simp, head⟩
      · obtain ⟨source, sourceAt, computed⟩ := only result rest
        exact ⟨source, List.mem_cons_of_mem _ sourceAt, computed⟩
    · intro source mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨y, by simp, head⟩
      · obtain ⟨result, resultAt, computed⟩ := all source rest
        exact ⟨result, List.mem_cons_of_mem _ resultAt, computed⟩

private theorem collect_relation {f : α → Except Error β} {xs : List α} {ys : List β}
    (ok : collectM (m := Id) f xs = .ok ys) :
    (∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y) ∧ (∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y) := by
  induction xs generalizing ys with
  | nil =>
    have empty : ys = [] := (Except.ok.inj ok).symm
    subst ys
    simp
  | cons x xs ih =>
    cases first : f x with
    | error e => simp [collectM, first] at ok
    | ok y =>
      cases rest : collectM (m := Id) f xs with
      | error e => simp [collectM, first, rest] at ok
      | ok tail =>
        have raw : (Except.ok (y :: tail) : Except Error (List β)) = .ok ys := by
          simpa only [collectM, first, rest, pure, bind, Except.map] using ok
        have same := Except.ok.inj raw
        subst ys
        obtain ⟨only, all⟩ := ih rest
        constructor
        · intro result mem
          rcases List.mem_cons.mp mem with rfl | more
          · exact ⟨x, by simp, first⟩
          · obtain ⟨source, sourceAt, computed⟩ := only result more
            exact ⟨source, List.mem_cons_of_mem _ sourceAt, computed⟩
        · intro source mem
          rcases List.mem_cons.mp mem with rfl | more
          · exact ⟨y, by simp, first⟩
          · obtain ⟨result, resultAt, computed⟩ := all source more
            exact ⟨result, List.mem_cons_of_mem _ resultAt, computed⟩

def exactProofs (blake : Blake) (prepared : Prepared) (target : Target) : List ProofCall :=
  let key := target.authorization.publicKey.extract target.view.bytes
  target.view.descriptions.zipIdx.map fun (source, index) =>
    let input := messageFor key source
    makeProof prepared target index source input (blake hSigPersonalization input)

private def derive (sha : Sha) (blake : Blake) (prepared : Prepared) (target : Target) :
    Except Error TransactionCalls :=
  (signingMessage sha blake prepared.era target).map fun message =>
    ⟨makeAuthorization prepared target (target.authorization.materialize target.view.bytes) message,
      exactProofs blake prepared target⟩

private theorem build_eq_derive (sha : Sha) (blake : Blake) (prepared : Prepared) (target : Target) :
    buildTransactionM (m := Id) prepared (signingMessage sha blake prepared.era)
      (fun _ _ input => .ok (blake hSigPersonalization input)) target = derive sha blake prepared target := by
  have mapped (f : SproutSource.Description × Nat → ProofCall) (xs : List (SproutSource.Description × Nat)) :
      collectM (m := Id) (fun x => .ok (f x)) xs = .ok (xs.map f) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [collectM, ih]
  unfold buildTransactionM derive
  cases found : signingMessage sha blake prepared.era target with
  | error e => simp
  | ok message => simp [mapped, exactProofs, JoinSplitAuthorization.AuthorizationView.materialize]

private theorem plan_eq_collect (sha : Sha) (blake : Blake) (prepared : Prepared)
    (projection : MixedBlockProjection.Projection) :
    plan sha blake prepared projection = (targets projection).bind (collectM (m := Id) (derive sha blake prepared)) := by
  have same := funext (build_eq_derive sha blake prepared)
  unfold plan buildM
  rw [same]
  cases targets projection <;> rfl

/-- Constructive completeness on the original wire source, with no witness,
proof validity, signature validity, or matching receipt assumed. -/
theorem plan_completeWith {sourceSha sourceBlake cursor projection} (sha : Sha) (blake : Blake)
    (prepared : Prepared) (source : MixedBlockProjection.Source sourceSha sourceBlake cursor projection) :
    ∃ inventory, plan sha blake prepared projection = .ok inventory := by
  have wire := SproutSource.mixed_wire source
  have members (view : Supported.View) (mem : view ∈ projection.view.transactions) :
      Supported.ViewWireSpec view.cursor view view.next := by
    obtain ⟨index, atIndex⟩ := List.getElem?_of_mem mem
    exact (wire.transaction_at atIndex).1
  obtain ⟨results, built⟩ := targets_progress projection.view.transactions 0 members
  have all (target : Target) (mem : target ∈ results) : ∃ record, derive sha blake prepared target = .ok record := by
    obtain ⟨_, _, _, _, auth⟩ := (targetsFrom_members built target).mp mem
    obtain ⟨message, computed⟩ := signing_progress sha blake prepared.era target auth
    refine ⟨⟨makeAuthorization prepared target (target.authorization.materialize target.view.bytes) message,
      exactProofs blake prepared target⟩, ?_⟩
    simp [derive, computed]
  obtain ⟨inventory, ok, _⟩ := collect_ok results all
  exact ⟨inventory, by rw [plan_eq_collect]; simp [targets, built, ok]⟩

theorem plan_complete {sha blake cursor projection} (prepared : Prepared)
    (source : MixedBlockProjection.Source sha blake cursor projection) :
    ∃ inventory, plan sha blake prepared projection = .ok inventory :=
  plan_completeWith sha blake prepared source

theorem plan_authorizations {sha blake prepared projection inventory}
    (planned : plan sha blake prepared projection = .ok inventory) :
    ((targets projection).bind fun txs => txs.mapM fun tx => do
      let message ← signingMessage sha blake prepared.era tx
      pure (makeAuthorization prepared tx (tx.authorization.materialize tx.view.bytes) message)) =
      .ok (inventory.map TransactionCalls.authorization) := by
  rw [plan_eq_collect] at planned
  cases made : targets projection with
  | error => simp [made] at planned
  | ok targets =>
    simp only [made, Except.bind] at planned ⊢
    clear made
    induction targets generalizing inventory with
    | nil => cases planned; rfl
    | cons t ts ih =>
      cases message : signingMessage sha blake prepared.era t with
      | error => simp [collectM, derive, message] at planned
      | ok digest =>
        cases tail : collectM (m := Id) (derive sha blake prepared) ts with
        | error => simp [collectM, derive, message, tail] at planned
        | ok rows =>
          have same : _ :: rows = inventory := Except.ok.inj (by
            simpa only [collectM, derive, message, tail, Except.map, bind, pure] using planned)
          subst inventory
          rw [List.mapM_cons, ih tail, message]
          rfl

theorem plan_signatureRevision {sha blake prepared projection inventory}
    (planned : plan sha blake prepared projection = .ok inventory)
    {tx} (member : tx ∈ inventory) :
    tx.authorization.input.revision = signatureRevision prepared.era := by
  rw [plan_eq_collect] at planned
  cases built : targets projection with
  | error => simp [built] at planned
  | ok found =>
    rw [built] at planned
    obtain ⟨target, _, computed⟩ := (collect_relation planned).1 tx member
    cases digest : signingMessage sha blake prepared.era target with
    | error => simp [derive, digest] at computed
    | ok message =>
      have same : (⟨makeAuthorization prepared target
          (target.authorization.materialize target.view.bytes) message,
          exactProofs blake prepared target⟩ : TransactionCalls) = tx := by
        simpa [derive, digest] using computed
      subst tx
      rfl

/-- Exact source selection of an accepted transaction call and its ordered
proof inventory (including multiplicity, even when two proofs have equal bytes). -/
theorem transaction_source {sha blake prepared projection inventory tx}
    (planned : plan sha blake prepared projection = .ok inventory) (selected : tx ∈ inventory) :
    ∃ target message, target.At projection.view.transactions 0 ∧
      signingMessage sha blake prepared.era target = .ok message ∧
      tx.authorization = makeAuthorization prepared target (target.authorization.materialize target.view.bytes) message ∧
      tx.proofs = exactProofs blake prepared target := by
  rw [plan_eq_collect] at planned
  cases built : targets projection with
  | error e => simp [built] at planned
  | ok found =>
    rw [built] at planned
    obtain ⟨target, mem, computed⟩ := (collect_relation planned).1 tx selected
    cases digest : signingMessage sha blake prepared.era target with
    | error e => simp [derive, digest] at computed
    | ok message =>
      have same : (⟨makeAuthorization prepared target
          (target.authorization.materialize target.view.bytes) message,
          exactProofs blake prepared target⟩ : TransactionCalls) = tx := by
        simpa [derive, digest] using computed
      subst tx
      exact ⟨target, message, (targetsFrom_members built target).mp mem, digest, rfl, rfl⟩

private theorem targets_indices_nodup {views start selected}
    (ok : targetsFrom start views = .ok selected) : (selected.map Target.txIndex).Nodup := by
  induction views generalizing start selected with
  | nil => cases ok; simp
  | cons view rest ih =>
    cases chosen : TransactionView.select view with
    | none => exact ih (by simpa [targetsFrom, chosen] using ok)
    | some target =>
      cases empty : target.isEmpty with
      | true => exact ih (by simpa [targetsFrom, chosen, empty] using ok)
      | false =>
        cases authorization : target.authorization with
        | none => simp [targetsFrom, chosen, empty, authorization] at ok
        | some a =>
          cases tail : targetsFrom (start + 1) rest with
          | error e => simp [targetsFrom, chosen, empty, authorization, tail] at ok
          | ok targets =>
            have eq : (⟨start, target, a⟩ : Target) :: targets = selected := by
              simpa [targetsFrom, chosen, empty, authorization, tail] using ok
            rw [← eq, List.map_cons, List.nodup_cons]
            refine ⟨?_, ih tail⟩
            intro mem
            obtain ⟨other, hit, index⟩ := List.mem_map.mp mem
            obtain ⟨_, later, _, _, _⟩ := (targetsFrom_members tail other).mp hit
            change other.txIndex = start at index
            omega

private theorem authorization_indices {sha blake prepared targets inventory}
    (ok : collectM (m := Id) (derive sha blake prepared) targets = .ok inventory) :
    inventory.map (fun tx => tx.authorization.job.txIndex) = targets.map Target.txIndex := by
  induction targets generalizing inventory with
  | nil => cases ok; rfl
  | cons target targets ih =>
    cases digest : signingMessage sha blake prepared.era target with
    | error e => simp [collectM, derive, digest] at ok
    | ok message =>
      cases tail : collectM (m := Id) (derive sha blake prepared) targets with
      | error e => simp [collectM, derive, digest, tail] at ok
      | ok rest =>
        have same :
            (⟨makeAuthorization prepared target (target.authorization.materialize target.view.bytes) message,
              exactProofs blake prepared target⟩ : TransactionCalls) :: rest = inventory := by
          exact Except.ok.inj (by simpa only [collectM, derive, digest, tail, Except.map, bind, pure] using ok)
        rw [← same]
        simp only [List.map_cons, makeAuthorization, makeJob, baseJob, ih tail]

/-- There is one signature operation per supported original transaction with
a nonempty JoinSplit list, irrespective of how many proof rows it contains,
and none for an empty list. Equality of raw signatures does not identify
two transaction ordinals. -/
theorem plan_authorization_count {sha blake prepared projection inventory}
    (planned : plan sha blake prepared projection = .ok inventory) (index : Nat) :
    let selected := ∃ target : Target, target.txIndex = index ∧ target.At projection.view.transactions 0
    let count := (inventory.map (fun tx => tx.authorization.job.txIndex)).count index
    (count = 1 ↔ selected) ∧ (count = 0 ↔ ¬ selected) := by
  rw [plan_eq_collect] at planned
  cases built : targets projection with
  | error e => simp [built] at planned
  | ok selected =>
    simp only [built, Except.bind] at planned
    have mem : index ∈ selected.map Target.txIndex ↔
        ∃ target : Target, target.txIndex = index ∧ target.At projection.view.transactions 0 := by
      simp only [List.mem_map, targetsFrom_members built]
      exact ⟨fun ⟨t, atSource, same⟩ => ⟨t, same, atSource⟩,
        fun ⟨t, same, atSource⟩ => ⟨t, atSource, same⟩⟩
    dsimp only
    rw [authorization_indices planned, (targets_indices_nodup built).count]
    by_cases h : index ∈ selected.map Target.txIndex
    · simp [h, mem.mp h]
    · have none := mt mem.mpr h
      simp [h, none]

private theorem selected_descriptions (view : TransactionView) :
    SproutSource.descriptions view.supported = view.descriptions := by
  cases view <;> rfl

/-- Every checked proof row uses the same original selection as the anchor
trace and global monetary fold, not an ordinal supplied by the verifier. -/
theorem proof_source {sha blake prepared projection inventory tx row}
    (planned : plan sha blake prepared projection = .ok inventory) (selected : tx ∈ inventory)
    (rowSelected : row ∈ tx.proofs) :
    row.site ∈ SproutSource.fromOriginal projection ∧
      row.input.inputs = logicalInputs row.site.description row.hSig ∧
      row.job.kind = proofKind row.input.revision ∧ row.job.txIndex = row.site.txIndex ∧
      row.job.joinSplitIndex = row.site.joinSplitIndex ∧ row.job.txIndex = tx.authorization.job.txIndex := by
  obtain ⟨target, message, ⟨index, ordinal, atView, _, _⟩, _, auth, proofs⟩ := transaction_source planned selected
  rw [proofs] at rowSelected
  obtain ⟨⟨description, jsIndex⟩, mem, rfl⟩ := List.mem_map.mp rowSelected
  have indexed := List.mem_zipIdx_iff_getElem?.mp mem
  have site : SproutSource.SourceSite projection.view
      ⟨target.txIndex, jsIndex, description⟩ :=
    ⟨target.view.supported, by simpa [ordinal] using atView, by simpa [selected_descriptions] using indexed⟩
  rw [auth]
  exact ⟨SproutSource.mem_fromOriginal_iff.mpr site, rfl, rfl, rfl, rfl, rfl⟩

private theorem choose_description {view : Supported.View} {description : SproutSource.Description}
    {index : Nat} (selected : (SproutSource.descriptions view)[index]? = some description) :
    ∃ choice : TransactionView, choice.supported = view ∧ choice.isEmpty = false ∧
      choice.descriptions[index]? = some description := by
  cases view with
  | legacy v =>
    cases v with
    | v1 => simp [SproutSource.descriptions] at selected
    | effectiveV2 v =>
      refine ⟨.effectiveV2 v, rfl, ?_, selected⟩
      cases joins : v.joinSplits <;> simp [TransactionView.isEmpty, SproutSource.descriptions, joins] at selected ⊢
  | v3 v =>
    refine ⟨.v3 v, rfl, ?_, selected⟩
    cases joins : v.joinSplits <;> simp [TransactionView.isEmpty, SproutSource.descriptions, joins] at selected ⊢
  | v4 v =>
    refine ⟨.v4 v, rfl, ?_, selected⟩
    cases joins : v.joinSplits <;> simp [TransactionView.isEmpty, SproutSource.descriptions, joins] at selected ⊢
  | v5 | v6 => simp [SproutSource.descriptions] at selected

/-- Select the planned call belonging to any original JoinSplit slot. The
original-source wire interpretation is independent of the interpretation
used to calculate authorization messages and instances. -/
theorem select_source {sourceSha sourceBlake sha blake cursor projection prepared inventory site}
    (source : MixedBlockProjection.Source sourceSha sourceBlake cursor projection)
    (planned : plan sha blake prepared projection = .ok inventory)
    (selected : site ∈ SproutSource.fromOriginal projection) :
    ∃ tx ∈ inventory, ∃ row ∈ tx.proofs, row.site = site := by
  obtain ⟨view, atTx, atDescription⟩ := SproutSource.mem_fromOriginal_iff.mp selected
  obtain ⟨choice, supported, nonempty, atJS⟩ := choose_description atDescription
  have wire := (SproutSource.mixed_wire source).transaction_at atTx
  have atChosen : projection.view.transactions[site.txIndex]? = some choice.supported := by
    simpa only [supported] using atTx
  obtain ⟨auth, authAt⟩ := auth_present_of_wire (by simpa only [supported] using wire.1) nonempty
  let target : Target := ⟨site.txIndex, choice, auth⟩
  have targetAt : target.At projection.view.transactions 0 := ⟨site.txIndex, by simp [target], atChosen, nonempty, authAt⟩
  rw [plan_eq_collect] at planned
  cases built : targets projection with
  | error e => simp [built] at planned
  | ok selectedTargets =>
    rw [built] at planned
    have member := (targetsFrom_members built target).mpr targetAt
    obtain ⟨tx, txMem, result⟩ := (collect_relation planned).2 target member
    cases messageAt : signingMessage sha blake prepared.era target with
    | error e => simp [derive, messageAt] at result
    | ok message =>
      have same : (⟨makeAuthorization prepared target
          (target.authorization.materialize target.view.bytes) message,
          exactProofs blake prepared target⟩ : TransactionCalls) = tx := by
        simpa [derive, messageAt] using result
      subst tx
      have pair : (site.description, site.joinSplitIndex) ∈ target.view.descriptions.zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr atJS
      exact ⟨_, txMem, _, List.mem_map_of_mem pair, by cases site; rfl⟩

/-- The selected authorization exposes the original key, original signature
and the version-specific independent signing relation for its exact digest. -/
theorem authorization_source {sourceSha sourceBlake sha blake prepared cursor projection inventory tx}
    (source : MixedBlockProjection.Source sourceSha sourceBlake cursor projection)
    (planned : plan sha blake prepared projection = .ok inventory) (selected : tx ∈ inventory) :
    ∃ view : TransactionView,
      projection.view.transactions[tx.authorization.job.txIndex]? = some view.supported ∧
      view.authorization = some tx.authorization.authorization ∧
      tx.authorization.input.key = tx.authorization.authorization.publicKey.extract cursor.bytes ∧
      tx.authorization.input.signature = tx.authorization.authorization.signature.extract cursor.bytes ∧
      SigningSource sha blake prepared.era view tx.authorization.input.message := by
  obtain ⟨target, message, ⟨index, ordinal, atView, _, authorized⟩, digest, auth, _⟩ :=
    transaction_source planned selected
  have wire := (SproutSource.mixed_wire source).transaction_at atView
  have signed := (signingMessage_source sha blake prepared.era target wire.1 message).mp digest
  obtain ⟨_, bytes, _, _⟩ := wire
  rw [auth]
  have atTarget : projection.view.transactions[target.txIndex]? = some target.view.supported := by
    simpa [ordinal] using atView
  refine ⟨target.view, atTarget, authorized, ?_, ?_, signed⟩
  · show target.authorization.publicKey.extract target.view.bytes = _
    rw [TransactionView.bytes, bytes]
    rfl
  · show target.authorization.signature.extract target.view.bytes = _
    rw [TransactionView.bytes, bytes]
    rfl

/-- Every part of the proof instance refers to the same original proof span,
transaction key and digest. The exact proof bytes are not normalized. -/
theorem proof_bytes_source {sourceSha sourceBlake sha blake prepared cursor projection inventory tx row}
    (source : MixedBlockProjection.Source sourceSha sourceBlake cursor projection)
    (planned : plan sha blake prepared projection = .ok inventory) (selected : tx ∈ inventory)
    (rowSelected : row ∈ tx.proofs) :
    ∃ first last, row.site.description.Wire first last ∧ first.bytes = cursor.bytes ∧
      row.proofSpan = Description.proofSpan row.site.description ∧
      row.input.proof = row.proofSpan.extract cursor.bytes ∧
      row.input.revision = Description.revision row.site.description ∧
      row.input.keySha256 = keySha256 row.input.revision ∧
      row.hSigMessage = messageFor tx.authorization.input.key row.site.description ∧
      row.hSig = blake hSigPersonalization row.hSigMessage ∧
      row.publicBytes = row.input.inputs.packingBytes ∧
      row.input.packed = pack row.input.revision row.publicBytes := by
  have original := (proof_source planned selected rowSelected).1
  obtain ⟨target, message, ⟨_, _, atView, _, _⟩, _, auth, proofs⟩ := transaction_source planned selected
  have bytes := ((SproutSource.mixed_wire source).transaction_at atView).2.1
  obtain ⟨_, first, last, _, _, _, wire, same, _⟩ :=
    (SproutSource.mem_fromOriginal_iff.mp original).wire (SproutSource.mixed_wire source)
  rw [proofs] at rowSelected
  obtain ⟨⟨description, index⟩, _, rfl⟩ := List.mem_map.mp rowSelected
  rw [auth]
  simp only [makeProof, makeAuthorization, AuthorizationView.materialize, TransactionView.bytes, bytes]
  refine ⟨first, last, wire, same, ?_⟩
  repeat' constructor

end Zcash.Validation.Historical.JoinSplitPlan
