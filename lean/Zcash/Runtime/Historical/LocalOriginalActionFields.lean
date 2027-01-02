module

public import Zcash.Validation.Historical.ActionFailureOrder
import all Zcash.Validation.Historical.ActionAuthorizationExec
import all Zcash.Validation.Historical.Ironwood.LocalAuthorization

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalOriginalFailuresAction

open Zcash.Types Zcash.Encoding.Fields Zcash.Pools.Orchard.Statement
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open ActionAuthorization Ironwood.LocalAuthorization

/-- The decodable part of an original Action. Identity is represented by
ordinary bytes; whether its use in a particular role is valid is separate. -/
structure ActionEncoding (action : ActionView) : Prop where
  nullifier : action.nullifier.value < pallasQ
  cmx : action.cmx.value < pallasQ
  cv : ∃ cv, Point.Decodes action.cv cv
  rk : ∃ rk, Point.Decodes action.rk rk
  ephemeral : ∃ epk, Point.Decodes action.ephemeralKey epk

theorem ActionEncoding.ofDomain {row : ActionView} (source : ActionDomain row) : ActionEncoding row := by
  obtain ⟨rk,rkBytes,_⟩ := source.rk
  obtain ⟨epk,epkBytes,_⟩ := source.ephemeral
  exact ⟨source.nullifier,source.cmx,source.cv,⟨rk,rkBytes⟩,⟨epk,epkBytes⟩⟩

structure PlanEncoding (site : Occurrence) : Prop where
  anchor : site.tail.anchor.value < pallasQ
  signatures : site.component.actions.length = site.tail.actionSigs.length
  actions : ∀ action ∈ site.component.actions, ActionEncoding action
  digest : site.transaction.DigestDomain site.job.previousOutputs

theorem PlanEncoding.ofDomain {site : Occurrence} (source : PlanDomain site) : PlanEncoding site :=
  ⟨source.anchor,source.signatures,fun a mem => .ofDomain (source.actions a mem),source.digest⟩

/-- The exact identity exclusion, including only this row's fields that
precede it in the plan reader. An identity value commitment is admitted. -/
inductive ActionIdentity (row : ActionView) : PointRole → Prop where
  | spendKey : (∃ cv, Point.Decodes row.cv cv) → row.nullifier.value < pallasQ →
      Point.Decodes row.rk .identity → ActionIdentity row .spendKey
  | ephemeralKey : (∃ cv, Point.Decodes row.cv cv) → row.nullifier.value < pallasQ →
      (∃ rk, Point.Decodes row.rk rk ∧ rk ≠ .identity) → row.cmx.value < pallasQ →
      Point.Decodes row.ephemeralKey .identity → ActionIdentity row .ephemeralKey

/-- An original Action-field refusal has a valid prefix, exact physical
ordinal and an independent failure at the named role. No suffix, message,
proof or signature needs to be valid. -/
inductive FieldFailure (site : Occurrence) : PlanError → Prop where
  | identity {before row after role} : site.tail.anchor.value < pallasQ →
      site.component.actions = before ++ row :: after →
      (∀ a ∈ before, ActionDomain a) → ActionIdentity row role →
      FieldFailure site (.atAction before.length (.pointIdentity role))

theorem FieldFailure.invalidField {site cause} (failure : FieldFailure site cause) :
    cause.invalidField = true := by cases failure; rfl

private theorem ActionEncoding.cases {row : ActionView} (source : ActionEncoding row) :
    ActionDomain row ∨ ∃ role, ActionIdentity row role := by
  obtain ⟨rk,rkBytes⟩ := source.rk
  by_cases zero : rk = .identity
  · exact .inr ⟨_,.spendKey source.cv source.nullifier (zero ▸ rkBytes)⟩
  · obtain ⟨epk,epkBytes⟩ := source.ephemeral
    by_cases empty : epk = .identity
    · exact .inr ⟨_,.ephemeralKey source.cv source.nullifier ⟨rk,rkBytes,zero⟩ source.cmx (empty ▸ epkBytes)⟩
    · exact .inl ⟨source.nullifier,source.cmx,source.cv,⟨rk,rkBytes,zero⟩,⟨epk,epkBytes,empty⟩⟩

private theorem firstIdentity (actions : List ActionView) (encoding : ∀ a ∈ actions, ActionEncoding a) :
    (∀ a ∈ actions, ActionDomain a) ∨ ∃ before row after role, actions = before ++ row :: after ∧
      (∀ a ∈ before, ActionDomain a) ∧ ActionIdentity row role := by
  induction actions with
  | nil => exact .inl (by simp)
  | cons first later ih =>
    rcases (encoding first List.mem_cons_self).cases with good | ⟨role,bad⟩
    · rcases ih (fun a mem => encoding a (List.mem_cons_of_mem _ mem)) with accepted |
        ⟨before,row,after,role,ordered,earlier,bad⟩
      · exact .inl (fun a mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ good) (accepted a))
      · exact .inr ⟨first :: before,row,after,role,congrArg (first :: ·) ordered,
          fun a mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ good) (earlier a),bad⟩
    · exact .inr ⟨[],first,later,role,rfl,by simp,bad⟩

theorem PlanEncoding.cases {site : Occurrence} (encoding : PlanEncoding site) :
    PlanDomain site ∨ ∃ cause, FieldFailure site cause := by
  rcases firstIdentity site.component.actions encoding.actions with good | ⟨_,_,_,_,rows,earlier,bad⟩
  · exact .inl ⟨encoding.anchor,encoding.signatures,good,encoding.digest⟩
  · exact .inr ⟨_,.identity encoding.anchor rows earlier bad⟩

private theorem readPoint_identity {raw : Hash32} {role : PointRole}
    (key : Point.Decodes raw .identity) (restricted : role ≠ .valueCommitment) :
    readPoint Zcash.Validation.Historical.Pallas.decoder role raw = .error (.pointIdentity role) := by
  have decoded := (Zcash.Validation.Historical.Pallas.faithful raw Point.identity).mpr key
  have encoded : Point.identity.representation = raw := key
  simp [readPoint, decoded, encoded, restricted, Except.mapError, bind, Except.bind]

private theorem ActionIdentity.read {row role} (failure : ActionIdentity row role) (anchor : BaseField)
    (flags : UInt8) (restriction : Option Bool) (sig : Span) :
    buildAction Zcash.Validation.Historical.Pallas.decoder anchor flags restriction row sig =
      .error (.pointIdentity role) := by
  cases failure with
  | spendKey cv nf key =>
    obtain ⟨_, cv⟩ := cv
    obtain ⟨_, cvRead⟩ := readPoint_complete Zcash.Validation.Historical.Pallas.faithful .valueCommitment cv
      (fun h => False.elim (h rfl))
    obtain ⟨_, nfRead⟩ := readField_complete .nullifier nf
    simp [buildAction, cvRead, nfRead, readPoint_identity key (by decide : PointRole.spendKey ≠ .valueCommitment),
      bind, Except.bind]
  | ephemeralKey cv nf rk cmx key =>
    obtain ⟨_, cv⟩ := cv
    obtain ⟨_, rk, nonidentity⟩ := rk
    obtain ⟨_, cvRead⟩ := readPoint_complete Zcash.Validation.Historical.Pallas.faithful .valueCommitment cv
      (fun h => False.elim (h rfl))
    obtain ⟨_, nfRead⟩ := readField_complete .nullifier nf
    obtain ⟨_, rkRead⟩ := readPoint_complete Zcash.Validation.Historical.Pallas.faithful .spendKey rk
      (fun _ => nonidentity)
    obtain ⟨_, cmxRead⟩ := readField_complete .noteCommitment cmx
    simp [buildAction, cvRead, nfRead, rkRead, cmxRead,
      readPoint_identity key (by decide : PointRole.ephemeralKey ≠ .valueCommitment), bind, Except.bind]

private theorem buildRows_identity (anchor : BaseField) (flags : UInt8) (restriction : Option Bool)
    {before after : List ActionView} {row : ActionView} {role : PointRole} {signatures : List Span}
    (lengths : (before ++ row :: after).length = signatures.length)
    (earlier : ∀ a ∈ before, ActionDomain a) (failure : ActionIdentity row role) (start : Nat) :
    buildRows Zcash.Validation.Historical.Pallas.decoder anchor flags restriction
      (before ++ row :: after) signatures start =
      .error (.atAction (start + before.length) (.pointIdentity role)) := by
  induction before generalizing signatures start with
  | nil =>
    cases signatures with
    | nil => simp at lengths
    | cons sig rest => simp [buildRows, buildRows.go, failure.read anchor flags restriction sig,
        Except.mapError, bind, Except.bind]
  | cons first later ih =>
    cases signatures with
    | nil => simp at lengths
    | cons sig rest =>
      obtain ⟨_, passed⟩ := buildAction_complete Zcash.Validation.Historical.Pallas.faithful anchor flags
        restriction sig (earlier first List.mem_cons_self)
      have laterRead := ih (signatures := rest) (by simpa using lengths)
        (fun a mem => earlier a (List.mem_cons_of_mem _ mem)) (start + 1)
      change buildRows.go Zcash.Validation.Historical.Pallas.decoder anchor flags restriction (start + 1)
        (later ++ row :: after) rest = _ at laterRead
      have index : start + 1 + later.length = start + (first :: later).length := by simp; omega
      simp [buildRows, buildRows.go, passed, laterRead, index, Except.mapError, bind, Except.bind]

theorem FieldFailure.run {check full scope raw} {site : Occurrence} {cause}
    (failure : FieldFailure site cause) (original : site.Original scope.prepared scope.commitments.projection raw)
    (scheduled : site.job ∈ scope.prepared.jobs) :
    checkSite check full scope site.job scheduled = .error (.plan site.job cause) := by
  apply checkSite_occurrence_error original scheduled
  have refused : buildPlan Primitives.Pallas.group Zcash.Validation.Historical.Pallas.decoder Blake2b256.hash site =
      .error cause := by
    cases failure with
    | identity bounded ordered earlier bad =>
      obtain ⟨anchor, anchorRead⟩ := readField_complete .anchor bounded
      have lengths := original.signed_and_signatures.2.symm
      rw [ordered] at lengths
      have readRows := buildRows_identity anchor.val site.tail.flags
        (site.pool.crossAddress site.revision site.tail.flags) lengths earlier bad 0
      rw [← ordered] at readRows
      simp only [buildPlan, buildResolvedPlan, Occurrence.bundle, anchorRead, bind, Except.bind,
        readRows, Nat.zero_add, Except.map]
  unfold checkOccurrence
  split
  · rename_i err ran
    rw [refused] at ran
    cases ran
    rfl
  · rename_i plan ran
    rw [refused] at ran
    cases ran

/-- Control: a physically reached zero spend key is rejected at its own
ordinal even if this same row's ephemeral key would also be rejected. -/
theorem identitySpendKey_precedesEphemeral (sig : Span) :
    let row : ActionView := ⟨⟨0, 0⟩, Hash32.zero, Hash32.zero, Hash32.zero, Hash32.zero, Hash32.zero,
      ⟨0, 0⟩, ⟨0, 0⟩⟩
    ActionEncoding row ∧
      buildRows Zcash.Validation.Historical.Pallas.decoder 0 0 none [row] [sig] =
        .error (.atAction 0 (.pointIdentity .spendKey)) := by
  dsimp only
  have identity : Point.Decodes Hash32.zero .identity := by simp [Point.Decodes, Hash32.zero]
  have bounded : Hash32.zero.value < pallasQ := by decide
  have cv := (show ∃ p, Point.Decodes Hash32.zero p from ⟨.identity,identity⟩)
  refine ⟨⟨bounded,bounded,cv,cv,cv⟩,?_⟩
  exact buildRows_identity (before := []) (after := []) 0 0 none rfl (by simp)
    (.spendKey cv bounded identity) 0

end Zcash.Runtime.Historical.BranchProbe.LocalOriginalFailuresAction
