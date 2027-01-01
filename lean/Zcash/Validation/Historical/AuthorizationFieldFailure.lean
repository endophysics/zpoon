module

public import Zcash.Validation.Historical.ActionFailureOrder
public import Zcash.Validator.Historical.Cause
import all Zcash.Validation.Historical.ActionAuthorizationExec
import all Zcash.Validation.Historical.Ironwood.LocalAuthorization
import all Zcash.Validation.Historical.RedJubjub.Route
import all Zcash.Validation.Historical.SaplingGroth16.LocalV4
import all Zcash.Validation.Historical.SaplingGroth16.Route
import all Zcash.Validation.Historical.SaplingGroth16.Inventory

@[expose] public section

namespace Zcash.Validation.Historical.ActionAuthorization

open Zcash.Encoding.Fields Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Primitives.Historical (Job)
open Ironwood.LocalAuthorization

private theorem buildAction_identityKey {decoder : PointDecoder} (faithful : FaithfulPointDecoder decoder)
    (anchor : BaseField) (flags : UInt8) (restriction : Option Bool) (row : ActionView) (sig : Span)
    (cv : ∃ cv, Point.Decodes row.cv cv) (nf : row.nullifier.value < pallasQ)
    (rk : row.rk = Hash32.zero) :
    buildAction decoder anchor flags restriction row sig = .error (.pointIdentity .spendKey) := by
  obtain ⟨value, encoded⟩ := cv
  obtain ⟨_, valueRead⟩ := readPoint_complete faithful .valueCommitment encoded (fun h => False.elim (h rfl))
  obtain ⟨_, nullifierRead⟩ := readField_complete .nullifier nf
  have keyDecoded : decoder row.rk = .ok (some .identity) :=
    (faithful _ _).mpr (by simp [Point.Decodes, rk, Hash32.zero])
  have keyRead : readPoint decoder .spendKey row.rk = .error (.pointIdentity .spendKey) := by
    simp only [readPoint, keyDecoded, bind, Except.bind, Except.mapError]
    simp [rk, Hash32.zero]
  simp [buildAction, valueRead, nullifierRead, keyRead, bind, Except.bind]

private theorem buildRows_identityKey {decoder : PointDecoder} (faithful : FaithfulPointDecoder decoder)
    (anchor : BaseField) (flags : UInt8) (restriction : Option Bool)
    (before after : List ActionView) (earlier suffix : List Span) (row : ActionView) (sig : Span)
    (lengths : before.length = earlier.length) (passed : ∀ a ∈ before, ActionDomain a)
    (cv : ∃ cv, Point.Decodes row.cv cv) (nf : row.nullifier.value < pallasQ)
    (rk : row.rk = Hash32.zero) (start : Nat) :
    buildRows decoder anchor flags restriction (before ++ row :: after) (earlier ++ sig :: suffix) start =
      .error (.atAction (start + before.length) (.pointIdentity .spendKey)) := by
  induction before generalizing earlier start with
  | nil =>
    cases earlier with
    | nil => simp [buildRows, buildRows.go, buildAction_identityKey faithful anchor flags restriction row sig cv nf rk,
        Except.mapError, bind, Except.bind]
    | cons h t => simp at lengths
  | cons first remaining ih =>
    cases earlier with
    | nil => simp at lengths
    | cons firstSig rest =>
      obtain ⟨_, firstRead⟩ := buildAction_complete faithful anchor flags restriction firstSig (passed first (by simp))
      have later := ih rest (by simpa using lengths) (fun a mem => passed a (List.mem_cons_of_mem _ mem)) (start + 1)
      change buildRows.go decoder anchor flags restriction (start + 1) (remaining ++ row :: after)
        (rest ++ sig :: suffix) = _ at later
      have index : start + 1 + remaining.length = start + (first :: remaining).length := by simp; omega
      simp [buildRows, buildRows.go, firstRead, later, index, Except.mapError, bind, Except.bind]

/-- The selected original Action key has an independent identity encoding;
all earlier Actions, and the earlier value commitment and nullifier in this
row, satisfy the source domain. No later field, digest or proof is required. -/
theorem checkSite_identityKey {check full raw} {scope : MixedBlockValidation.Prepared} {source : Occurrence}
    (original : source.Original scope.prepared scope.commitments.projection raw)
    (scheduled : source.job ∈ scope.prepared.jobs)
    (before after : List ActionView) (earlier suffix : List Span) (row : ActionView) (sig : Span)
    (rows : source.component.actions = before ++ row :: after)
    (signatures : source.tail.actionSigs = earlier ++ sig :: suffix)
    (lengths : before.length = earlier.length) (passed : ∀ a ∈ before, ActionDomain a)
    (anchorOK : source.tail.anchor.value < pallasQ)
    (cv : ∃ cv, Point.Decodes row.cv cv) (nf : row.nullifier.value < pallasQ) (rk : row.rk = Hash32.zero) :
    checkSite check full scope source.job scheduled =
      .error (.plan source.job (.atAction before.length (.pointIdentity .spendKey))) := by
  apply checkSite_occurrence_error original scheduled
  have refused : buildPlan Primitives.Pallas.group Pallas.decoder Primitives.Blake2b256.hash source =
      .error (.atAction before.length (.pointIdentity .spendKey)) := by
    obtain ⟨anchor, anchorRead⟩ := readField_complete .anchor anchorOK
    have readRows := buildRows_identityKey Pallas.faithful anchor.val source.tail.flags
      (source.pool.crossAddress source.revision source.tail.flags) before after earlier suffix row sig
      lengths passed cv nf rk 0
    have originalRows : buildRows Pallas.decoder anchor.val source.tail.flags
        (source.pool.crossAddress source.revision source.tail.flags) source.component.actions source.tail.actionSigs =
        .error (.atAction before.length (.pointIdentity .spendKey)) := by
      rw [rows, signatures]
      simpa only [Nat.zero_add] using readRows
    simp only [buildPlan, buildResolvedPlan, Occurrence.bundle, anchorRead, bind, Except.bind, originalRows, Except.map]
  unfold checkOccurrence
  split
  · rename_i err ran
    rw [refused] at ran
    cases ran
    rfl
  · rename_i plan ran
    rw [refused] at ran
    cases ran

end Zcash.Validation.Historical.ActionAuthorization

namespace Zcash.Validation.Historical.RedJubjub

open Zcash.Types Zcash.Pools.Sapling.Statement
open SaplingAuthorization (PointIssue PointRole)

/-- Invalid encodings and represented small-order points are distinct source
facts; neither refers to a provider response or to the selected checker. -/
inductive InvalidOriginalPoint (raw : Hash32) : PointIssue → Prop where
  | encoding : (¬ ∃ p : Jubjub.Represented, p.val.Decodes raw) → InvalidOriginalPoint raw .invalidEncoding
  | smallOrder (p : Jubjub.Represented) : p.val.Decodes raw → group.nonSmall p.val = false →
      InvalidOriginalPoint raw .smallOrder

theorem InvalidOriginalPoint.read {raw issue} (invalid : InvalidOriginalPoint raw issue) (role : PointRole) (i : Nat) :
    (point raw).mapError (locatePoint role (some i)) = .error (.pointAt role i issue) := by
  cases invalid with
  | encoding no =>
    cases read : Jubjub.decodeWord raw with
    | none => simp [point, read, locatePoint, Except.mapError]
    | some decoded => exact (no ⟨decoded.val, decoded.property⟩).elim
  | smallOrder p encoded small =>
    have readback := Jubjub.decodeWord_complete p
    change p.val.representation = raw at encoded
    rw [encoded] at readback
    cases read : Jubjub.decodeWord raw with
    | none => simp [read] at readback
    | some decoded =>
      have equal : decoded.val = p := Option.some.inj (by simpa [read] using readback)
      simp [point, read, equal, small, locatePoint, Except.mapError]

end Zcash.Validation.Historical.RedJubjub

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Primitives Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open SaplingAuthorization (PointIssue SpendSource)

private theorem point_admitted {raw p} (source : SaplingAuthorization.Represented RedJubjub.group raw p) :
    RedJubjub.point raw = .ok ⟨p, source⟩ := by
  have encoded : p.representation = raw := source.encoding
  have read := Jubjub.decodeWord_complete ⟨p, source.valid⟩
  rw [encoded] at read
  unfold RedJubjub.point
  split
  · rename_i missing
    rw [missing] at read
    cases read
  · rename_i found hit
    rw [hit] at read
    have same := congrArg Subtype.val (Option.some.inj read)
    change found.val.val = p at same
    have admissible : RedJubjub.group.nonSmall found.val.val = true := same ▸ source.external
    simp only [dite_eq_left admissible, Except.ok.injEq]
    exact Subtype.ext same

private theorem collect_error {R : α → β → Prop} {read : Nat → (row : α) → Except ε {v : β // R row v}}
    {before after : List α} {row : α} {reason : ε} {start : Nat}
    (prior : ∀ a ∈ before, ∀ i, ∃ value, read i a = .ok value)
    (refused : read (start + before.length) row = .error reason) :
    RedJubjub.collect read start (before ++ row :: after) = .error reason := by
  induction before generalizing start with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at refused
    simp [RedJubjub.collect, refused, bind, Except.bind]
  | cons first later ih =>
    obtain ⟨_, accepted⟩ := prior first List.mem_cons_self start
    have next := ih (fun a mem => prior a (List.mem_cons_of_mem _ mem)) (start := start + 1)
    have atNext : start + 1 + later.length = start + (first :: later).length := by simp; omega
    simp [RedJubjub.collect, accepted, next (atNext ▸ refused), bind, Except.bind]

/-- The selected modern inventory stops at the original Spend key; no
signature, proof or later field has to be verified to derive the refusal. -/
theorem modernSpendKey_refuses (keys : Keys) (site : SaplingAuthorization.Occurrence)
    {before after : List WireV5.Spend.View} {row : WireV5.Spend.View} {issue : PointIssue}
    (rows : site.component.spends = before ++ row :: after)
    (earlier : ∀ a ∈ before, ∃ input, SpendSource RedJubjub.group (site.component.anchor.map Prod.fst) a input)
    (cv : ∃ value, SaplingAuthorization.Represented RedJubjub.group row.cv value)
    (invalid : RedJubjub.InvalidOriginalPoint row.rk issue) :
    checkOriginal keys site = .error (.signature (.fields site.job (.pointAt .spendKey before.length issue))) := by
  obtain ⟨_, admittedCv⟩ := cv
  have refused : RedJubjub.spend (site.component.anchor.map Prod.fst) row (some before.length) =
      .error (.pointAt .spendKey before.length issue) := by
    unfold RedJubjub.spend
    have accepted := point_admitted admittedCv
    rw [accepted, invalid.read .spendKey before.length]
    rfl
  have prefixRead : ∀ a ∈ before, ∀ i, ∃ value,
      RedJubjub.spend (site.component.anchor.map Prod.fst) a (some i) = .ok value := by
    intro a member i
    obtain ⟨input, valid⟩ := earlier a member
    have shared := valid.shared
    unfold RedJubjub.spend
    rw [point_admitted valid.cv, point_admitted valid.rk]
    simp only [Except.mapError, bind, Except.bind]
    split
    · rename_i absent
      rw [shared] at absent
      cases absent
    · exact ⟨_, rfl⟩
  have collect := collect_error (after := after) prefixRead (start := 0) (by simpa only [Nat.zero_add] using refused)
  have exactRows : RedJubjub.collect (fun i a => RedJubjub.spend (site.component.anchor.map Prod.fst) a (some i))
      0 site.component.spends = .error (.pointAt .spendKey before.length issue) := by
    rw [rows]
    exact collect
  have failed : RedJubjub.build site = .error (.pointAt .spendKey before.length issue) := by
    simp only [RedJubjub.build, exactRows, bind, Except.bind]
  simp [checkOriginal, checkInventory, RedJubjub.checkOriginal, failed, Except.mapError, bind, Except.bind]

/-- V4 uses per-Spend anchors and the same original point/ordinal distinction. -/
theorem legacySpendKey_refuses (keys : Keys) (site : SaplingV4.Occurrence)
    {before after : List WireV4.Spend.View} {row : WireV4.Spend.View} {issue : PointIssue}
    (rows : site.transaction.spends = before ++ row :: after)
    (earlier : ∀ a ∈ before, ∃ input, SaplingV4.SpendSource RedJubjub.group a input)
    (cv : ∃ value, SaplingAuthorization.Represented RedJubjub.group row.cv value)
    (invalid : RedJubjub.InvalidOriginalPoint row.rk issue) :
    checkOriginalV4 keys site = .error (.signature (.fields site.job (.pointAt .spendKey before.length issue))) := by
  obtain ⟨_, admittedCv⟩ := cv
  have refused : readSpend before.length row = .error (.pointAt .spendKey before.length issue) := by
    unfold readSpend
    have accepted := point_admitted admittedCv
    rw [accepted, invalid.read .spendKey before.length]
    rfl
  have prefixRead : ∀ a ∈ before, ∀ i, ∃ value, readSpend i a = .ok value := by
    intro a member i
    obtain ⟨input, valid⟩ := earlier a member
    have anchor := valid.anchor
    unfold readSpend
    rw [point_admitted valid.cv, point_admitted valid.rk]
    simp only [Except.mapError, bind, Except.bind]
    split
    · rename_i absent
      rw [anchor] at absent
      cases absent
    · exact ⟨_, rfl⟩
  have collect := collect_error (after := after) prefixRead (start := 0) (by simpa only [Nat.zero_add] using refused)
  have exactRows : RedJubjub.collect readSpend 0 site.transaction.spends =
      .error (.pointAt .spendKey before.length issue) := by
    rw [rows]
    exact collect
  have failed : buildV4Fields site = .error (.pointAt .spendKey before.length issue) := by
    simp only [buildV4Fields, exactRows, bind, Except.bind]
  simp [checkOriginalV4, failed, Except.mapError, bind, Except.bind]

end Zcash.Validation.Historical.SaplingGroth16


namespace Zcash.Validator.Historical

open Zcash.Chain.Historical Zcash.Primitives.Historical Zcash.Validation.Historical

theorem actionIdentity_public (job : Job) (i : Nat) :
    let cause := Branch.Failure.localAction (.plan job (.atAction i (.pointIdentity .spendKey)))
    (branchError cause).rejection = some cause ∧ branchSite cause = ⟨.action, some job.txIndex, some i⟩ :=
  ⟨rfl, rfl⟩


/-- The retained public error has the physical occurrence even before proof
or signature verification enters. -/
theorem saplingPoint_public (job : Job) (role : SaplingAuthorization.PointRole) (i : Nat)
    (issue : SaplingAuthorization.PointIssue) :
    let cause := Branch.localSaplingFailure (.authorization (.authorization job
      (.signature (.fields job (.pointAt role i issue)))))
    (branchError cause).rejection = some cause ∧ branchSite cause = ⟨.sapling, some job.txIndex, some i⟩ :=
  ⟨rfl, rfl⟩

end Zcash.Validator.Historical
