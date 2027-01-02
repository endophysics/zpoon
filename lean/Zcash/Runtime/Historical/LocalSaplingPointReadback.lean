module

public import Zcash.Validation.Historical.SaplingGroth16.LocalV4
import all Zcash.Validation.Historical.SaplingGroth16.LocalV4
import all Zcash.Validation.Historical.RedJubjub.Route

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

attribute [local simp] bind Except.bind pure Except.pure throw throwThe MonadExceptOf.throw

open Zcash.Types (Hash32)
open SaplingAuthorization (PointRole PointIssue)
open Zcash.Pools.Sapling.Statement.Jubjub (decodeWord)

/-- The canonical point word is either undecodable or decodes to a point
that fails the selected non-small-order requirement. -/
def PointObligation (raw : Hash32) : PointIssue → Prop
  | .invalidEncoding => decodeWord raw = none
  | .smallOrder => ∃ p, decodeWord raw = some p ∧ RedJubjub.group.nonSmall p.val.val = false

private theorem collect_error {R : α → β → Prop} {read : Nat → (x : α) →
    Except SaplingAuthorization.Error {y : β // R x y}} {xs start e}
    (failed : RedJubjub.collect read start xs = .error e) :
    ∃ k x, xs[k]? = some x ∧ read (start+k) x = .error e := by
  induction xs generalizing start with
  | nil => cases failed
  | cons x xs ih =>
    cases first : read start x with
    | error err =>
      have eq : err = e := by simpa [RedJubjub.collect, first] using failed
      exact ⟨0,x,rfl,by simpa only [Nat.add_zero, eq] using first⟩
    | ok row =>
      cases tail : RedJubjub.collect read (start+1) xs with
      | error err =>
        have eq : err = e := by simpa [RedJubjub.collect, first, tail] using failed
        obtain ⟨k,y,found,bad⟩ := ih (eq ▸ tail)
        exact ⟨k+1,y,found,by simpa only [show start+(k+1) = start+1+k by omega] using bad⟩
      | ok _ => simp [RedJubjub.collect, first, tail] at failed

private theorem with_point {role i issue role' i' raw ε}
    {α : Type} {next : _ → Except SaplingAuthorization.Error α}
    (later : ∀ p, next p = .error (.pointAt role' i' issue) → ε)
    (failed : (do let p ← (RedJubjub.point raw).mapError (RedJubjub.locatePoint role (some i)); next p) =
      .error (.pointAt role' i' issue)) :
    (role' = role ∧ i' = i ∧ PointObligation raw issue) ∨ ε := by
  generalize eq : (RedJubjub.point raw).mapError (RedJubjub.locatePoint role (some i)) = checked at failed
  cases checked with
  | ok p => exact .inr (later p failed)
  | error e =>
    have same := Except.error.inj failed
    subst e
    cases parsed : decodeWord raw with
    | none =>
      obtain ⟨rfl,rfl,rfl⟩ : role = role' ∧ i = i' ∧ PointIssue.invalidEncoding = issue := by
        simpa [RedJubjub.point, parsed, Except.mapError, RedJubjub.locatePoint] using eq
      exact .inl ⟨rfl,rfl,parsed⟩
    | some p =>
      cases order : RedJubjub.group.nonSmall p.val.val with
      | true => simp [RedJubjub.point, parsed, order, Except.mapError] at eq
      | false =>
        obtain ⟨rfl,rfl,rfl⟩ : role = role' ∧ i = i' ∧ PointIssue.smallOrder = issue := by
          simpa [RedJubjub.point, parsed, order, Except.mapError, RedJubjub.locatePoint] using eq
        exact .inl ⟨rfl,rfl,p,parsed,order⟩

private theorem with_two_points {role₁ role₂ role i ordinal issue raw₁ raw₂}
    {α : Type} {next : _ → _ → Except SaplingAuthorization.Error α}
    (endNever : ∀ p q, next p q ≠ .error (.pointAt role ordinal issue))
    (failed : (do let p ← (RedJubjub.point raw₁).mapError (RedJubjub.locatePoint role₁ (some i))
                  let q ← (RedJubjub.point raw₂).mapError (RedJubjub.locatePoint role₂ (some i))
                  next p q) = .error (.pointAt role ordinal issue)) :
    ordinal = i ∧
      ((role = role₁ ∧ PointObligation raw₁ issue) ∨ (role = role₂ ∧ PointObligation raw₂ issue)) := by
  rcases with_point (ε := _) (fun _ later => with_point (ε := False) (fun p h => endNever _ p h) later) failed with
    ⟨rfl,rfl,bad⟩ | ⟨rfl,rfl,bad⟩ | impossible
  · exact ⟨rfl,.inl ⟨rfl,bad⟩⟩
  · exact ⟨rfl,.inr ⟨rfl,bad⟩⟩
  · exact impossible.elim

def SpendPointObligation (cv rk : Hash32) (role : PointRole) (issue : PointIssue) : Prop :=
  (role = .spendCv ∧ PointObligation cv issue) ∨ (role = .spendKey ∧ PointObligation rk issue)

def OutputPointObligation (cv pk : Hash32) (role : PointRole) (issue : PointIssue) : Prop :=
  (role = .outputCv ∧ PointObligation cv issue) ∨ (role = .ephemeralKey ∧ PointObligation pk issue)

/-- The failed representation at the actual Spend or Output field,
indexed separately from the transaction/job coordinate. -/
def LegacyPointAt (site : SaplingV4.Occurrence) (role : PointRole) (i : Nat) (issue : PointIssue) : Prop :=
  (∃ row, site.transaction.spends[i]? = some row ∧ SpendPointObligation row.cv row.rk role issue) ∨
  (∃ row, site.transaction.saplingOutputs[i]? = some row ∧ OutputPointObligation row.cv row.ephemeralKey role issue)

def ModernPointAt (site : SaplingAuthorization.Occurrence) (role : PointRole) (i : Nat) (issue : PointIssue) : Prop :=
  (∃ row, site.component.spends[i]? = some row ∧ SpendPointObligation row.cv row.rk role issue) ∨
  (∃ row, site.component.outputs[i]? = some row ∧ OutputPointObligation row.cv row.ephemeralKey role issue)

theorem LegacyPointAt.of_error {site role i issue}
    (failed : buildV4Fields site = .error (.pointAt role i issue)) : LegacyPointAt site role i issue := by
  unfold buildV4Fields at failed
  cases spends : RedJubjub.collect readSpend 0 site.transaction.spends with
  | error e =>
    have same : e = .pointAt role i issue := by simpa [spends] using failed
    obtain ⟨k,row,found,bad⟩ := collect_error (same ▸ spends)
    simp only [Nat.zero_add, readSpend] at bad
    obtain ⟨rfl,invalid⟩ := with_two_points (failed := bad) (fun _ _ h => by split at h <;> cases h)
    exact .inl ⟨row,found,invalid⟩
  | ok ss =>
    cases outputs : RedJubjub.collect readOutput 0 site.transaction.saplingOutputs with
    | error e =>
      have same : e = .pointAt role i issue := by simpa [spends, outputs] using failed
      obtain ⟨k,row,found,bad⟩ := collect_error (same ▸ outputs)
      simp only [Nat.zero_add, readOutput] at bad
      obtain ⟨rfl,invalid⟩ := with_two_points (failed := bad) (fun _ _ h => by split at h <;> cases h)
      exact .inr ⟨row,found,invalid⟩
    | ok _ => simp [spends, outputs] at failed

theorem ModernPointAt.of_error {site role i issue}
    (failed : RedJubjub.build site = .error (.pointAt role i issue)) : ModernPointAt site role i issue := by
  unfold RedJubjub.build at failed
  cases spends : RedJubjub.collect (fun i row => RedJubjub.spend (site.component.anchor.map Prod.fst) row (some i))
      0 site.component.spends with
  | error e =>
    have same : e = .pointAt role i issue := by simpa [spends] using failed
    obtain ⟨k,row,found,bad⟩ := collect_error (same ▸ spends)
    simp only [Nat.zero_add, RedJubjub.spend] at bad
    obtain ⟨rfl,invalid⟩ := with_two_points (failed := bad) (fun _ _ h => by split at h <;> cases h)
    exact .inl ⟨row,found,invalid⟩
  | ok ss =>
    cases outputs : RedJubjub.collect (fun i row => RedJubjub.output row (some i)) 0 site.component.outputs with
    | error e =>
      have same : e = .pointAt role i issue := by simpa [spends, outputs] using failed
      obtain ⟨k,row,found,bad⟩ := collect_error (same ▸ outputs)
      simp only [Nat.zero_add, RedJubjub.output] at bad
      obtain ⟨rfl,invalid⟩ := with_two_points (failed := bad) (fun _ _ h => by split at h <;> cases h)
      exact .inr ⟨row,found,invalid⟩
    | ok _ =>
      simp only [spends, outputs] at failed
      split at failed
      · rename_i e h
        have same : e = .pointAt role i issue := Except.error.inj failed
        subst e
        unfold SaplingAuthorization.signingTree at h
        split at h <;> (unfold Except.mapError at h; split at h <;> cases h)
      · cases failed

end Zcash.Validation.Historical.SaplingGroth16
