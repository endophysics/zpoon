module

public import Zcash.Runtime.Historical.LocalSaplingPointReadback
import all Zcash.Validation.Historical.SaplingGroth16.LocalV4
import all Zcash.Validation.Historical.RedJubjub.Route

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Types (Hash32)
open Zcash.Pools.Sapling.Statement (decodeBase)
open Zcash.Pools.Sapling.Statement.Jubjub (decodeWord)
open SaplingAuthorization (PointRole)

/-- Canonical encoding only: a decoded point may have small order. -/
def PointDecodable (raw : Hash32) : Prop := ∃ p, decodeWord raw = some p

/-- Representation prerequisites for the original V4 fields. The original
occurrence itself supplies its signing context. -/
structure LegacyDecisionFields (site : SaplingV4.Occurrence) : Prop where
  spends : ∀ s ∈ site.transaction.spends,
    (∃ a, decodeBase s.anchor = some a) ∧ PointDecodable s.cv ∧ PointDecodable s.rk
  outputs : ∀ o ∈ site.transaction.saplingOutputs,
    (∃ c, decodeBase o.cmu = some c) ∧ PointDecodable o.cv ∧ PointDecodable o.ephemeralKey

/-- Representation and signing-context prerequisites for the original modern
fields, without any non-small-order, signature, or proof requirement. -/
structure ModernDecisionFields (site : SaplingAuthorization.Occurrence) : Prop where
  spends : ∀ s ∈ site.component.spends,
    (∃ a, (site.component.anchor.map Prod.fst).bind decodeBase = some a) ∧
      PointDecodable s.cv ∧ PointDecodable s.rk
  outputs : ∀ o ∈ site.component.outputs,
    (∃ c, decodeBase o.cmu = some c) ∧ PointDecodable o.cv ∧ PointDecodable o.ephemeralKey
  digest : site.transaction.DigestDomain site.job.previousOutputs

private def FieldsResult {α} (read : Except SaplingAuthorization.Error α) : Prop :=
  (∃ out, read = .ok out) ∨ ∃ (role : PointRole) (i : Nat), read = .error (.pointAt role i .smallOrder)

private theorem pointPairCases {α : Type} {cv key : Hash32} {roleCV roleKey : PointRole} {i : Nat}
    {next : _ → _ → Except SaplingAuthorization.Error α}
    (cvEncoding : PointDecodable cv) (keyEncoding : PointDecodable key)
    (finish : ∀ p q, ∃ out, next p q = .ok out) :
    FieldsResult (do
      let p ← (RedJubjub.point cv).mapError (RedJubjub.locatePoint roleCV (some i))
      let q ← (RedJubjub.point key).mapError (RedJubjub.locatePoint roleKey (some i))
      next p q) := by
  obtain ⟨p, hp⟩ := cvEncoding
  cases hcv : RedJubjub.group.nonSmall p.val.val with
  | false => exact .inr ⟨roleCV, i, by simp [RedJubjub.point, hp, hcv, RedJubjub.locatePoint,
      Except.mapError, bind, Except.bind]⟩
  | true =>
    obtain ⟨q, hq⟩ := keyEncoding
    cases hkey : RedJubjub.group.nonSmall q.val.val with
    | false => exact .inr ⟨roleKey, i, by simp [RedJubjub.point, hp, hcv, hq, hkey,
        RedJubjub.locatePoint, Except.mapError, bind, Except.bind]⟩
    | true =>
      obtain ⟨out, ran⟩ := finish ⟨p.val.val, p.property, p.val.property, hcv⟩
        ⟨q.val.val, q.property, q.val.property, hkey⟩
      exact .inl ⟨out, by simpa [RedJubjub.point, hp, hcv, hq, hkey, Except.mapError,
        bind, Except.bind] using ran⟩

private theorem collectCases {R : α → β → Prop}
    {read : Nat → (row : α) → Except SaplingAuthorization.Error {i : β // R row i}}
    {rows : List α} (supported : ∀ i row, row ∈ rows → FieldsResult (read i row)) (start : Nat) :
    FieldsResult (RedJubjub.collect read start rows) := by
  induction rows generalizing start with
  | nil => exact .inl ⟨_, rfl⟩
  | cons row rest ih =>
    rcases supported start row List.mem_cons_self with ⟨x, checked⟩ | ⟨role, i, bad⟩
    · rcases ih (fun i r hr => supported i r (List.mem_cons_of_mem _ hr)) (start + 1) with
        ⟨tail, passed⟩ | ⟨role, i, bad⟩
      · refine .inl ⟨⟨x.val :: tail.val, .cons x.property tail.property⟩, ?_⟩
        simp [RedJubjub.collect, checked, passed, bind, Except.bind, pure, Except.pure]
      · exact .inr ⟨role, i, by simp [RedJubjub.collect, checked, bad, bind, Except.bind]⟩
    · exact .inr ⟨role, i, by simp [RedJubjub.collect, bad, bind, Except.bind]⟩

/-- The selected field pass either supplies original V4 rows, or reaches the
first small-order point in its actual Spend-then-Output order. -/
theorem LegacyDecisionFields.build_cases {site : SaplingV4.Occurrence}
    (supported : LegacyDecisionFields site) :
    (∃ fields, buildV4Fields site = .ok fields) ∨
    ∃ (role : PointRole) (i : Nat), buildV4Fields site = .error (.pointAt role i .smallOrder) ∧
      LegacyPointAt site role i .smallOrder := by
  have spends : FieldsResult (RedJubjub.collect readSpend 0 site.transaction.spends) := by
    apply collectCases
    intro i row mem
    obtain ⟨⟨a, anchor⟩, cv, rk⟩ := supported.spends row mem
    unfold readSpend
    apply pointPairCases cv rk
    intro p q
    refine ⟨⟨⟨a, p.val, row.nullifier, q.val⟩, anchor, p.property, rfl, q.property⟩, ?_⟩
    split
    · rename_i h
      rw [anchor] at h
      cases h
    · rename_i value found
      cases Option.some.inj (found.symm.trans anchor)
      rfl
  have outputs : FieldsResult (RedJubjub.collect readOutput 0 site.transaction.saplingOutputs) := by
    apply collectCases
    intro i row mem
    obtain ⟨⟨c, cmu⟩, cv, epk⟩ := supported.outputs row mem
    unfold readOutput
    apply pointPairCases cv epk
    intro p q
    refine ⟨⟨⟨p.val, c, q.val⟩, p.property, cmu, q.property⟩, ?_⟩
    split
    · rename_i h
      rw [cmu] at h
      cases h
    · rename_i value found
      cases Option.some.inj (found.symm.trans cmu)
      rfl
  rcases spends with ⟨ss, spent⟩ | ⟨role, i, spent⟩
  · rcases outputs with ⟨os, produced⟩ | ⟨role, i, produced⟩
    · let key := RedJubjub.group.bindingKey (ss.val.map (·.cv)) (os.val.map (·.cv)) site.balance
      refine .inl ⟨⟨⟨ss.val, os.val, key⟩, ss.property, os.property, rfl⟩, ?_⟩
      simp [buildV4Fields, spent, produced, bind, Except.bind, pure, Except.pure, key]
    · have failed : buildV4Fields site = .error (.pointAt role i .smallOrder) := by
        simp [buildV4Fields, spent, produced, bind, Except.bind]
      exact .inr ⟨role, i, failed, LegacyPointAt.of_error failed⟩
  · have failed : buildV4Fields site = .error (.pointAt role i .smallOrder) := by
      simp [buildV4Fields, spent, bind, Except.bind]
    exact .inr ⟨role, i, failed, LegacyPointAt.of_error failed⟩

/-- The selected modern pass has the same field alternatives. The signing
tree is needed only for a plan after all point checks pass. -/
theorem ModernDecisionFields.build_cases {site : SaplingAuthorization.Occurrence} {tree}
    (supported : ModernDecisionFields site) (message : SaplingAuthorization.signingTree site = .ok tree) :
    (∃ plan, RedJubjub.build site = .ok plan) ∨
    ∃ (role : PointRole) (i : Nat), RedJubjub.build site = .error (.pointAt role i .smallOrder) ∧
      ModernPointAt site role i .smallOrder := by
  have spends : FieldsResult (RedJubjub.collect
      (fun i row => RedJubjub.spend (site.component.anchor.map Prod.fst) row (some i)) 0 site.component.spends) := by
    apply collectCases
    intro i row mem
    obtain ⟨⟨a, anchor⟩, cv, rk⟩ := supported.spends row mem
    unfold RedJubjub.spend
    apply pointPairCases cv rk
    intro p q
    refine ⟨⟨⟨a, p.val, row.nullifier, q.val⟩, anchor, p.property, rfl, q.property⟩, ?_⟩
    split
    · rename_i h
      rw [anchor] at h
      cases h
    · rename_i value found
      cases Option.some.inj (found.symm.trans anchor)
      rfl
  have outputs : FieldsResult (RedJubjub.collect (fun i row => RedJubjub.output row (some i))
      0 site.component.outputs) := by
    apply collectCases
    intro i row mem
    obtain ⟨⟨c, cmu⟩, cv, epk⟩ := supported.outputs row mem
    unfold RedJubjub.output
    apply pointPairCases cv epk
    intro p q
    refine ⟨⟨⟨p.val, c, q.val⟩, p.property, cmu, q.property⟩, ?_⟩
    split
    · rename_i h
      rw [cmu] at h
      cases h
    · rename_i value found
      cases Option.some.inj (found.symm.trans cmu)
      rfl
  rcases spends with ⟨ss, spent⟩ | ⟨role, i, spent⟩
  · rcases outputs with ⟨os, produced⟩ | ⟨role, i, produced⟩
    · let key := RedJubjub.group.bindingKey (ss.val.map (·.cv)) (os.val.map (·.cv)) site.balance
      refine .inl ⟨⟨⟨⟨ss.val, os.val, key⟩, tree.eval Zcash.Primitives.Blake2b256.hash⟩,
        ⟨ss.property, os.property, rfl⟩, tree, message, rfl⟩, ?_⟩
      simp only [RedJubjub.build, spent, produced, bind, Except.bind]
      split
      · rename_i e h
        rw [message] at h
        cases h
      · rename_i actual found
        cases Except.ok.inj (found.symm.trans message)
        rfl
    · have failed : RedJubjub.build site = .error (.pointAt role i .smallOrder) := by
        simp [RedJubjub.build, spent, produced, bind, Except.bind]
      exact .inr ⟨role, i, failed, ModernPointAt.of_error failed⟩
  · have failed : RedJubjub.build site = .error (.pointAt role i .smallOrder) := by
      simp [RedJubjub.build, spent, bind, Except.bind]
    exact .inr ⟨role, i, failed, ModernPointAt.of_error failed⟩

end Zcash.Validation.Historical.SaplingGroth16
