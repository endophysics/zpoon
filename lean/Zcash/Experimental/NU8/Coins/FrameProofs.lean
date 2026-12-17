module

public import Zcash.Experimental.NU8.Coins.FrameExec
public import Zcash.Transaction.Identity.V5.Properties
public import Zcash.Transaction.Identity.V6.Proofs
public import Zcash.Transaction.Digest.V7.Proofs
public import Zcash.Primitives.Blake2b256.Proofs
public import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Coins
open Zcash.Types Zcash.Encoding.Fields Zcash.Primitives.Blake2b256

attribute [local simp] bind pure throw Except.bind Except.pure Functor.map Except.map

/-- Source-bound frames use the exact old source relation or the V7 concrete
roots computation at the same occurrence, cursor, branch and resource budget. -/
def Original (p : Parameters) (x : Occurrence) (f : Frame) : Prop :=
  OriginalOld p x f ∨
    ∃ out : Zcash.Transaction.Digest.V7.Computed,
      modernFrameAt x.source = true ∧
      Zcash.Transaction.Digest.V7.Computation Model.hash (rootsQuery p x) out ∧
      f = ⟨x, digestPoint out.result.txid, .modern out.view out.result⟩

theorem Original.request {p x f} (h : Original p x f) : f.request = x := by
  rcases h with old | ⟨out, _, _, rfl⟩
  · cases old <;> rfl
  · rfl

/-- The cached roots are exactly those produced for this original occurrence;
they are not a second supplied digest or a separately decoded view. -/
theorem Original.modern {p x f v roots} (h : Original p x f)
    (body : f.body = .modern v roots) :
    ∃ out, Zcash.Transaction.Digest.V7.Computation Model.hash (rootsQuery p x) out ∧
      out.view = v ∧ out.result = roots ∧ f.txid = digestPoint out.result.txid := by
  rcases h with old | ⟨out, _, computed, rfl⟩
  · cases old <;> cases body
  · cases body
    exact ⟨out, computed, rfl, rfl, rfl⟩

/-- Creator identifiers preserve primitive digest order, without display reversal. -/
theorem digestPoint_wire (d : Digest) : (digestPoint d).toWireBytes = d.val :=
  Hash32.toWireBytes_ofWireBytes32 d.val d.property

/-- An old source cannot carry a per-site signing selection. -/
theorem OriginalOld.selection {p x f} (h : OriginalOld p x f) : x.selection = .all := by
  cases h with
  | v5 _ _ _ _ selection _ _ _ => exact selection
  | v6 _ _ _ _ selection _ _ _ _ => exact selection

/-- Both V7 personalized roots are bound to the independently selected epoch. -/
theorem Original.modern_epoch {p x f v roots} (h : Original p x f)
    (body : f.body = .modern v roots) :
    p.epoch ≠ 0 ∧ v.envelope.header.branch = p.epoch := by
  obtain ⟨out, computed, view, _, _⟩ := h.modern body
  have epoch := computed.epoch (epoch := p.epoch) rfl
  exact ⟨epoch.1, by simpa [view] using epoch.2.1⟩

private theorem concreteHash : hash = Model.hash :=
  funext fun p => funext (hash_eq_model p)

private theorem v5Source (c : Cursor) (v : Zcash.Transaction.V5.View) :
    Zcash.Transaction.V5.decodeExact c = .ok v ↔
      Zcash.Transaction.Identity.V5.ExactDigest Model.hash c
        (Zcash.Transaction.Identity.V5.digest hash v) v := by
  rw [← Zcash.Transaction.Identity.V5.decodeExact_independent_iff]
  rw [Zcash.Transaction.Identity.V5.decodeExact_view_iff, ← concreteHash]
  simp

private theorem v6Source (c : Cursor) (v : Zcash.Transaction.V6.View) :
    Zcash.Transaction.V6.decodeExact c = .ok v ↔
      Zcash.Transaction.Identity.V6.ExactDigest Model.hash c
        (Zcash.Transaction.Identity.V6.digest hash v) v := by
  rw [← Zcash.Transaction.Identity.V6.decodeExact_independent_iff]
  rw [Zcash.Transaction.Identity.V6.decodeExact_view_iff, ← concreteHash]
  simp

/-- Success is complete for the supported exact-source and resource domain,
and identifies the creator through the source-specific computed digest. -/
theorem readFrame_iff (p : Parameters) (x : Occurrence) (f : Frame) :
    readFrame p x = .ok f ↔ Original p x f := by
  constructor
  · intro run
    by_cases modern : modernFrameAt x.source = true
    · cases observed : Zcash.Transaction.Digest.V7.concrete (rootsQuery p x) with
      | error e => simp [readFrame, modern, observed, Except.bind, Except.mapError] at run
      | ok out =>
        have same : (⟨x, digestPoint out.result.txid, .modern out.view out.result⟩ : Frame) = f := by
          simpa [readFrame, modern, observed, Except.bind, Except.mapError, Except.pure] using run
        exact Or.inr ⟨out, modern, (Zcash.Transaction.Digest.V7.concrete_iff _ _).mp observed, same.symm⟩
    · have marker : modernFrameAt x.source = false := Bool.eq_false_iff.mpr modern
      by_cases budget : x.source.remaining ≤ p.budget
      · cases old5 : Zcash.Transaction.V5.decodeExact x.source with
        | ok v =>
          by_cases selection : x.selection = .all
          · by_cases epoch : p.epoch ≠ 0
            · by_cases branch : v.branchId.toNat = p.epoch
              · have same : (⟨x, digestPoint (Zcash.Transaction.Identity.V5.digest hash v).raw,
                    .old (.v5 (Zcash.Validation.Historical.V5Projection.fields v))⟩ : Frame) = f := by
                  simpa [readFrame, marker, budget, old5, selection, epoch, branch,
                    Except.bind, Except.pure] using run
                subst f
                exact Or.inl (.v5 v _ marker budget selection epoch branch ((v5Source _ _).mp old5))
              · simp [readFrame, marker, budget, old5, selection, epoch, branch,
                  Except.bind, Except.pure] at run
            · have zero : p.epoch = 0 := by simpa using epoch
              simp [readFrame, marker, budget, old5, selection, zero,
                Except.bind, Except.pure] at run
          · simp [readFrame, marker, budget, old5, selection, Except.bind, Except.pure] at run
        | error e =>
          cases old6 : Zcash.Transaction.V6.decodeExact x.source with
          | error e6 => simp [readFrame, marker, budget, old5, old6] at run
          | ok v =>
            by_cases selection : x.selection = .all
            · by_cases epoch : p.epoch ≠ 0
              · by_cases branch : v.branchId.toNat = p.epoch
                · have same : (⟨x, digestPoint (Zcash.Transaction.Identity.V6.digest hash v).raw,
                      .old (.v6 (Zcash.Validation.Historical.V6Projection.fields v))⟩ : Frame) = f := by
                    simpa [readFrame, marker, budget, old5, old6, selection, epoch, branch,
                      Except.bind, Except.pure] using run
                  have earlier : ¬ ∃ v5, Zcash.Transaction.V5.ViewWireSpec x.source v5
                      { x.source with position := x.source.limit } := by
                    rintro ⟨v5, source⟩
                    have decoded := (Zcash.Transaction.V5.decodeExact_view_iff _ _).mpr source
                    rw [old5] at decoded
                    cases decoded
                  subst f
                  exact Or.inl (.v6 v _ marker budget selection epoch branch earlier ((v6Source _ _).mp old6))
                · simp [readFrame, marker, budget, old5, old6, selection, epoch, branch,
                    Except.bind, Except.pure] at run
              · have zero : p.epoch = 0 := by simpa using epoch
                simp [readFrame, marker, budget, old5, old6, selection, zero,
                  Except.bind, Except.pure] at run
            · simp [readFrame, marker, budget, old5, old6, selection, Except.bind, Except.pure] at run
      · simp [readFrame, marker, budget, Except.bind, Except.pure] at run
  · intro original
    rcases original with old | ⟨out, marker, computed, rfl⟩
    · cases old with
      | v5 v id marker budget selection epoch branch source =>
        have idEq := source.2.canonical
        rw [← concreteHash] at idEq
        subst id
        have parsed := (v5Source _ _).mpr source
        simp [readFrame, marker, budget, parsed, selection, epoch, branch, Except.pure]
      | v6 v id marker budget selection epoch branch earlier source =>
        have idEq := source.2.canonical
        rw [← concreteHash] at idEq
        subst id
        have parsed := (v6Source _ _).mpr source
        cases old5 : Zcash.Transaction.V5.decodeExact x.source with
        | ok v5 =>
          exact False.elim (earlier ⟨v5, (Zcash.Transaction.V5.decodeExact_view_iff _ _).mp old5⟩)
        | error e =>
          simp [readFrame, marker, budget, old5, parsed, selection, epoch, branch, Except.pure]
    · have observed := (Zcash.Transaction.Digest.V7.concrete_iff _ _).mpr computed
      simp [readFrame, marker, observed, Except.bind, Except.mapError, Except.pure]

end Zcash.Experimental.NU8.Coins
