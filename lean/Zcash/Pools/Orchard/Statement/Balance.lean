module

public import Zcash.Pools.Orchard.Statement.Spec

@[expose] public section

namespace Zcash.Pools.Orchard.Statement

open Zcash.Types
open Zcash.Pools.Orchard.Historical (CircuitRevision)

/-- Exact, ordered correspondence, with neither omitted nor surplus rows. -/
inductive OrderedActions {α β : Type} (rel : α → β → Prop) : List α → List β → Prop where
  | nil : OrderedActions rel [] []
  | cons {x y xs ys} : rel x y → OrderedActions rel xs ys → OrderedActions rel (x :: xs) (y :: ys)

theorem OrderedActions.length_eq {α β : Type} {rel : α → β → Prop} {xs ys}
    (h : OrderedActions rel xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

abbrev BundleOpenings (g : GroupOps) (commitments : List Point) (ws : List AuxiliaryInputs) : Prop :=
  OrderedActions (fun cv w => cv = g.commit w.rcv.toScalar w.net) commitments ws

theorem BundleOpenings.of_actionRelations {g p revision inputs ws}
    (h : OrderedActions (ActionRelation g p revision) inputs ws) :
    BundleOpenings g (inputs.map PublicInputs.cv) ws := by
  induction h with
  | nil => exact .nil
  | cons head _ tail => exact .cons head.valueCommitmentIntegrity tail

/-- This package supplies no soundness premise for the insecure historical
verifier. The intended relation and instance construction still cover it. -/
inductive KnowledgeRevision : CircuitRevision → Prop where
  | fixed : KnowledgeRevision .fixedPostNu62
  | postNu63 : KnowledgeRevision .postNu63

/-- A proof-system premise on the exact revision, ordered instances and single
aggregate payload. It is not a property of a receipt or a theorem about Halo2. -/
def ActionProofExtraction {Proof : Type} (g : GroupOps) (p : Primitives)
    (verifies : CircuitRevision → List (List BaseField) → Proof → Prop)
    (revision : CircuitRevision) (inputs : List PublicInputs) (proof : Proof) : Prop :=
  KnowledgeRevision revision ∧
  (verifies revision (inputs.map PublicInputs.instanceValues) proof →
    ∃ ws, OrderedActions (ActionRelation g p revision) inputs ws)

def totalNet (ws : List AuxiliaryInputs) : Int := (ws.map AuxiliaryInputs.net).sum

def totalRandomnessInt (ws : List AuxiliaryInputs) : Int := (ws.map fun w => (w.rcv.val : Int)).sum

def totalRandomness (ws : List AuxiliaryInputs) : Scalar := scalarOfInt (totalRandomnessInt ws)

def residual (ws : List AuxiliaryInputs) (b : Int) : Int := totalNet ws - b

@[simp] theorem totalNet_nil : totalNet [] = 0 := rfl
@[simp] theorem totalRandomness_nil : totalRandomness [] = 0 := scalarOfInt_zero

@[simp] theorem scalarBits_toScalar_eq (t : ScalarBits) : t.toScalar = scalarOfInt (t.val : Int) := by
  apply Fin.ext
  change t.val % pallasR = ((t.val : Int) % (pallasR : Int)).toNat
  rw [← Int.natCast_emod]
  rfl

theorem GroupLaws.addInterchange {g : GroupOps} (h : GroupLaws g) (a b c d : Point) :
    g.add (g.add a b) (g.add c d) = g.add (g.add a c) (g.add b d) := by
  rw [h.addAssoc a b (g.add c d), ← h.addAssoc b c d, h.addComm b c,
    h.addAssoc c b d, ← h.addAssoc a c (g.add b d)]

theorem GroupLaws.foldl_eq_add_sum {g : GroupOps} (h : GroupLaws g)
    (points : List Point) (acc : Point) :
    points.foldl g.add acc = g.add acc (g.sum points) := by
  induction points generalizing acc with
  | nil => exact (h.addIdentity acc).symm
  | cons p points ih =>
    change points.foldl g.add (g.add acc p) = g.add acc (g.add p (g.sum points))
    rw [ih, h.addAssoc]

theorem GroupLaws.sum_eq_foldl {g : GroupOps} (h : GroupLaws g) (points : List Point) :
    g.sum points = points.foldl g.add .identity := by
  rw [h.foldl_eq_add_sum, h.addComm, h.addIdentity]

theorem GroupLaws.commitAddInt {g : GroupOps} (h : GroupLaws g) (r₁ r₂ v₁ v₂ : Int) :
    g.commit (scalarOfInt (r₁ + r₂)) (v₁ + v₂) =
      g.add (g.commit (scalarOfInt r₁) v₁) (g.commit (scalarOfInt r₂) v₂) := by
  unfold GroupOps.commit
  rw [h.scaleIntAdd v₁ v₂, h.scaleIntAdd r₁ r₂, h.addInterchange]

theorem GroupLaws.commitZeroValue {g : GroupOps} (h : GroupLaws g) (r : Scalar) :
    g.commit r 0 = g.scale r g.randomnessBase := by
  unfold GroupOps.commit
  rw [scalarOfInt_zero, h.scaleZero, h.addComm, h.addIdentity]

/-- Algebraic readback of the exact fold of the selected pool's commitments. -/
theorem commitmentSum {g : GroupOps} {commitments ws} (laws : GroupLaws g)
    (openings : BundleOpenings g commitments ws) :
    g.sum commitments = g.commit (totalRandomness ws) (totalNet ws) := by
  induction openings with
  | nil =>
    change Point.identity = g.commit (totalRandomness []) (totalNet [])
    rw [totalRandomness_nil, totalNet_nil, laws.commitZeroValue, laws.scaleZero]
  | @cons cv w cvs ws head _ ih =>
    change g.add cv (g.sum cvs) = g.commit (totalRandomness (w :: ws)) (totalNet (w :: ws))
    rw [head, ih, scalarBits_toScalar_eq]
    exact (laws.commitAddInt (w.rcv.val : Int) (totalRandomnessInt ws) w.net (totalNet ws)).symm

/-- No balance premise is used. It is the residual, not the desired public
balance equation, that the Action openings supply to the binding key. -/
theorem bindingKey_residual {g : GroupOps} {commitments ws} (laws : GroupLaws g)
    (openings : BundleOpenings g commitments ws) (b : Int) :
    g.bindingKey commitments b = g.commit (totalRandomness ws) (residual ws b) := by
  have cancel : g.add (g.commit (totalRandomness ws) (residual ws b)) (g.commit 0 b) =
      g.commit (totalRandomness ws) (totalNet ws) := by
    rw [← scalarOfInt_zero, totalRandomness, ← laws.commitAddInt, Int.add_zero, residual, Int.sub_add_cancel]
  rw [GroupOps.bindingKey, commitmentSum laws openings, ← cancel, laws.addAssoc,
    laws.addNeg, laws.addIdentity]

def noteMax : Int := 2^64 - 1

def SignedBalance (b : Int) : Prop := -(2^63) ≤ b ∧ b ≤ 2^63 - 1

theorem SignedBalance.ofInt64 (b : Int64) : SignedBalance b.toInt :=
  ⟨b.le_toInt, Int.le_trans b.toInt_le (by decide)⟩

theorem AuxiliaryInputs.net_bounds (w : AuxiliaryInputs) : -noteMax ≤ w.net ∧ w.net ≤ noteMax := by
  have old := w.oldValue.toNat_lt
  have new := w.newValue.toNat_lt
  unfold noteMax AuxiliaryInputs.net
  omega

theorem totalNet_bounds (ws : List AuxiliaryInputs) :
    -((ws.length : Int) * noteMax) ≤ totalNet ws ∧ totalNet ws ≤ (ws.length : Int) * noteMax := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have bounds := w.net_bounds
    change -((↑(ws.length + 1) : Int) * noteMax) ≤ w.net + totalNet ws ∧
      w.net + totalNet ws ≤ (↑(ws.length + 1) : Int) * noteMax
    rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    omega

/-- The asymmetric sharp signed-wire bound, before contextual money limits.
The count is the actual commitment count, tied to the ordered opening list. -/
theorem residual_bounds {g : GroupOps} {commitments ws}
    (openings : BundleOpenings g commitments ws) (b : Int) (signed : SignedBalance b) :
    -((commitments.length : Int) * noteMax) - 2^63 + 1 ≤ residual ws b ∧
      residual ws b ≤ (commitments.length : Int) * noteMax + 2^63 := by
  have bounds := totalNet_bounds ws
  rw [openings.length_eq]
  unfold SignedBalance at signed
  unfold residual
  omega

theorem residual_no_wrap {g : GroupOps} {commitments ws}
    (openings : BundleOpenings g commitments ws) (b : Int) (count : commitments.length < 2^16)
    (signed : SignedBalance b) : -(pallasR : Int) < residual ws b ∧ residual ws b < pallasR := by
  have bounds := residual_bounds openings b signed
  have count' : (commitments.length : Int) ≤ 65535 := by omega
  have limit := Int.mul_le_mul_of_nonneg_right count' (by decide : 0 ≤ noteMax)
  have low : -(pallasR : Int) < -((65535 : Int) * noteMax) - 2^63 + 1 := by decide
  have high : (65535 : Int) * noteMax + 2^63 < pallasR := by decide
  omega

/-- A modular zero has a unique integer representative in (−m, m). The range
is essential: a nonzero multiple of m is otherwise a counterexample. -/
theorem int_eq_zero_of_emod_of_no_wrap {z modulus : Int}
    (lo : -modulus < z) (hi : z < modulus)
    (h : z % modulus = 0) : z = 0 := by
  by_cases znonneg : 0 ≤ z
  · rwa [Int.emod_eq_of_lt znonneg hi] at h
  · have eq : z % modulus = z + modulus := calc
      _ = (z + modulus) % modulus := by rw [Int.add_emod]; simp
      _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
    omega

theorem scalarOfInt_eq_zero_iff (z : Int) : scalarOfInt z = 0 ↔ z % (pallasR : Int) = 0 := by
  have nneg : 0 ≤ z % (pallasR : Int) := Int.emod_nonneg _ (by decide)
  constructor
  · intro h
    have v := congrArg Fin.val h
    change (z % (pallasR : Int)).toNat = 0 at v
    omega
  · intro h
    apply Fin.ext
    change (z % (pallasR : Int)).toNat = 0
    simp [h]

structure CommitmentOpening where
  randomness : Scalar
  value : Int

def CommitmentOpening.Opens (opening : CommitmentOpening) (g : GroupOps) (key : Point) : Prop :=
  key = g.commit opening.randomness opening.value

structure ZeroOpening (g : GroupOps) (key : Point) where
  randomness : Scalar
  opens : key = g.commit randomness 0

def ZeroOpening.opening {g key} (zero : ZeroOpening g key) : CommitmentOpening := ⟨zero.randomness, 0⟩

/-- Binding-signature extraction is separately assumed for the exact key,
common signing digest and signature bytes. It is not signature validity itself. -/
def BindingSignatureExtraction {Signature : Type} (g : GroupOps)
    (verifies : Point → Hash32 → Signature → Prop) (key : Point) (message : Hash32)
    (signature : Signature) : Prop :=
  verifies key message signature → Nonempty (ZeroOpening g key)

def residualOpening (ws : List AuxiliaryInputs) (b : Int) : CommitmentOpening :=
  ⟨totalRandomness ws, residual ws b⟩

structure DistinctValueOpenings (g : GroupOps) (key : Point) (first second : CommitmentOpening) : Prop where
  firstOpens : first.Opens g key
  secondOpens : second.Opens g key
  different : scalarOfInt first.value ≠ scalarOfInt second.value

/-- If the residual is nonzero modulo r, the two extracted resources give
explicit distinct-value openings of the exact same derived commitment. -/
theorem distinctOpenings_of_nonzero {g : GroupOps} {commitments ws} (laws : GroupLaws g)
    (openings : BundleOpenings g commitments ws) (b : Int)
    (zero : ZeroOpening g (g.bindingKey commitments b)) (different : scalarOfInt (residual ws b) ≠ 0) :
    DistinctValueOpenings g (g.bindingKey commitments b) (residualOpening ws b) zero.opening :=
  ⟨bindingKey_residual laws openings b, zero.opens, by simpa [residualOpening, ZeroOpening.opening]⟩

/-- Only openings obtained in this exact transcript, with this key and signing
message, are in scope. `obtained` associates evidence reported by the selected
extraction/reduction with its occurrence; it must not range over all abstract
openings. This is a finite-transcript security condition, not Pedersen injectivity. -/
def TranscriptNoEquivocation {Transcript : Type} (g : GroupOps)
    (obtained : Transcript → Point → Hash32 → CommitmentOpening → CommitmentOpening → Prop)
    (transcript : Transcript) (key : Point) (message : Hash32) : Prop :=
  ∀ first second, obtained transcript key message first second → ¬ DistinctValueOpenings g key first second

theorem conditionalBalance {Transcript : Type} {g : GroupOps} {commitments ws}
    {obtained : Transcript → Point → Hash32 → CommitmentOpening → CommitmentOpening → Prop}
    {transcript : Transcript} {message : Hash32} (laws : GroupLaws g)
    (openings : BundleOpenings g commitments ws) (b : Int) (count : commitments.length < 2^16)
    (signed : SignedBalance b) (zero : ZeroOpening g (g.bindingKey commitments b))
    (obtainedPair : obtained transcript (g.bindingKey commitments b) message (residualOpening ws b) zero.opening)
    (security : TranscriptNoEquivocation g obtained transcript (g.bindingKey commitments b) message) :
    b = totalNet ws := by
  have modular : scalarOfInt (residual ws b) = 0 := by
    by_cases eq : scalarOfInt (residual ws b) = 0
    · exact eq
    · exact (security _ _ obtainedPair (distinctOpenings_of_nonzero laws openings b zero eq)).elim
  have range := residual_no_wrap openings b count signed
  have eq := int_eq_zero_of_emod_of_no_wrap range.1 range.2 ((scalarOfInt_eq_zero_iff _).mp modular)
  unfold residual at eq
  omega

end Zcash.Pools.Orchard.Statement
