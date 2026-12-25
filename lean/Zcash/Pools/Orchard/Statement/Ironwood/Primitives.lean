import Zcash.Pools.Orchard.Statement.Ironwood.Correspondence
import Ironwood.Circuits.Specs.SinsemillaGenerators
import Ironwood.Circuits.Ecc.MulFixed.Certs.ValueCommitV
import Ironwood.Circuits.Ecc.MulFixed.Certs.ValueCommitR
import Ironwood.Circuits.Ecc.MulFixed.Certs.SpendAuthG
import Ironwood.Circuits.Ecc.MulFixed.Certs.NullifierK
import Ironwood.Circuits.Ecc.MulFixed.Certs.NoteCommitR
import Ironwood.Circuits.Ecc.MulFixed.Certs.CommitIvkR

namespace Zcash.Pools.Orchard.Statement.Ironwood

open Zcash.Pools.Orchard.Statement Zcash.Primitives.Pallas
open Zcash.Circuits (Fp Fq)
open Zcash.Circuits.Specs.Sinsemilla
open Zcash.Circuits.Ecc.MulFixed.Certs

/-- The SDK bases are identified as points, not only by group order. -/
theorem value_base : point group.valueBase = valueCommitV.point := by rfl
theorem random_base : point group.randomnessBase = valueCommitR.point := by rfl
theorem spend_base : point group.spendBase = spendAuthG.point := by rfl

/-- Contract for independently interpreted primitives. In particular these
are equations about all primitive calls, never assumptions about an Action,
a proof, a witness, an acceptance judgement or an opening. -/
structure Agreement (p : Primitives) (noteQ ivkQ merkleQ : Aff) (poseidon : Fp → Fp → Fp) : Prop where
  bases : p.ProtocolBases group
  K : point (p.groupHash "z.cash:Orchard" "K") = nullifierK.point
  poseidonHash : ∀ a b, toField (p.poseidon a b) = poseidon (toField a) (toField b)
  note : ∀ (r : Fq) (gd pk : Point) (v : UInt64) (rho psi : BaseField),
    (p.noteCommit (bits r) gd pk v rho psi).map point =
      (hashToPoint orchardGenerators.S noteQ
        (noteCommitChunks (point gd).x.val ((point gd).y.val % 2)
          (point pk).x.val ((point pk).y.val % 2) v.toNat rho.val psi.val)).map
        (fun b => b + r • noteCommitR)
  ivk : ∀ (r : Fq) (ak nk : BaseField), p.commitIvk (bits r) ak nk =
    (hashToPoint orchardGenerators.S ivkQ (commitIvkChunks ak.val nk.val)).map
      (fun b => ofField (b + r • commitIvkR).x)
  merkle : MerkleAgreement p orchardGenerators merkleQ

/-- Transport the partial computation itself. An undefined Sinsemilla hash
forces `none`, not an invented ordinary commitment or admission of a point. -/
theorem commitment_guard {c : Option Point} {q : Aff} {chunks : List Nat} {r : Fq}
    (agree : c.map point = (hashToPoint orchardGenerators.S q chunks).map (fun b => b + r • noteCommitR))
    {P : Aff → Prop} (guarded : HashGuarded orchardGenerators.S q chunks (fun b => P (b + r • noteCommitR))) :
    (∃ x, c = some x ∧ P (point x)) ∨ c = none := by
  cases c with
  | none => exact Or.inr rfl
  | some x =>
    refine Or.inl ⟨x, rfl, ?_⟩
    cases h : hashToPoint orchardGenerators.S q chunks with
    | none => simp [h] at agree
    | some b =>
      simp only [h, Option.map_some, Option.some.injEq] at agree
      rw [agree]
      exact guarded b h

theorem field_sum (a b : BaseField) : toField (baseOfNat (a.val + b.val)) = toField a + toField b := by
  rw [cast_base, Nat.cast_add]
  exact congrArg₂ (· + ·) (ZMod.natCast_zmod_val (toField a)) (ZMod.natCast_zmod_val (toField b))

variable {p : Primitives} {noteQ ivkQ merkleQ : Aff} {poseidon : Fp → Fp → Fp}

theorem Agreement.nullifier (agree : Agreement p noteQ ivkQ merkleQ poseidon)
    (nk rho psi : BaseField) (cm : Point) :
    toField (p.deriveNullifier group nk rho psi cm) =
      (point cm + ((poseidon (toField nk) (toField rho) + toField psi).val : Fq) • nullifierK).x := by
  let t := baseOfNat ((p.poseidon nk rho).val + psi.val)
  have ht : toField t = poseidon (toField nk) (toField rho) + toField psi :=
    (field_sum _ _).trans (congrArg (· + toField psi) (agree.poseidonHash nk rho))
  have bound : (toField t).val < CompElliptic.Fields.Pasta.PALLAS_SCALAR_CARD :=
    (ZMod.val_lt (toField t)).trans (by decide)
  unfold Primitives.deriveNullifier
  dsimp only
  rw [laws.addComm]
  change (point (group.add cm (group.scale t.canonicalScalar _))).x = _
  rw [point_add, point_scale, agree.K, ← ht]
  change (point cm + (toField t).val • nullifierK.point).x =
    (point cm + ((toField t).val : Fq).val • nullifierK.point).x
  rw [ZMod.val_natCast_of_lt bound]

theorem spend (rk ak : Point) (alpha : Fq)
    (h : point rk = alpha • spendAuthG + point ak) :
    rk = group.add ak (group.scale (bits alpha).toScalar group.spendBase) := by
  apply point_injective
  rw [laws.addComm, point_add, point_scale, bits_val, spend_base]
  exact h

private theorem unsigned {old new mag : Fp} (hn : new.val < 2 ^ 64) (hm : mag.val < 2 ^ 64)
    (eq : old - new = mag) : (old.val : Int) - new.val = mag.val := by
  have h : new.val + mag.val < CompElliptic.Fields.Pasta.PALLAS_BASE_CARD := by
    have hb : 2^64 + 2^64 < CompElliptic.Fields.Pasta.PALLAS_BASE_CARD := by decide
    omega
  have e := sub_eq_iff_eq_add'.mp eq
  rw [e, ZMod.val_add, Nat.mod_eq_of_lt h]
  omega

theorem scalar_signed (v : Int) : (scalarOfInt v).val = (v : Fq).val := by
  apply Int.ofNat_inj.mp
  rw [ZMod.val_intCast]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (pallasR : Int) ≠ 0))

/-- Both signs include zero. The two unsigned 64-bit bounds are the only
value bounds. The integer difference is never truncated to signed 64 bits. -/
theorem opening (cv : Point) (old new mag sign : Fp) (rcv : Fq)
    (ho : old.val < 2 ^ 64) (hn : new.val < 2 ^ 64) (hm : mag.val < 2 ^ 64)
    (eq : old - new = mag * sign)
    (signed : (sign = 1 ∧ point cv = (mag.val : Fq) • valueCommitV + rcv • valueCommitR) ∨
      (sign = -1 ∧ point cv = -(mag.val : Fq) • valueCommitV + rcv • valueCommitR)) :
    cv = group.commit (bits rcv).toScalar ((old.val : Int) - new.val) := by
  apply point_injective
  unfold GroupOps.commit
  rw [point_add, point_scale, point_scale, bits_val, random_base, value_base, scalar_signed]
  rcases signed with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [mul_one] at eq
    rw [unsigned hn hm eq, Int.cast_natCast]
    exact h
  · have rev : new - old = mag := by rw [← neg_sub, eq, mul_neg_one, neg_neg]
    rw [show (old.val : Int) - new.val = -(mag.val : Int) by
          rw [← unsigned ho hm rev, neg_sub], Int.cast_neg, Int.cast_natCast]
    exact h

end Zcash.Pools.Orchard.Statement.Ironwood
