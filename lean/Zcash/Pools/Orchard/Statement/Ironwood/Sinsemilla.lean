import Zcash.Pools.Orchard.Statement.Ironwood.Primitives
import Zcash.Pools.Orchard.Statement.Ironwood.SinsemillaTransport
import Zcash.Primitives.Sinsemilla.Concrete
import Zcash.Primitives.Pallas.GroupHash.Bases
import Ironwood.Circuits.Action.RealBases

namespace Zcash.Pools.Orchard.Statement.Ironwood.ConcreteSinsemilla

open Zcash.Pools.Orchard Zcash.Pools.Orchard.Statement
open Zcash.Primitives.Pallas (group ofField toField)
open Zcash.Primitives.Sinsemilla (Word chunks specialize tree blind)
open Zcash.Circuits (Fp Fq)
open Zcash.Circuits.Specs (K bitrange)
open Zcash.Circuits.Specs.Sinsemilla
  (chunksOf hashToPoint orchardGenerators noteCommitMessage noteCommitChunks
    commitIvkMessage commitIvkChunks merkleChunks merkleChunks_eq_chunksOf)
open Zcash.Circuits.Ecc.MulFixed (FixedBase)
open Zcash.Circuits.Ecc.MulFixed.Cert (pointOf)
open SinsemillaTransport (fold_point point_extract)

set_option maxRecDepth 8192 in
/-- Compare the two frozen tables once as data, without recomputing each lookup. -/
private theorem generatorLookup :
    (fun j => pointOf (Zcash.Primitives.Pallas.Generators.sData.getD j (0, 0))) =
      orchardGenerators.S := by rfl

theorem point_S (j : Word) :
    point (Zcash.Primitives.Pallas.Generators.S j) = orchardGenerators.S j.val := by
  rw [← generatorLookup]
  change point (Zcash.Primitives.Pallas.Generators.S j) =
    pointOf (Zcash.Primitives.Pallas.Generators.sData.getD j.val (0, 0))
  rw [← Zcash.Primitives.Pallas.Generators.S_coordinates j]
  apply Zcash.Circuits.Point.ext_coords
  exact Prod.ext (ZMod.natCast_zmod_val _).symm (ZMod.natCast_zmod_val _).symm

theorem hashToPoint_eq (d : Zcash.Primitives.Sinsemilla.Domain) (msg : BitVec n)
    (bound : n ≤ Zcash.Primitives.Sinsemilla.maxBits) :
    (Zcash.Primitives.Sinsemilla.hashToPoint d.label msg).map (Option.map point) =
      .ok (hashToPoint orchardGenerators.S (point d.initial) ((chunks msg).map Fin.val)) := by
  rw [Zcash.Primitives.Sinsemilla.hashToPoint_eq d msg bound]
  exact congrArg Except.ok (fold_point point_S d.initial (chunks msg))

theorem point_noteQ : point Zcash.Primitives.Pallas.Generators.noteQ =
    Zcash.Circuits.Action.noteQ := rfl

theorem point_ivkQ : point Zcash.Primitives.Pallas.Generators.ivkQ =
    Zcash.Circuits.Action.ivkQ := rfl

theorem point_merkleQ : point Zcash.Primitives.Pallas.Generators.merkleQ =
    Zcash.Circuits.Action.merkleQ := rfl

theorem point_noteCommitR : point Zcash.Primitives.Pallas.Generators.noteCommitR =
    Zcash.Circuits.Ecc.MulFixed.Certs.noteCommitR.point := rfl

theorem point_commitIvkR : point Zcash.Primitives.Pallas.Generators.commitIvkR =
    Zcash.Circuits.Ecc.MulFixed.Certs.commitIvkR.point := rfl

theorem point_nullifierK : point Zcash.Primitives.Pallas.Generators.nullifierK =
    Zcash.Circuits.Ecc.MulFixed.Certs.nullifierK.point := rfl

/-- The arithmetic decomposition used by the circuit counts the same
little-endian chunks, including the zero-padded final chunk. -/
theorem chunks_nat (msg : BitVec n) :
    (chunks msg).map Fin.val = chunksOf msg.toNat ((n + 9) / 10) := by
  simp only [chunks, List.map_map, chunksOf, Function.comp_def, bitrange, K]
  rfl

private theorem append_toNat (hi : BitVec m) (lo : BitVec n) :
    (hi.append lo).toNat = hi.toNat * 2 ^ n + lo.toNat := by
  change (hi ++ lo).toNat = _
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]

private theorem base_bits (x : BaseField) : x.val < 2 ^ 255 :=
  x.isLt.trans NoteTree.pallasQ_lt_bits

private theorem representation_nat (p : Point) :
    p.representation.toNat = (point p).x.val + 2 ^ 255 * ((point p).y.val % 2) := by
  cases p with
  | identity => rfl
  | affine x y h nx ny => exact Point.representation_affine_value x y h nx ny

set_option exponentiation.threshold 1100 in
theorem note_chunks (gd pk : Point) (v : UInt64) (rho psi : BaseField) :
    (chunks (noteCommitInput gd pk v rho psi)).map Fin.val =
      noteCommitChunks (point gd).x.val ((point gd).y.val % 2)
        (point pk).x.val ((point pk).y.val % 2) v.toNat rho.val psi.val := by
  rw [chunks_nat]
  unfold noteCommitChunks noteCommitInput
  congr 1
  simp only [append_toNat, representation_nat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (base_bits rho), Nat.mod_eq_of_lt (base_bits psi),
    Nat.mod_eq_of_lt v.toNat_lt, noteCommitMessage]
  ring

theorem ivk_chunks (ak nk : BaseField) :
    (chunks ((BitVec.ofNat 255 nk.val).append (BitVec.ofNat 255 ak.val))).map Fin.val =
      commitIvkChunks ak.val nk.val := by
  rw [chunks_nat]
  unfold commitIvkChunks commitIvkMessage
  congr 1
  simp only [append_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (base_bits ak), Nat.mod_eq_of_lt (base_bits nk)]
  ring

set_option exponentiation.threshold 600 in
theorem merkle_chunks (level : Nat) (left right : ScalarBits) :
    (chunks ((BitVec.ofNat 255 right.val).append ((BitVec.ofNat 255 left.val).append
      (BitVec.ofNat 10 level)))).map Fin.val =
        merkleChunks (level % (2 ^ 10)) left.val right.val := by
  rw [chunks_nat, merkleChunks_eq_chunksOf]
  congr 1
  simp only [append_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt left.isLt, Nat.mod_eq_of_lt right.isLt]
  ring

set_option exponentiation.threshold 600 in
private theorem tree_chunks (level : NoteTree.Level) (left right : NoteTree.Node) :
    (chunks (NoteTree.packedBits level left right)).map Fin.val =
      merkleChunks level.val left.val right.val := by
  rw [chunks_nat, merkleChunks_eq_chunksOf]
  congr 1
  change (((NoteTree.childBits right).append (NoteTree.childBits left)).append
    (NoteTree.levelBits level)).toNat = _
  simp only [append_toNat, NoteTree.childBits, NoteTree.levelBits, BitVec.toNat_ofNatLT]
  ring

private theorem scale_bits (base : Point) (B : FixedBase) (h : point base = B.point)
    (r : ScalarBits) : point (group.scale r.toScalar base) = (r.val : Fq) • B := by
  rw [point_scale, h]
  change (r.val % pallasR) • B.point = (r.val : Fq).val • B.point
  rw [ZMod.val_natCast]
  rfl

private theorem blind_point (base : Point) (B : FixedBase) (h : point base = B.point)
    (r : ScalarBits) (x : Option Point) :
    (blind base r.toScalar x).map point = (x.map point).map (fun b => b + (r.val : Fq) • B) := by
  cases x <;> simp only [blind, Option.map_none, Option.map_some, point_add, scale_bits base B h]

private theorem extract_map (x : Option Point) :
    x.map Point.extract = (x.map point).map (fun q => ofField q.x) := by
  rw [Option.map_map]
  rfl

/-- Raw 255-bit randomness is accepted; the complete blinding addition takes
its residue in `Fq`. There is no assumption about any other Action primitive. -/
theorem noteCommit_agreement (p : Primitives) (r : ScalarBits) (gd pk : Point) (v : UInt64)
    (rho psi : BaseField) :
    ((specialize p).noteCommit r gd pk v rho psi).map point =
      (hashToPoint orchardGenerators.S Zcash.Circuits.Action.noteQ
        (noteCommitChunks (point gd).x.val ((point gd).y.val % 2)
          (point pk).x.val ((point pk).y.val % 2) v.toNat rho.val psi.val)).map
        (fun b => b + (r.val : Fq) • Zcash.Circuits.Ecc.MulFixed.Certs.noteCommitR) := by
  rw [Zcash.Primitives.Sinsemilla.note_eq, blind_point _ _ point_noteCommitR,
    fold_point point_S, point_noteQ, note_chunks]

/-- `none` is preserved on extraction; a defined identity extracts to zero. -/
theorem commitIvk_agreement (p : Primitives) (r : ScalarBits) (ak nk : BaseField) :
    (specialize p).commitIvk r ak nk =
      (hashToPoint orchardGenerators.S Zcash.Circuits.Action.ivkQ (commitIvkChunks ak.val nk.val)).map
        (fun b => ofField (b + (r.val : Fq) • Zcash.Circuits.Ecc.MulFixed.Certs.commitIvkR).x) := by
  rw [Zcash.Primitives.Sinsemilla.ivk_eq, extract_map, blind_point _ _ point_commitIvkR,
    fold_point point_S, point_ivkQ, ivk_chunks]
  simp only [Option.map_map, Function.comp_def]

/-- Preserve both unreduced 255-bit children and the 10-bit level. The zero
fallback belongs to `merkleCRH`, not the partial hash. -/
theorem merkleCRH_agreement (p : Primitives) (level : Nat) (left right : ScalarBits) :
    (specialize p).merkleCRH level left right =
      ((hashToPoint orchardGenerators.S Zcash.Circuits.Action.merkleQ
        (merkleChunks (level % (2 ^ 10)) left.val right.val)).map fun b => ofField b.x).getD 0 := by
  rw [Zcash.Primitives.Sinsemilla.merkle_eq, extract_map, fold_point point_S, point_merkleQ,
    merkle_chunks]

theorem merkleAgreement (p : Primitives) :
    MerkleAgreement (specialize p) orchardGenerators Zcash.Circuits.Action.merkleQ := by
  intro i hi left right
  rw [merkleCRH_agreement, Nat.mod_eq_of_lt (hi.trans (by decide : 32 < 2 ^ 10))]

/-- The validator's canonical child fields produce the same partial hash as
Ironwood at the corresponding bottom-up level, before Merkle's fallback. -/
theorem tree_agreement (level : NoteTree.Level) (left right : NoteTree.Node) :
    tree NoteTree.domain (NoteTree.sourceMessage (NoteTree.layer level) left right) =
      (hashToPoint orchardGenerators.S Zcash.Circuits.Action.merkleQ
        (merkleChunks level.val left.val right.val)).map fun b => ofField b.x := by
  rw [Zcash.Primitives.Sinsemilla.tree_readback, extract_map, fold_point point_S,
    point_merkleQ, tree_chunks]

/-- Only the unchanged GroupHash and Poseidon interpretations remain premises. -/
theorem agreement (p : Primitives) (poseidon : Fp → Fp → Fp)
    (protocolBases : p.ProtocolBases group)
    (k : p.groupHash "z.cash:Orchard" "K" = Zcash.Primitives.Pallas.Generators.nullifierK)
    (poseidonHash : ∀ a b, toField (p.poseidon a b) = poseidon (toField a) (toField b)) :
    Agreement (specialize p) Zcash.Circuits.Action.noteQ Zcash.Circuits.Action.ivkQ
      Zcash.Circuits.Action.merkleQ poseidon := by
  refine ⟨protocolBases, ?_, poseidonHash, ?_, ?_, merkleAgreement p⟩
  · change point (p.groupHash "z.cash:Orchard" "K") = _
    rw [k, point_nullifierK]
  · intro r gd pk v rho psi
    simpa only [bits, ZMod.natCast_zmod_val] using noteCommit_agreement p (bits r) gd pk v rho psi
  · intro r ak nk
    simpa only [bits, ZMod.natCast_zmod_val] using commitIvk_agreement p (bits r) ak nk

/-- Derive the remaining fixed bases and K from their exact GroupHash calls.
Only the Poseidon relation is needed by the resulting Agreement. -/
theorem protocolAgreement (p : Primitives) (poseidon : Fp → Fp → Fp)
    (poseidonHash : ∀ a b, toField (p.poseidon a b) = poseidon (toField a) (toField b)) :
    Agreement (specialize (Zcash.Primitives.Pallas.GroupHash.specialize p))
      Zcash.Circuits.Action.noteQ Zcash.Circuits.Action.ivkQ Zcash.Circuits.Action.merkleQ poseidon :=
  agreement _ poseidon (Zcash.Primitives.Pallas.GroupHash.protocolBases p)
    (Zcash.Primitives.Pallas.GroupHash.nullifierK p) poseidonHash

end Zcash.Pools.Orchard.Statement.Ironwood.ConcreteSinsemilla
