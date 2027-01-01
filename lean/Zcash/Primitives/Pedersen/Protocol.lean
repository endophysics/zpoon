module

public import Zcash.Primitives.Pedersen.FixedWindows
public import Zcash.Pools.Sapling.Statement.ProtocolBases
public import Zcash.Pools.Sapling.NoteTree.CompressionProofs
import all Zcash.Pools.Sapling.NoteTree.CompressionProofs
public import Zcash.Pools.Sapling.Statement.Balance
import CompElliptic.Fields.Residue
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Zcash.Primitives.Pedersen.Protocol

open Zcash.Types Zcash.Pools.Sapling
open Statement
open CompElliptic.Fields
open Zcash.Primitives.Jubjub.GroupHash

/-- The selected domain and a proved, finite prefix of the derived bases.
    No unsupported index is treated as an identity generator. -/
def table (n : Nat) (bound : n ≤ 6) (i : Fin n) : Statement.Jubjub.SubgroupPoint :=
  let j : Fin 6 := ⟨i.val, Nat.lt_of_lt_of_le i.isLt bound⟩
  ⟨segmentBase j, segmentBase_subgroup j⟩

def derivedSegments : Generator := fun domain i =>
  if domain = pedersenDomain then
    if h : i.val < 6 then some (table 6 (by decide) ⟨i.val,h⟩) else none
  else none

def noteRandomness : Statement.Jubjub.SubgroupPoint := ⟨noteRandomnessBase, noteRandomnessBase_subgroup⟩

theorem table_derived (n : Nat) (bound : n ≤ 6) (i : Fin n) :
    findGroupHash pedersenDomain (segmentMessage ⟨i.val, by have := i.isLt; omega⟩) =
      some (table n bound i).val :=
  segmentBase_derived ⟨i.val, Nat.lt_of_lt_of_le i.isLt bound⟩

def segmentMeaning (i : Nat) : Statement.Jubjub.Affine :=
  if h : i < 6 then affine (table 6 (by decide) ⟨i, h⟩) else 0

theorem table_meaning (n : Nat) (bound : n ≤ 6) (i : Fin n) :
    affine (table n bound i) = segmentMeaning i.val := by
  have h := Nat.lt_of_lt_of_le i.isLt bound
  simp only [segmentMeaning, h, dite_true]
  rfl

/-- The packed input retains the two circuit representatives, even when
    either is greater than or equal to q. -/
def merkleBits (layer : Nat) (left right : MerkleBits) : BitVec 516 :=
  ((BitVec.ofFin right ++ BitVec.ofFin left) ++ BitVec.ofNat 6 (NoteTree.depth - 1 - layer))

def merkleCRH (layer : Nat) (left right : MerkleBits) : BaseField :=
  hash (merkleBits layer left right) (table _ (by decide))

def compressPoint (level : NoteTree.Level) (left right : NoteTree.Node) : Point :=
  hashPoint (NoteTree.packedBits level left right) (table _ (by decide))

/-- Each slot is computed once from the previous slot, using the same signed
    windows as any other tree message. The closed vector is shared across
    requests, without an untrusted cache or an omitted staged request. -/
private def buildEmpty (n : Nat) (bound : n ≤ NoteTree.depth) : Vector NoteTree.Node (n+1) :=
  match n with
  | 0 => #v[NoteTree.uncommitted]
  | i+1 =>
    let roots := buildEmpty i (by omega)
    let child := roots[i]
    roots.push (compressPoint ⟨i, by omega⟩ child child).u

@[no_expose] def emptyRoots : Vector NoteTree.Node (NoteTree.depth+1) := buildEmpty NoteTree.depth (by decide)

private theorem buildEmpty_prefix (n m : Nat) (bound : n ≤ NoteTree.depth) (h : m ≤ n) :
    (buildEmpty n bound)[m] = (buildEmpty m (h.trans bound))[m] := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    rfl
  | succ n ih =>
    by_cases same : m = n+1
    · subst m; rfl
    · rw [buildEmpty, Vector.getElem_push_lt (by omega)]
      exact ih _ (by omega)

theorem emptyRoots_step (level : NoteTree.Level) :
    emptyRoots[level.val+1] = (compressPoint level emptyRoots[level.val] emptyRoots[level.val]).u := by
  rw [emptyRoots, buildEmpty_prefix NoteTree.depth (level.val+1) _ (by have := level.isLt; omega),
    buildEmpty_prefix NoteTree.depth level.val _ level.isLt.le, buildEmpty, Vector.getElem_push_eq]

/-- The selected Sapling Merkle bases do not depend on level, nodes, state
or deployment. This closed table is shared rather than rebuilt per hash. -/
private def merkleWindowTable :
    Vector (Σ i : Fin (segmentCount 516), FixedWindows (table _ (by decide) i))
      (segmentCount 516) :=
  Vector.ofFn fun i => ⟨i, fixedWindows (table _ (by decide) i)⟩

private def merkleWindows (i : Fin (segmentCount 516)) : FixedWindows (table _ (by decide) i) :=
  have same : merkleWindowTable[i.val].1 = i := by simp [merkleWindowTable]
  same ▸ merkleWindowTable[i.val].2

private def merkleHashFixed (bits : BitVec 516) : NoteTree.Node :=
  (hashPointFixed bits (table _ (by decide)) merkleWindows).u

private theorem merkleHashFixed_eq (bits : BitVec 516) :
    merkleHashFixed bits = hash bits (table _ (by decide)) :=
  congrArg Point.u (hashPointFixed_eq bits _ _)

private def treeHash (bits : BitVec 516) : NoteTree.Node :=
  let n := bits.toNat % 64
  if h : n < NoteTree.depth then
    let level : NoteTree.Level := ⟨n,h⟩
    let empty := emptyRoots[n]
    if bits = NoteTree.packedBits level empty empty then emptyRoots[n+1]
    else merkleHashFixed bits
  else merkleHashFixed bits

private theorem treeHash_eq (bits : BitVec 516) : treeHash bits = hash bits (table _ (by decide)) := by
  unfold treeHash
  dsimp only
  split
  · split
    · rename_i h same
      exact (emptyRoots_step ⟨bits.toNat % 64,h⟩).trans
        (congrArg (fun b => hash b (table _ (by decide))) same.symm)
    · exact merkleHashFixed_eq bits
  · exact merkleHashFixed_eq bits

@[no_expose] def compress (level : NoteTree.Level) (left right : NoteTree.Node) : NoteTree.Node :=
  treeHash (NoteTree.packedBits level left right)

theorem compress_eq (level : NoteTree.Level) (left right : NoteTree.Node) :
    compress level left right = (compressPoint level left right).u :=
  treeHash_eq _

/-- The tree callback is only interpreted at the exact legacy argument type
    on the reached domain/length. The checked byte and generic APIs below
    do not return a node outside their admitted domains. -/
@[no_expose] def tree : NoteTree.Pedersen := fun _ bits => treeHash ((BitVec.ofBoolListLE bits).setWidth 516)

def compressPacked (domain : Domain) (bytes : ByteArray) : Option NoteTree.Node := do
  if domain ≠ pedersenDomain then none else
    let bits ← NoteTree.unpackMessage bytes
    return tree NoteTree.domain bits

private theorem ofBits_readback (bits : BitVec 516) :
    (BitVec.ofBoolListLE (NoteTree.leBits 516 bits.toNat)).setWidth 516 = bits := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have valid : i < (NoteTree.leBits 516 bits.toNat).length := by simpa
  change ((BitVec.ofBoolListLE (NoteTree.leBits 516 bits.toNat)).setWidth 516).getLsbD i = bits.getLsbD i
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem valid]
  simp only [hi, decide_true, Bool.true_and, Option.getD_some, NoteTree.leBits, List.getElem_ofFn, BitVec.getLsbD]

theorem combine_eq (level : NoteTree.Level) (left right : NoteTree.Node) :
    NoteTree.combine tree level left right = compress level left right := by
  unfold NoteTree.combine tree compress
  rw [← NoteTree.packedBits_readback, ofBits_readback]

theorem compressPacked_readback (level : NoteTree.Level) (left right : NoteTree.Node) :
    compressPacked pedersenDomain (NoteTree.packedMessage level left right) = some (compress level left right) := by
  simp only [compressPacked, ne_eq, not_true_eq_false, ite_false, NoteTree.packedMessage_readback]
  exact congrArg some (combine_eq level left right)

def canonicalBits (node : NoteTree.Node) : MerkleBits :=
  ⟨node.val, node.isLt.trans NoteTree.jubjubQ_lt_bits⟩

theorem canonical_merkle (level : NoteTree.Level) (left right : NoteTree.Node) :
    merkleCRH (NoteTree.layer level).val (canonicalBits left) (canonicalBits right) =
      NoteTree.combine tree level left right := by
  rw [combine_eq, compress_eq]
  unfold merkleCRH merkleBits compressPoint hash NoteTree.packedBits
  have label : BitVec.ofNat 6 (NoteTree.depth - 1 - (NoteTree.layer level).val) = NoteTree.levelBits level := by
    rw [NoteTree.layer_level]
    exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (level.isLt.trans (by decide)))
  rw [label]
  rfl

/-- The argument order follows Statement.Primitives; the bit order is six
    ones, little-endian value, then the two raw 256-bit representations. -/
def noteBits (gd pkd : Hash32) (value : UInt64) : BitVec 582 :=
  (((pkd ++ gd) ++ value.toBitVec) ++ (63 : BitVec 6))

theorem noteBits_readback (gd pkd : Hash32) (value : UInt64) :
    NoteTree.leBits 582 (noteBits gd pkd value).toNat = List.replicate 6 true ++
      NoteTree.leBits 64 value.toNat ++ NoteTree.leBits 256 gd.toNat ++ NoteTree.leBits 256 pkd.toNat := by
  unfold noteBits
  rw [NoteTree.leBits_append ((pkd ++ gd) ++ value.toBitVec) (63 : BitVec 6),
    NoteTree.leBits_append (pkd ++ gd) value.toBitVec, NoteTree.leBits_append pkd gd]
  rw [show NoteTree.leBits 6 (63 : BitVec 6).toNat = List.replicate 6 true by decide]
  simp only [List.append_assoc]
  rfl

theorem merkleCRH_refines (layer : Nat) (left right : MerkleBits) :
    merkleCRH layer left right = Statement.Jubjub.ofField
      (pointSpec (merkleBits layer left right) segmentMeaning).x :=
  hash_refines _ _ _ (table_meaning _ _)

def noteCommit (r : ScalarBits) (gd pkd : Hash32) (value : UInt64) : Point :=
  commit (noteBits gd pkd value) (table _ (by decide)) noteRandomness (Int.ofNat r.val)

theorem noteCommit_refines (r : ScalarBits) (gd pkd : Hash32) (value : UInt64) :
    noteCommit r gd pkd value = (Statement.Jubjub.ofAffine
      (commitSpec (noteBits gd pkd value) segmentMeaning (affine noteRandomness) (Int.ofNat r.val))).val :=
  commit_refines _ _ _ (table_meaning _ _) _ _

theorem compressPoint_refines (level : NoteTree.Level) (left right : NoteTree.Node) :
    compressPoint level left right =
      (Statement.Jubjub.ofAffine (pointSpec (NoteTree.packedBits level left right) segmentMeaning)).val :=
  hashPoint_refines _ _ _ (table_meaning _ _)

theorem noteCommit_subgroup (r : ScalarBits) (gd pkd : Hash32) (value : UInt64) :
    Coordinates.group.InSubgroup (noteCommit r gd pkd value) :=
  commit_subgroup _ _ _ _

def primitives (prfNf : Hash32 → Hash32 → Hash32)
    (crhIvk : Hash32 → Hash32 → Fin (2^251)) : Primitives :=
  ⟨noteCommit, positionBase, prfNf, crhIvk, merkleCRH⟩

theorem domainLaws (prfNf : Hash32 → Hash32 → Hash32)
    (crhIvk : Hash32 → Hash32 → Fin (2^251)) :
    (primitives prfNf crhIvk).DomainLaws Coordinates.group where
  positionBaseSubgroup := positionBase_subgroup
  positionBaseNonzero := positionBase_nonzero
  noteCommitSubgroup := noteCommit_subgroup

theorem protocolBases (prfNf : Hash32 → Hash32 → Hash32) (crhIvk : Hash32 → Hash32 → Fin (2^251))
    (other : String → String → Point) :
    (primitives prfNf crhIvk).ProtocolBases Coordinates.group (specializeFind other) :=
  protocolBases_of_position _ _ rfl

/-- This base is a subgroup point, but the input commitment is not reduced or
    restricted. The existing complete full-group addition applies to it. -/
def mix (cm : Point) (position : UInt32) : Point :=
  Coordinates.group.add cm (Coordinates.group.scale (Int.ofNat position.toNat) positionBase)

theorem mix_eq (prfNf : Hash32 → Hash32 → Hash32) (crhIvk : Hash32 → Hash32 → Fin (2^251))
    (cm : Point) (position : UInt32) :
    (primitives prfNf crhIvk).mix Coordinates.group cm position = mix cm position := rfl

def valueCommit := Coordinates.group.valueCommit

set_option maxRecDepth 18000 in
/-- u=1 contradicts the curve equation itself, independently of collision
    resistance or the choice of bases. -/
theorem onCurve_ne_uncommitted {p : Point} (h : p.OnCurve) : p.u ≠ NoteTree.uncommitted := by
  intro hu
  open Statement.Jubjub in
  have y := (onCurve_iff p).mp h
  rw [hu] at y
  change toField p.v ^ 2 - (1 : F) ^ 2 = 1 + d * 1 ^ 2 * toField p.v ^ 2 at y
  let a : F := 16964020746564432308814058327583624317198261846027836932404269447087204674020
  have nz : 1 - d ≠ (0 : F) := by decide
  have literal : (1-d)*a = 2 := by decide
  have ysq : toField p.v ^ 2 = a := by
    apply mul_left_cancel₀ nz
    linear_combination y - literal
  have card : Fintype.card F = jubjubQ := ZMod.card _
  refine not_exists_pow_eq_of_pow_ne_one (F := F) (a := a) (n := 2)
    (by rw [card]; exact ⟨(jubjubQ - 1)/2, by decide⟩) (by decide) ?_ ⟨toField p.v, ysq⟩
  rw [card]
  change (16964020746564432308814058327583624317198261846027836932404269447087204674020 :
    ZMod 52435875175126190479447740508185965837690552500527637822603658699938581184513) ^
    26217937587563095239723870254092982918845276250263818911301829349969290592256 ≠ 1
  reduce_mod_char
  decide

theorem noteCommit_ne_uncommitted (r : ScalarBits) (gd pkd : Hash32) (v : UInt64) :
    (noteCommit r gd pkd v).u ≠ NoteTree.uncommitted :=
  onCurve_ne_uncommitted (noteCommit_subgroup r gd pkd v).1.1

private theorem cachedInterval (n : Nat) (bound : n ≤ NoteTree.depth) :
    Zcash.Pools.Orchard.NoteTree.interval (NoteTree.referenceMerge tree) NoteTree.uncommitted n [] =
      emptyRoots[n] := by
  induction n with
  | zero =>
    rw [emptyRoots, buildEmpty_prefix NoteTree.depth 0 _ (by omega)]
    rfl
  | succ n ih =>
    have inside : n < NoteTree.depth := by omega
    rw [Zcash.Pools.Orchard.NoteTree.interval]
    simp only [List.take_nil, List.drop_nil, ih inside.le, NoteTree.referenceMerge, inside, dite_true,
      combine_eq, compress_eq]
    exact (emptyRoots_step ⟨n,inside⟩).symm

theorem emptyRoots_reference :
    emptyRoots[NoteTree.depth] = NoteTree.referenceRoot tree [] :=
  (cachedInterval NoteTree.depth (by decide)).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The selected empty root, displayed as the number encoded by the
    little-endian wire bytes. -/
theorem emptyRoot_selected : emptyRoots[NoteTree.depth].val =
    0x3e49b5f954aa9d3545bc6c37744661eea48d7c34e3000d82b7f0010c30f4c2fb := by
  decide +kernel

end Zcash.Primitives.Pedersen.Protocol
