module

public import Zcash.Primitives.Sinsemilla.Kernel
public import Zcash.Primitives.Pallas.Generators
public import Zcash.Pools.Orchard.NoteTree.CompressionProofs

@[expose] public section

namespace Zcash.Primitives.Sinsemilla

open Zcash.Pools.Orchard Zcash.Pools.Orchard.Statement Pallas.Generators

inductive Domain where
  | merkle
  | note
  | ivk
  deriving DecidableEq, Repr

def Domain.label : Domain → String
  | .merkle => NoteTree.domain
  | .note => "z.cash:Orchard-NoteCommit-M"
  | .ivk => "z.cash:Orchard-CommitIvk-M"

def Domain.initial : Domain → Point
  | .merkle => merkleQ
  | .note => noteQ
  | .ivk => ivkQ

theorem Domain.initial_nonzero (d : Domain) : d.initial ≠ .identity := by
  cases d <;> decide

def Domain.parse (label : String) : Except Error Domain :=
  if label = Domain.merkle.label then .ok .merkle
  else if label = Domain.note.label then .ok .note
  else if label = Domain.ivk.label then .ok .ivk
  else .error .unsupportedDomain

@[simp] theorem Domain.parse_label (d : Domain) : parse d.label = .ok d := by cases d <;> rfl

theorem Domain.parse_exact (label : String) (d : Domain) : parse label = .ok d ↔ label = d.label := by
  refine ⟨?_, fun h => h ▸ parse_label d⟩
  unfold parse
  split_ifs with h h h <;> rintro ⟨⟩ <;> assumption

inductive Commitment where
  | note
  | ivk
  deriving DecidableEq, Repr

def Commitment.label : Commitment → String
  | .note => "z.cash:Orchard-NoteCommit"
  | .ivk => "z.cash:Orchard-CommitIvk"

def Commitment.message : Commitment → Domain
  | .note => .note
  | .ivk => .ivk

def Commitment.randomness : Commitment → Point
  | .note => noteCommitR
  | .ivk => commitIvkR

theorem Commitment.suffix (d : Commitment) : d.message.label = d.label ++ "-M" := by cases d <;> rfl

def Commitment.parse (label : String) : Except Error Commitment :=
  if label = Commitment.note.label then .ok .note
  else if label = Commitment.ivk.label then .ok .ivk
  else .error .unsupportedDomain

@[simp] theorem Commitment.parse_label (d : Commitment) : parse d.label = .ok d := by cases d <;> rfl

theorem Commitment.parse_exact (label : String) (d : Commitment) : parse label = .ok d ↔ label = d.label := by
  refine ⟨?_, fun h => h ▸ parse_label d⟩
  unfold parse
  split_ifs with h h <;> rintro ⟨⟩ <;> assumption

/-- The selected Qs are affine. This strengthening does not apply to a
caller-supplied arbitrary point, even when the message has no words. -/
def evaluated (d : Domain) (msg : BitVec n) (_ : n ≤ maxBits) : Option NonidentityPoint :=
  (fold S d.initial (chunks msg)).attachWith (· ≠ .identity)
    (fun _ h => fold_nonidentity S d.initial_nonzero h)

theorem evaluated_eq (d : Domain) (msg : BitVec n) (h : n ≤ maxBits) :
    (evaluated d msg h).map Subtype.val = fold S d.initial (chunks msg) := by
  exact Option.attachWith_map_subtype_val _ _

/-- Public requests distinguish input errors from `ok none`. No tree or
circuit fallback is performed here. -/
def hashToPoint (domain : String) (msg : BitVec n) : Except Error (Option Point) :=
  if h : n ≤ maxBits then (Domain.parse domain).map fun d => (evaluated d msg h).map Subtype.val
  else .error .overlength

def hash (domain : String) (msg : BitVec n) : Except Error (Option BaseField) :=
  (hashToPoint domain msg).map (Option.map Point.extract)

def commit (domain : String) (r : Scalar) (msg : BitVec n) : Except Error (Option Point) :=
  if h : n ≤ maxBits then (Commitment.parse domain).map fun d =>
    blind d.randomness r ((evaluated d.message msg h).map Subtype.val)
  else .error .overlength

def shortCommit (domain : String) (r : Scalar) (msg : BitVec n) : Except Error (Option BaseField) :=
  (commit domain r msg).map (Option.map Point.extract)

theorem hashToPoint_eq (d : Domain) (msg : BitVec n) (h : n ≤ maxBits) :
    hashToPoint d.label msg = .ok (fold S d.initial (chunks msg)) := by
  rw [hashToPoint, dite_eq_left h, Domain.parse_label, ← evaluated_eq d msg h]
  rfl

theorem hash_eq (d : Domain) (msg : BitVec n) (h : n ≤ maxBits) :
    hash d.label msg = .ok ((fold S d.initial (chunks msg)).map Point.extract) := by
  rw [hash, hashToPoint_eq d msg h]
  rfl

theorem commit_eq (d : Commitment) (r : Scalar) (msg : BitVec n) (h : n ≤ maxBits) :
    commit d.label r msg = .ok (blind d.randomness r (fold S d.message.initial (chunks msg))) := by
  rw [commit, dite_eq_left h, Commitment.parse_label, ← evaluated_eq d.message msg h]
  rfl

theorem shortCommit_eq (d : Commitment) (r : Scalar) (msg : BitVec n) (h : n ≤ maxBits) :
    shortCommit d.label r msg =
      .ok ((blind d.randomness r (fold S d.message.initial (chunks msg))).map Point.extract) := by
  rw [shortCommit, commit_eq d r msg h]
  rfl

theorem overlength (domain : String) (r : Scalar) (msg : BitVec n) (h : maxBits < n) :
    hashToPoint domain msg = .error .overlength ∧ commit domain r msg = .error .overlength := by
  simp only [hashToPoint, commit, dite_eq_right (Nat.not_le_of_lt h), and_self]

/-- Replace only supported calls of the existing total interpreter. All other
primitive meanings, including unsupported domains and widths, stay with `p`. -/
def specialize (p : Statement.Primitives) : Statement.Primitives where
  groupHash := p.groupHash
  poseidon := p.poseidon
  sinsemillaHashToPoint := fun {n} label msg =>
    if h : n ≤ maxBits then
      match Domain.parse label with
      | .ok d => evaluated d msg h
      | .error _ => p.sinsemillaHashToPoint label msg
    else p.sinsemillaHashToPoint label msg
  sinsemillaCommit := fun label r msg =>
    match commit label r msg with
    | .ok result => result
    | .error _ => p.sinsemillaCommit label r msg

theorem note_eq (p : Statement.Primitives) (r : ScalarBits) (gd pk : Point) (v : UInt64) (rho psi : BaseField) :
    (specialize p).noteCommit r gd pk v rho psi =
      blind noteCommitR r.toScalar (fold S noteQ (chunks (noteCommitInput gd pk v rho psi))) := by
  unfold Statement.Primitives.noteCommit specialize
  simp only [commit_eq .note r.toScalar (noteCommitInput gd pk v rho psi) (by decide),
    show "z.cash:Orchard-NoteCommit" = Commitment.note.label from rfl]
  rfl

theorem ivk_eq (p : Statement.Primitives) (r : ScalarBits) (ak nk : BaseField) :
    (specialize p).commitIvk r ak nk = (blind commitIvkR r.toScalar
      (fold S ivkQ (chunks ((BitVec.ofNat 255 nk.val).append (BitVec.ofNat 255 ak.val))))).map Point.extract := by
  unfold Statement.Primitives.commitIvk specialize
  simp only [commit_eq .ivk r.toScalar ((BitVec.ofNat 255 nk.val).append (BitVec.ofNat 255 ak.val)) (by decide),
    show "z.cash:Orchard-CommitIvk" = Commitment.ivk.label from rfl]
  rfl

/-- The statement accepts 255-bit representatives, *not* just reduced nodes. -/
theorem merkle_eq (p : Statement.Primitives) (level : Nat) (left right : ScalarBits) :
    (specialize p).merkleCRH level left right = ((fold S merkleQ (chunks
      ((BitVec.ofNat 255 right.val).append ((BitVec.ofNat 255 left.val).append
        (BitVec.ofNat 10 level))))).map Point.extract).getD 0 := by
  let bits := (BitVec.ofNat 255 right.val).append ((BitVec.ofNat 255 left.val).append (BitVec.ofNat 10 level))
  change ((evaluated .merkle bits (by decide)).map (fun x => x.val.extract)).getD 0 = _
  rw [evaluated, Option.attachWith_map_val Point.extract]
  rfl

/-- Total interface for the *single* domain selected by `NoteTree.compress`.
The label argument is fixed by that caller. Use `hash` for untrusted labels
and lengths. This is not a second, generic domain decoder. -/
def tree : NoteTree.Sinsemilla := fun _ bits =>
  (fold S merkleQ (chunks (BitVec.ofBoolListLE bits))).map Point.extract

theorem leBits_chunks (msg : BitVec n) :
    chunks (BitVec.ofBoolListLE (NoteTree.leBits n msg.toNat)) = chunks msg := by
  have same : (BitVec.ofBoolListLE (NoteTree.leBits n msg.toNat)).toNat = msg.toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
    by_cases inside : i < n
    · simp [List.getD, NoteTree.leBits, inside]
    · rw [BitVec.testBit_toNat, BitVec.getLsbD_of_ge _ _ (by omega)]
      simp [List.getD, NoteTree.leBits, inside]
  simp only [chunks, same, NoteTree.leBits_length]

theorem tree_readback (level : NoteTree.Level) (left right : NoteTree.Node) :
    tree NoteTree.domain (NoteTree.sourceMessage (NoteTree.layer level) left right) =
      (fold S merkleQ (chunks (NoteTree.packedBits level left right))).map Point.extract := by
  rw [tree, ← NoteTree.packedBits_readback, leBits_chunks]

def canonicalBits (x : BaseField) : ScalarBits := ⟨x.val, Nat.lt_trans x.isLt NoteTree.pallasQ_lt_bits⟩

set_option exponentiation.threshold 520 in
theorem canonical (p : Statement.Primitives) (level : NoteTree.Level) (left right : NoteTree.Node) :
    NoteTree.referenceMerge tree level.val left right =
      (specialize p).merkleCRH level.val (canonicalBits left) (canonicalBits right) := by
  rw [NoteTree.referenceMerge, dite_eq_left level.isLt, NoteTree.combine, NoteTree.compress,
    tree_readback, merkle_eq]
  have width (a : NoteTree.Node) : BitVec.ofNat 255 (canonicalBits a).val = NoteTree.childBits a :=
    BitVec.eq_of_toNat_eq <| Nat.mod_eq_of_lt (canonicalBits a).isLt
  have tag : BitVec.ofNat 10 level.val = NoteTree.levelBits level :=
    BitVec.eq_of_toNat_eq <| Nat.mod_eq_of_lt (Nat.lt_trans level.isLt (by decide : NoteTree.depth < 2 ^ 10))
  rw [width, width, tag, NoteTree.packedBits, BitVec.append_assoc]
  rfl

end Zcash.Primitives.Sinsemilla
