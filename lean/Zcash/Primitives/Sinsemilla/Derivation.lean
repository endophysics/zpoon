module

public import Zcash.Primitives.Sinsemilla.Concrete

@[expose] public section

namespace Zcash.Primitives.Sinsemilla

open Zcash.Pools.Orchard Zcash.Pools.Orchard.Statement Pallas.Generators

abbrev Derive := List UInt8 → List UInt8 → Option Point

/-- The outer option concerns the byte-level GroupHash calls only. The inner
option belongs solely to incomplete Pallas addition. In particular a missing
row cannot be interpreted as a mathematical exception. -/
def derivedPoint (derive : Derive) (label : String) (msg : BitVec n) (_ : n ≤ maxBits) :
    Option (Option Point) := do
  let q ← derive (bytes "z.cash:SinsemillaQ") (bytes label)
  let bases ← (chunks msg).mapM fun j => derive (bytes "z.cash:SinsemillaS") (le32 j)
  return bases.foldl (fun old base => partialAdd (partialAdd old (some base)) old) (some q)

def derivedCommit (derive : Derive) (label : String) (r : Scalar) (msg : BitVec n) (h : n ≤ maxBits) :
    Option (Option Point) := do
  let point ← derivedPoint derive (label ++ "-M") msg h
  let base ← derive (bytes (label ++ "-r")) []
  return point.map fun p => Pallas.group.add p (Pallas.group.scale r base)

/-- Per-call provenance for both trees. The caller, not GroupHash or the
partial point computation, is responsible for a Merkle fallback. -/
def TreeMeaning (derive : Derive) (interpret : NoteTree.Sinsemilla) : Prop :=
  ∀ (level : NoteTree.Level) (left right : NoteTree.Node),
    (derivedPoint derive NoteTree.domain (NoteTree.packedBits level left right) (by decide)).map
      (Option.map Point.extract) =
    some (interpret NoteTree.domain (NoteTree.sourceMessage (NoteTree.layer level) left right))

variable {derive : Derive}

private theorem bases_eq (ledger : Ledger derive) (words : List Word) :
    (words.mapM fun j => derive (bytes "z.cash:SinsemillaS") (le32 j)) = some (words.map S) := by
  induction words with
  | nil => rfl
  | cons j words ih => rw [List.mapM_cons, ledger.s, ih]; rfl

private theorem fold_bases (words : List Word) (start : Option Point) :
    (words.map S).foldl (fun old base => partialAdd (partialAdd old (some base)) old) start =
      words.foldl (fun old j => old.bind (step S j)) start := by
  induction words generalizing start with
  | nil => rfl
  | cons j words ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih]
    cases start <;> rfl

theorem derivedPoint_eq (ledger : Ledger derive) (d : Domain) (msg : BitVec n) (h : n ≤ maxBits) :
    derivedPoint derive d.label msg h = some (fold S d.initial (chunks msg)) := by
  have domain : derive (bytes "z.cash:SinsemillaQ") (bytes d.label) = some d.initial := by
    cases d
    · exact ledger.merkle
    · exact ledger.note
    · exact ledger.ivk
  rw [derivedPoint, domain, bases_eq ledger]
  exact congrArg some (fold_bases (chunks msg) (some d.initial))

theorem derivedCommit_eq (ledger : Ledger derive) (d : Commitment) (r : Scalar) (msg : BitVec n)
    (h : n ≤ maxBits) : derivedCommit derive d.label r msg h =
      some (blind d.randomness r (fold S d.message.initial (chunks msg))) := by
  have base : derive (bytes (d.label ++ "-r")) [] = some d.randomness := by
    cases d
    · exact ledger.noteR
    · exact ledger.ivkR
  rw [derivedCommit, ← d.suffix, derivedPoint_eq ledger, base]
  rfl

theorem tree_meaning (ledger : Ledger derive) : TreeMeaning derive tree := by
  intro level left right
  rw [tree_readback, show NoteTree.domain = Domain.merkle.label from rfl, derivedPoint_eq ledger]
  rfl

/-- Equality of the actual public results, including exceptions. Both a valid
call and the domain's derived inputs must exist; no default point is used. -/
structure Realization (derive : Derive) : Prop where
  generators : Ledger derive
  point : ∀ (d : Domain) {n : Nat} (msg : BitVec n) (h : n ≤ maxBits),
    derivedPoint derive d.label msg h = (hashToPoint d.label msg).toOption
  commitment : ∀ (d : Commitment) (r : Scalar) {n : Nat} (msg : BitVec n) (h : n ≤ maxBits),
    derivedCommit derive d.label r msg h = (commit d.label r msg).toOption
  compression : TreeMeaning derive tree

theorem ofLedger (ledger : Ledger derive) : Realization derive where
  generators := ledger
  point d _ msg h := by rw [derivedPoint_eq ledger, hashToPoint_eq _ _ h]; rfl
  commitment d r _ msg h := by rw [derivedCommit_eq ledger, commit_eq _ _ _ h]; rfl
  compression := tree_meaning ledger

end Zcash.Primitives.Sinsemilla
