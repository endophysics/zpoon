import Ironwood.Snark.Soundness.FiatShamir.Adversary.PreIpa
import Ironwood.Snark.Verifier.ProofBytes

namespace Zcash.Primitives.Ironwood.Deployment

open Zcash Zcash.Snark

/-- The proof reader rejects identity encodings at every point position.
These conditions concern the typed proof's points, not its verifier equations. -/
structure WirePoints {shape : Shape} (ps : ProofString shape Fp VestaG) : Prop where
  advice : ∀ p c, ps.adviceCommitments p c ≠ 0
  lookupInput : ∀ p l, ps.lookupPermutedInput p l ≠ 0
  lookupTable : ∀ p l, ps.lookupPermutedTable p l ≠ 0
  permutation : ∀ p s, ps.permutationProduct p s ≠ 0
  lookupProduct : ∀ p l, ps.lookupProduct p l ≠ 0
  vanishing : ps.vanishingRandom ≠ 0
  quotient : ∀ i, ps.hPieces i ≠ 0
  multiopen : ps.multiopenQPrime ≠ 0
  ipaS : ps.ipaS ≠ 0
  ipaLeft : ∀ i, (ps.ipaRounds i).1 ≠ 0
  ipaRight : ∀ i, (ps.ipaRounds i).2 ≠ 0

private theorem scalarRead (s : Fp) (rest : List UInt8) :
    scalarReader.run (scalarBytesRaw s ++ rest) = some (s, rest) :=
  scalarReader_eq_some_iff.mpr rfl

/-- On the exact writer prefix, success both checks the local domain and
returns exactly the written value without consuming any of the suffix. -/
private def Reads {α : Type} (r : ProofReader α) (enc : List UInt8) (x : α) (valid : Prop) : Prop :=
  ∀ rest out, r.run (enc ++ rest) = some out ↔ valid ∧ (x, rest) = out

private theorem Reads.bind {α β : Type} {r : ProofReader α} {enc : List UInt8} {x : α}
    {valid : Prop} (h : Reads r enc x valid) (rest : List UInt8) (k : α → ProofReader β)
    (out : β × List UInt8) :
    (r >>= k).run (enc ++ rest) = some out ↔ valid ∧ (k x).run rest = some out := by
  simp only [StateT.run_bind, Option.bind_eq_bind, Option.bind_eq_some_iff, h rest]
  constructor
  · rintro ⟨_, ⟨hv, rfl⟩, hk⟩
    exact ⟨hv, hk⟩
  · rintro ⟨hv, hk⟩
    exact ⟨_, ⟨hv, rfl⟩, hk⟩

private theorem Reads.ofRun {α : Type} {r : ProofReader α} {enc : List UInt8} {x : α}
    (h : ∀ rest, r.run (enc ++ rest) = some (x, rest)) : Reads r enc x True := by
  intro rest out
  simp only [h, Option.some.injEq, true_and]

private theorem pointReads (p : VestaG) : Reads pointReader (pointBytesCompressed p) p (p ≠ 0) := by
  intro rest out
  by_cases h : p = 0
  · subst p
    have rejected : pointReader.run (pointBytesCompressed 0 ++ rest) = none :=
      pointReader_eq_none_of_prefix (by simp [pointBytesCompressed]) decodePoint32_zero_eq_none
    simp [rejected]
  · have read : pointReader.run (pointBytesCompressed p ++ rest) = some (p, rest) :=
      pointReader_eq_some_iff.mpr ⟨h, rfl⟩
    rw [read, Option.some.injEq]
    exact ⟨fun eq => ⟨h, eq⟩, And.right⟩

private theorem pairReads (a b : VestaG) :
    Reads pointPairReader (serializePointPair (a, b)) (a, b) (a ≠ 0 ∧ b ≠ 0) := by
  intro rest out
  change pointPairReader.run ((pointBytesCompressed a ++ pointBytesCompressed b) ++ rest) = _ ↔ _
  rw [List.append_assoc]
  simp only [pointPairReader, (pointReads a).bind, (pointReads b).bind, StateT.run_pure,
    Option.pure_def, Option.some.injEq, and_assoc]

private theorem permRead (b : Bool) (e : PermSetEval Fp) (h : e.lastEval.isSome = b)
    (rest : List UInt8) : (permSetReader b).run (serializePermSet e ++ rest) = some (e, rest) := by
  rcases e with ⟨eval, next, last⟩
  cases last with
  | none =>
    change false = b at h
    subst b
    change (permSetReader false).run ((scalarBytesRaw eval ++ scalarBytesRaw next ++ []) ++ rest) = _
    simp only [permSetReader, Bool.false_eq_true, ite_false, List.append_nil, List.append_assoc,
      StateT.run_bind, scalarRead, Option.bind_eq_bind, Option.bind_some, StateT.run_pure, Option.pure_def]
  | some last =>
    change true = b at h
    subst b
    change (permSetReader true).run
      ((scalarBytesRaw eval ++ scalarBytesRaw next ++ scalarBytesRaw last) ++ rest) = _
    simp only [permSetReader, ite_true, List.append_assoc, StateT.run_bind, scalarRead,
      Option.bind_eq_bind, Option.bind_some, StateT.run_pure, Option.pure_def]

private theorem lookupRead (e : LookupEval Fp) (rest : List UInt8) :
    lookupReader.run (serializeLookup e ++ rest) = some (e, rest) := by
  rcases e with ⟨a, b, c, d, e⟩
  change lookupReader.run ((scalarBytesRaw a ++ scalarBytesRaw b ++ scalarBytesRaw c ++
    scalarBytesRaw d ++ scalarBytesRaw e) ++ rest) = _
  simp only [lookupReader, List.append_assoc, StateT.run_bind, scalarRead, Option.bind_eq_bind,
    Option.bind_some, StateT.run_pure, Option.pure_def]

private theorem vecReads {α : Type} {n : Nat} {r : Fin n → ProofReader α}
    {enc : Fin n → α → List UInt8} {f : Fin n → α} {valid : Fin n → Prop}
    (h : ∀ i, Reads (r i) (enc i (f i)) (f i) (valid i)) :
    Reads (readVec n r) (serializeVec n enc f) f (∀ i, valid i) := by
  induction n with
  | zero =>
    intro rest out
    have eq : (fun i : Fin 0 => i.elim0) = f := by funext i; exact i.elim0
    simp only [readVec, serializeVec_zero, List.nil_append, StateT.run_pure, Option.pure_def,
      Option.some.injEq, eq, Fin.forall_fin_zero, true_and]
  | succ n ih =>
    intro rest out
    have tail := ih (fun i => h i.succ)
    have eq : readCons (f 0) (fun i => f i.succ) = f := by
      rw [readCons_eq]
      exact Fin.cons_self_tail f
    rw [serializeVec_succ, List.append_assoc]
    simp only [readVec, (h 0).bind, tail.bind, StateT.run_pure, Option.pure_def,
      Option.some.injEq, eq, Fin.forall_fin_succ, and_assoc]

private theorem gridReads {α : Type} {m n : Nat} {r : ProofReader α}
    {enc : α → List UInt8} {f : Fin m → Fin n → α} {valid : Fin m → Fin n → Prop}
    (h : ∀ p i, Reads r (enc (f p i)) (f p i) (valid p i)) :
    Reads (readGrid m n r) (serializeGrid m n enc f) f (∀ p i, valid p i) :=
  vecReads (fun p => vecReads (h p))

private theorem scalarReads (s : Fp) : Reads scalarReader (scalarBytesRaw s) s True :=
  Reads.ofRun (scalarRead s)

/-- Success on the exact writer layout checks every point position and
returns the original typed proof. Permutation scalar counts agree by `wf`. -/
private theorem proofReads {shape : Shape} {ps : ProofString shape Fp VestaG}
    (wf : PsWellFormed ps) : Reads (readProof? shape) (serializeProof ps) ps (WirePoints ps) := by
  have perm : Reads (readVec shape.numProofs fun _ => readVec shape.numPermutationSets fun s =>
      permSetReader (decide (s.val + 1 < shape.numPermutationSets)))
      (serializeGrid shape.numProofs shape.numPermutationSets serializePermSet ps.permutationSetEvals)
      ps.permutationSetEvals (∀ (_ : Fin shape.numProofs) (_ : Fin shape.numPermutationSets), True) :=
    vecReads fun p => vecReads fun s =>
      Reads.ofRun (permRead _ _ (Bool.eq_iff_iff.mpr (by simpa using wf p s)))
  have advice := gridReads (fun p c => pointReads (ps.adviceCommitments p c))
  have lookupPairs := gridReads (fun p l => pairReads (ps.lookupPermutedInput p l) (ps.lookupPermutedTable p l))
  have permutation := gridReads (fun p s => pointReads (ps.permutationProduct p s))
  have lookupProduct := gridReads (fun p l => pointReads (ps.lookupProduct p l))
  have quotient := vecReads (fun i => pointReads (ps.hPieces i))
  have ipa := vecReads (f := ps.ipaRounds) (fun i => pairReads (ps.ipaRounds i).1 (ps.ipaRounds i).2)
  have scalarGrid {m n} (f : Fin m → Fin n → Fp) := gridReads (fun p i => scalarReads (f p i))
  have scalarVec {n} (f : Fin n → Fp) := vecReads (fun i : Fin n => scalarReads (f i))
  have lookups := gridReads (fun p l => Reads.ofRun (lookupRead (ps.lookupEvals p l)))
  intro rest out
  simp only [serializeProof, List.append_assoc]
  unfold readProof?
  rw [advice.bind, lookupPairs.bind, permutation.bind, lookupProduct.bind, (pointReads _).bind,
    quotient.bind, (scalarGrid ps.instanceEvals).bind, (scalarGrid ps.adviceEvals).bind,
    (scalarVec ps.fixedEvals).bind, (scalarReads _).bind, (scalarVec ps.permutationCommonEvals).bind,
    perm.bind, lookups.bind, (pointReads _).bind, (scalarVec ps.multiopenU).bind, (pointReads _).bind,
    ipa.bind, (scalarReads _).bind, (scalarReads _).bind]
  cases ps
  simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, implies_true, true_and]
  constructor
  · rintro ⟨a, lp, p, l, v, q, m, s, ipa, eq⟩
    exact ⟨⟨a, fun i j => (lp i j).1, fun i j => (lp i j).2, p, l, v, q, m, s,
      fun i => (ipa i).1, fun i => (ipa i).2⟩, eq⟩
  · rintro ⟨h, eq⟩
    exact ⟨h.advice, fun i j => ⟨h.lookupInput i j, h.lookupTable i j⟩, h.permutation,
      h.lookupProduct, h.vanishing, h.quotient, h.multiopen, h.ipaS,
      fun i => ⟨h.ipaLeft i, h.ipaRight i⟩, eq⟩

/-- Decode the exact original serialization of a represented, wire-encodable proof. -/
theorem WirePoints.read_serialize {shape : Shape} {ps : ProofString shape Fp VestaG}
    (points : WirePoints ps) (wf : PsWellFormed ps) :
    (readProof? shape).run (serializeProof ps) = some (ps, []) := by
  rw [← List.append_nil (serializeProof ps)]
  exact (proofReads wf [] _).mpr ⟨points, rfl⟩

/-- A successful parse of the well-formed producer's exact serialization
establishes wire encodability, without assuming equality of the parsed proof. -/
theorem WirePoints.of_read_serialize {shape : Shape} {ps parsed : ProofString shape Fp VestaG}
    {rest : List UInt8} (wf : PsWellFormed ps)
    (read : (readProof? shape).run (serializeProof ps) = some (parsed, rest)) : WirePoints ps :=
  ((proofReads wf [] _).mp (by rwa [List.append_nil])).1

end Zcash.Primitives.Ironwood.Deployment
