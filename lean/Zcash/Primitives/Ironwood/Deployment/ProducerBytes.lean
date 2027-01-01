import Ironwood.Snark.Soundness.FiatShamir.Adversary.PreIpa
import Ironwood.Snark.Verifier.ProofBytes

namespace Zcash.Primitives.Ironwood.Deployment

open Zcash Zcash.Snark

/-- The extra wire condition on a well-formed typed proof: Halo2 does not absorb
identity points. This concerns the *producer's* emitted points, not acceptance. -/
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

private theorem pointRead (p : VestaG) (h : p ≠ 0) (rest : List UInt8) :
    pointReader.run (pointBytesCompressed p ++ rest) = some (p, rest) :=
  pointReader_eq_some_iff.mpr ⟨h, rfl⟩

private theorem bindRead {α β : Type} {r : ProofReader α} {x : α} {input rest : List UInt8}
    (h : r.run input = some (x, rest)) (k : α → ProofReader β) :
    (r >>= k).run input = (k x).run rest := by
  rw [StateT.run_bind, h]
  rfl

private theorem pairRead (a b : VestaG) (h₁ : a ≠ 0) (h₂ : b ≠ 0)
    (rest : List UInt8) : pointPairReader.run (serializePointPair (a, b) ++ rest) = some ((a, b), rest) := by
  change pointPairReader.run ((pointBytesCompressed a ++ pointBytesCompressed b) ++ rest) = _
  rw [List.append_assoc]
  unfold pointPairReader
  rw [bindRead (pointRead a h₁ _) _, bindRead (pointRead b h₂ _) _]
  rfl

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

private theorem vecRead {α : Type} {n : Nat} {r : Fin n → ProofReader α}
    {enc : Fin n → α → List UInt8} {f : Fin n → α}
    (h : ∀ i rest, (r i).run (enc i (f i) ++ rest) = some (f i, rest)) (rest : List UInt8) :
    (readVec n r).run (serializeVec n enc f ++ rest) = some (f, rest) := by
  induction n generalizing rest with
  | zero =>
    simp only [readVec, serializeVec_zero, List.nil_append, StateT.run_pure, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, and_true]
    funext i
    exact i.elim0
  | succ n ih =>
    rw [serializeVec_succ, List.append_assoc]
    simp only [readVec, readCons_eq, StateT.run_bind, h, Option.bind_eq_bind, Option.bind_some]
    rw [ih (r := fun i => r i.succ) (enc := fun i => enc i.succ)
      (f := fun i => f i.succ) (fun i => h i.succ)]
    simp only [Option.bind_some, StateT.run_pure, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, and_true]
    exact Fin.cons_self_tail f

private theorem gridRead {α : Type} {m n : Nat} {r : ProofReader α}
    {enc : α → List UInt8} {f : Fin m → Fin n → α}
    (h : ∀ p i rest, r.run (enc (f p i) ++ rest) = some (f p i, rest)) (rest : List UInt8) :
    (readGrid m n r).run (serializeGrid m n enc f ++ rest) = some (f, rest) :=
  vecRead (fun p => vecRead (h p)) rest

/-- Decode the exact original serialization of a represented, wire-encodable
proof. The optional permutation scalars follow the already-proved reader
shape; no full-parse equality is supplied by the caller. -/
theorem WirePoints.read_serialize {shape : Shape} {ps : ProofString shape Fp VestaG}
    (points : WirePoints ps) (wf : PsWellFormed ps) :
    (readProof? shape).run (serializeProof ps) = some (ps, []) := by
  have perm : ∀ rest, (readVec shape.numProofs fun _ => readVec shape.numPermutationSets fun s =>
      permSetReader (decide (s.val + 1 < shape.numPermutationSets))).run
      (serializeGrid shape.numProofs shape.numPermutationSets serializePermSet ps.permutationSetEvals ++ rest) =
      some (ps.permutationSetEvals, rest) :=
    vecRead fun p => vecRead fun s => permRead _ _ (Bool.eq_iff_iff.mpr (by simpa using wf p s))
  have advice := gridRead (fun p c => pointRead _ (points.advice p c))
  have lookupPairs := gridRead (fun p l =>
    pairRead (ps.lookupPermutedInput p l) (ps.lookupPermutedTable p l) (points.lookupInput p l) (points.lookupTable p l))
  have permutation := gridRead (fun p s => pointRead _ (points.permutation p s))
  have lookupProduct := gridRead (fun p l => pointRead _ (points.lookupProduct p l))
  have quotient := vecRead (fun i => pointRead _ (points.quotient i))
  have ipa := vecRead (f := ps.ipaRounds)
    (fun i => pairRead (ps.ipaRounds i).1 (ps.ipaRounds i).2 (points.ipaLeft i) (points.ipaRight i))
  have scalarGrid {m n} (f : Fin m → Fin n → Fp) := gridRead (fun p i => scalarRead (f p i))
  have scalarVec {n} (f : Fin n → Fp) := vecRead (fun i : Fin n => scalarRead (f i))
  have lookups := gridRead (fun p l => lookupRead (ps.lookupEvals p l))
  rw [← List.append_nil (serializeProof ps)]
  simp only [serializeProof, List.append_assoc]
  unfold readProof?
  rw [bindRead (advice _) _, bindRead (lookupPairs _) _, bindRead (permutation _) _,
    bindRead (lookupProduct _) _, bindRead (pointRead _ points.vanishing _) _, bindRead (quotient _) _,
    bindRead (scalarGrid ps.instanceEvals _) _, bindRead (scalarGrid ps.adviceEvals _) _,
    bindRead (scalarVec ps.fixedEvals _) _, bindRead (scalarRead ps.vanishingRandomEval _) _,
    bindRead (scalarVec ps.permutationCommonEvals _) _, bindRead (perm _) _, bindRead (lookups _) _,
    bindRead (pointRead _ points.multiopen _) _, bindRead (scalarVec ps.multiopenU _) _,
    bindRead (pointRead _ points.ipaS _) _, bindRead (ipa _) _,
    bindRead (scalarRead ps.ipaC _) _, bindRead (scalarRead ps.ipaF _) _]
  rfl

end Zcash.Primitives.Ironwood.Deployment
