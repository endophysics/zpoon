import Ironwood.Snark.Verifier.ProofBytes

namespace Zcash.Runtime.Historical.BranchProbe.LocalOriginalGates

open Zcash.Snark
open Zcash.Arithmetic (Fp)

/-- The nonzero points and optional permutation evaluations required by the
original proof codec. Scalars are already canonical typed field elements. -/
structure RepresentedProof {shape : Shape} (ps : ProofString shape Fp VestaG) : Prop where
  advice : ∀ p c, ps.adviceCommitments p c ≠ 0
  lookupInput : ∀ p l, ps.lookupPermutedInput p l ≠ 0
  lookupTable : ∀ p l, ps.lookupPermutedTable p l ≠ 0
  permutation : ∀ p s, ps.permutationProduct p s ≠ 0
  lookup : ∀ p l, ps.lookupProduct p l ≠ 0
  random : ps.vanishingRandom ≠ 0
  quotient : ∀ i, ps.hPieces i ≠ 0
  last : ∀ p s, (ps.permutationSetEvals p s).lastEval.isSome = decide (s.val + 1 < shape.numPermutationSets)
  multiopen : ps.multiopenQPrime ≠ 0
  ipa : ps.ipaS ≠ 0
  rounds : ∀ i, (ps.ipaRounds i).1 ≠ 0 ∧ (ps.ipaRounds i).2 ≠ 0

private theorem readVecRepresented {α : Type} (n : Nat) (r : Fin n → ProofReader α)
    (enc : Fin n → α → List UInt8) (f : Fin n → α)
    (read : ∀ i rest, (r i).run (enc i (f i) ++ rest) = some (f i, rest)) (rest : List UInt8) :
    (readVec n r).run (serializeVec n enc f ++ rest) = some (f, rest) := by
  induction n generalizing rest with
  | zero =>
      simp only [readVec, serializeVec_zero, List.nil_append, StateT.run_pure, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq, and_true]
      funext i
      exact i.elim0
  | succ n ih =>
      rw [serializeVec_succ, List.append_assoc]
      simp only [readVec, readCons_eq, StateT.run_bind, read, Option.bind_eq_bind, Option.bind_some]
      rw [ih (fun i => r i.succ) (fun i => enc i.succ) (fun i => f i.succ) (fun i rest => read i.succ rest)]
      simp only [Option.bind_some, StateT.run_pure, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq, and_true]
      exact Fin.cons_self_tail f

private theorem readGridRepresented {α : Type} {m n : Nat} {r : ProofReader α}
    {enc : α → List UInt8} {f : Fin m → Fin n → α}
    (read : ∀ i j rest, r.run (enc (f i j) ++ rest) = some (f i j, rest)) (rest : List UInt8) :
    (readGrid m n r).run (serializeGrid m n enc f ++ rest) = some (f, rest) :=
  readVecRepresented _ _ _ _ (fun i rest => readVecRepresented _ _ _ _ (read i) rest) rest

private theorem scalarRead (s : Fp) (rest : List UInt8) :
    scalarReader.run (scalarBytesRaw s ++ rest) = some (s, rest) :=
  scalarReader_eq_some_iff.mpr rfl

private theorem pointRead {p : VestaG} (nonzero : p ≠ 0) (rest : List UInt8) :
    pointReader.run (pointBytesCompressed p ++ rest) = some (p, rest) :=
  pointReader_eq_some_iff.mpr ⟨nonzero, rfl⟩

private theorem pairBytes (p : VestaG × VestaG) :
    serializePointPair p = pointBytesCompressed p.1 ++ pointBytesCompressed p.2 := rfl

private theorem pairRead {pair : VestaG × VestaG} (nonzero : pair.1 ≠ 0 ∧ pair.2 ≠ 0) (rest : List UInt8) :
    pointPairReader.run (serializePointPair pair ++ rest) = some (pair, rest) := by
  rw [pairBytes, List.append_assoc]
  simp only [pointPairReader, StateT.run_bind, Option.bind_eq_bind]
  rw [pointRead nonzero.1, Option.bind_some, pointRead nonzero.2, Option.bind_some, StateT.run_pure]
  exact congrArg (fun p => some (p, rest)) (Prod.eta pair)

private theorem permRead {last : Bool} (e : PermSetEval Fp) (shape : e.lastEval.isSome = last)
    (rest : List UInt8) : (permSetReader last).run (serializePermSet e ++ rest) = some (e, rest) := by
  obtain ⟨e, next, extra⟩ := e
  cases extra with
  | none =>
      have eq : last = false := shape.symm
      subst last
      have bytes : serializePermSet ⟨e, next, none⟩ ++ rest =
          scalarBytesRaw e ++ (scalarBytesRaw next ++ rest) := by
        simp only [serializePermSet, scalarBytesRaw, Option.map_none, Option.getD_none, List.append_nil, List.append_assoc]
      rw [bytes]
      simp only [permSetReader, Option.isSome_none, StateT.run_bind, Option.bind_eq_bind, Bool.false_eq_true, ite_false]
      rw [scalarRead e, Option.bind_some, scalarRead next, Option.bind_some, StateT.run_pure]
      rfl
  | some lastEval =>
      have eq : last = true := shape.symm
      subst last
      have bytes : serializePermSet ⟨e, next, some lastEval⟩ ++ rest =
          scalarBytesRaw e ++ (scalarBytesRaw next ++ (scalarBytesRaw lastEval ++ rest)) := by
        simp only [serializePermSet, scalarBytesRaw, Option.map_some, Option.getD_some, List.append_assoc]
      rw [bytes]
      simp only [permSetReader, Option.isSome_some, StateT.run_bind, Option.bind_eq_bind, ite_true]
      rw [scalarRead e, Option.bind_some, scalarRead next, Option.bind_some, scalarRead lastEval,
        Option.bind_some, StateT.run_pure]
      rfl

private theorem lookupRead (e : LookupEval Fp) (rest : List UInt8) :
    lookupReader.run (serializeLookup e ++ rest) = some (e, rest) := by
  obtain ⟨p, next, input, inv, table⟩ := e
  have bytes : serializeLookup ⟨p, next, input, inv, table⟩ =
      scalarBytesRaw p ++ scalarBytesRaw next ++ scalarBytesRaw input ++ scalarBytesRaw inv ++ scalarBytesRaw table := rfl
  rw [bytes]
  simp only [lookupReader, List.append_assoc, StateT.run_bind, Option.bind_eq_bind]
  rw [scalarRead p, Option.bind_some, scalarRead next, Option.bind_some, scalarRead input, Option.bind_some,
    scalarRead inv, Option.bind_some, scalarRead table, Option.bind_some, StateT.run_pure]
  rfl

private theorem readNext {α β : Type} {reader : ProofReader α} {receive : α → ProofReader β}
    {before after : List UInt8} {value : α} (run : reader.run before = some (value, after)) :
    (reader >>= receive).run before = (receive value).run after := by
  simp only [StateT.run_bind, run, Option.bind_eq_bind, Option.bind_some]

/-- Complete the canonical byte reader on the represented part of the proof
language, preserving even the suffix ignored by the original revision. -/
theorem RepresentedProof.read {shape : Shape} {ps : ProofString shape Fp VestaG}
    (valid : RepresentedProof ps) (rest : List UInt8) :
    (readProof? shape).run (serializeProof ps ++ rest) = some (ps, rest) := by
  have pointGrid {m n : Nat} {f : Fin m → Fin n → VestaG} (h : ∀ i j, f i j ≠ 0) (tail : List UInt8) :
      (readGrid m n pointReader).run (serializeGrid m n pointBytesCompressed f ++ tail) = some (f, tail) :=
    readGridRepresented (fun i j => pointRead (h i j)) tail
  have pointVec {n : Nat} {f : Fin n → VestaG} (h : ∀ i, f i ≠ 0) (tail : List UInt8) :
      (readVec n fun _ => pointReader).run (serializeVec n (fun _ => pointBytesCompressed) f ++ tail) = some (f, tail) :=
    readVecRepresented _ _ _ _ (fun i => pointRead (h i)) tail
  have scalarGrid {m n : Nat} (f : Fin m → Fin n → Fp) (tail : List UInt8) :
      (readGrid m n scalarReader).run (serializeGrid m n scalarBytesRaw f ++ tail) = some (f, tail) :=
    readGridRepresented (fun i j => scalarRead (f i j)) tail
  have scalarVec {n : Nat} (f : Fin n → Fp) (tail : List UInt8) :
      (readVec n fun _ => scalarReader).run (serializeVec n (fun _ => scalarBytesRaw) f ++ tail) = some (f, tail) :=
    readVecRepresented _ _ _ _ (fun i => scalarRead (f i)) tail
  have pairs (tail : List UInt8) :
      (readGrid shape.numProofs shape.numLookups pointPairReader).run
        (serializeGrid shape.numProofs shape.numLookups serializePointPair
          (fun p l => (ps.lookupPermutedInput p l, ps.lookupPermutedTable p l)) ++ tail) =
        some ((fun p l => (ps.lookupPermutedInput p l, ps.lookupPermutedTable p l)), tail) :=
    readGridRepresented (fun p l => pairRead ⟨valid.lookupInput p l, valid.lookupTable p l⟩) tail
  have permutations (tail : List UInt8) :
      (readVec shape.numProofs (fun _ => readVec shape.numPermutationSets
        (fun s => permSetReader (decide (s.val + 1 < shape.numPermutationSets))))).run
        (serializeGrid shape.numProofs shape.numPermutationSets serializePermSet ps.permutationSetEvals ++ tail) =
        some (ps.permutationSetEvals, tail) :=
    readVecRepresented _ _ _ _ (fun p rest => readVecRepresented _ _ _ _
      (fun s => permRead _ (valid.last p s)) rest) tail
  have lookups (tail : List UInt8) :
      (readGrid shape.numProofs shape.numLookups lookupReader).run
        (serializeGrid shape.numProofs shape.numLookups serializeLookup ps.lookupEvals ++ tail) =
        some (ps.lookupEvals, tail) :=
    readGridRepresented (fun p l => lookupRead (ps.lookupEvals p l)) tail
  have rounds (tail : List UInt8) :
      (readVec shape.k fun _ => pointPairReader).run
        (serializeVec shape.k (fun _ => serializePointPair) ps.ipaRounds ++ tail) = some (ps.ipaRounds, tail) :=
    readVecRepresented _ _ _ _ (fun i => pairRead (valid.rounds i)) tail
  simp only [serializeProof, List.append_assoc]
  unfold readProof?
  rw [readNext (pointGrid valid.advice _), readNext (pairs _), readNext (pointGrid valid.permutation _),
    readNext (pointGrid valid.lookup _), readNext (pointRead valid.random _), readNext (pointVec valid.quotient _)]
  rw [readNext (scalarGrid ps.instanceEvals _), readNext (scalarGrid ps.adviceEvals _),
    readNext (scalarVec ps.fixedEvals _), readNext (scalarRead ps.vanishingRandomEval _),
    readNext (scalarVec ps.permutationCommonEvals _), readNext (permutations _), readNext (lookups _)]
  rw [readNext (pointRead valid.multiopen _), readNext (scalarVec ps.multiopenU _),
    readNext (pointRead valid.ipa _), readNext (rounds _), readNext (scalarRead ps.ipaC _),
    readNext (scalarRead ps.ipaF _), StateT.run_pure]
  rfl

end Zcash.Runtime.Historical.BranchProbe.LocalOriginalGates
