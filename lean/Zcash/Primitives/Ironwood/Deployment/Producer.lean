import Zcash.Primitives.Ironwood.Deployment
import Zcash.Primitives.Ironwood.Deployment.ProducerBytes

namespace Zcash.Primitives.Ironwood.Deployment

open Zcash Zcash.Common Zcash.Snark Zcash.Pools.Orchard.Statement.Ironwood
open Zcash.Circuits.Action (actionCircuit actionCircuit_publicInputRows_zero)

local instance : Inhabited VestaG := ⟨0⟩

/-- The basis-indexed representation table of the canonical Action key.
These are algebraic coordinates, not captured key bytes or proof witnesses. -/
structure ProducerTable (pp : ProofParams) where
  representations : (basis : AugmentedIndex (2 ^ (AdaptiveActionStatementShape pp).k) → VestaG) →
    List (AlgebraicPoint (F := Fp) basis)
  length_le : ∀ basis, (representations basis).length ≤ adaptiveStatementFixedRepresentationLimit
  fixed : ∀ basis i,
    (∃ rotation, (i, rotation) ∈ (adaptiveActionStatementVk pp basis).fixedQueryLayout) →
    ∃ ap ∈ representations basis, ap.point = (adaptiveActionStatementVk pp basis).fixedCommitment i
  permutation : ∀ basis (c : Fin (AdaptiveActionStatementShape pp).numPermutationColumns),
    ∃ ap ∈ representations basis, ap.point = (adaptiveActionStatementVk pp basis).permutationCommonCommitment c

/-- One basis-indexed online algebraic program, before supplying the selected
key's transcript scalar. Its proof and query annotations carry actual AGM
representations; this interface does not infer a program from byte acceptance.
The program may choose its public rows adaptively. -/
structure Producer (pp : ProofParams) where
  table : ProducerTable pp
  program : Fp → (basis : AugmentedIndex (2 ^ (AdaptiveActionStatementShape pp).k) → VestaG) →
    LabeledOracleComp (AdaptiveActionStatementTranscript pp) Fp (AlgebraicTranscriptQuery (F := Fp) basis)
      (AdaptiveActionStatementOutput pp basis (table.representations basis))
  Q : Nat
  queryBound : ∀ digest basis, (program digest basis).QueryBound Q

namespace Producer

variable {b : Input}

/-- There is one selected key. Supply its canonical digest to the producer
itself, rather than relabeling the result of a program run with another key. -/
def family (b : Input) (producer : Producer (params b)) : Family b where
  vkHash := fun _ _ => keyDigest postNu63.description
  fixedRepresentations := producer.table.representations
  fixedRepresentations_length_le := producer.table.length_le
  fixedRepresented := producer.table.fixed
  permutationCommonRepresented := producer.table.permutation
  adversary := producer.program (keyDigest postNu63.description)
  Q := producer.Q
  queryBound := producer.queryBound _

abbrev runAt (b : Input) (producer : Producer (params b)) (coins : (producer.family b).Coins) :=
  (producer.family b).runOutput (basis b) coins

/-- Replaying the concrete Halo2 table requires agreement only on the
producer's actual queries. The same labeled program and full output are
retained; in particular this does not replay a different proof at new coins. -/
theorem replay (producer : Producer (params b)) (traceCoins : (producer.family b).Coins)
    (agree : ∀ t ∈ ((producer.family b).adversary (basis b)).queries traceCoins,
      (producer.family b).halo2Coins t = traceCoins t) :
    producer.runAt b (producer.family b).halo2Coins = producer.runAt b traceCoins :=
  (LabeledOracleComp.run_queries_annotations_eq_of_agree agree).1

/-- Observable output correspondence for the actual invocation. Use the full
ordered columns (no commitment aliases) and compare the emitted serialization
with the original proof span. `points` is the producer-side wire domain;
permutation-slot well-formedness is already in its represented output.
For an external implementation the claim that this represented program
models *that* producer is separate, not established by these observations. -/
structure Emits (b : Input) (producer : Producer (params b)) : Prop where
  rows : adaptiveActionStatementRawInstances (params b)
    (producer.runAt b (producer.family b).halo2Coins).inputs = b.columns (deployed b)
  bytes : serializeProof (producer.runAt b (producer.family b).halo2Coins).toAlgebraicWfProof.proof.1 =
    b.proof.data.toList
  points : WirePoints (producer.runAt b (producer.family b).halo2Coins).toAlgebraicWfProof.proof.1

/-- A finite read trace of the same represented program suffices. No equality
of tables on unqueried transcript points is requested. -/
theorem Emits.ofTrace (producer : Producer (params b)) (traceCoins : (producer.family b).Coins)
    (agree : ∀ t ∈ ((producer.family b).adversary (basis b)).queries traceCoins,
      (producer.family b).halo2Coins t = traceCoins t)
    (rows : adaptiveActionStatementRawInstances (params b) (producer.runAt b traceCoins).inputs =
      b.columns (deployed b))
    (bytes : serializeProof (producer.runAt b traceCoins).toAlgebraicWfProof.proof.1 = b.proof.data.toList)
    (points : WirePoints (producer.runAt b traceCoins).toAlgebraicWfProof.proof.1) : Emits b producer := by
  have same := producer.replay traceCoins agree
  exact ⟨by rw [same]; exact rows, by rw [same]; exact bytes, by rw [same]; exact points⟩

/-- On an accepted input, the reader has already checked the wire domain of
the represented producer's exact serialization. The supplied rows and bytes
still bind that producer to this invocation. -/
theorem Emits.ofAccepted {producer : Producer (params b)} (accepted : b.Accepted postNu63)
    (rows : adaptiveActionStatementRawInstances (params b)
      (producer.runAt b (producer.family b).halo2Coins).inputs = b.columns (deployed b))
    (bytes : serializeProof (producer.runAt b (producer.family b).halo2Coins).toAlgebraicWfProof.proof.1 =
      b.proof.data.toList) : Emits b producer := by
  refine ⟨rows, bytes, ?_⟩
  have reader := accepted.canonical
  have shapeEq : postNu63.shape b.actions.length = shape b :=
    (Keygen.actionShapeFor_eq_fixtureShape b.actions.length).symm
  rw [shapeEq, ← bytes] at reader
  obtain ⟨_, read, _⟩ := reader
  exact WirePoints.of_read_serialize
    (producer.runAt b (producer.family b).halo2Coins).proofData.wellFormed read

private theorem rawInputs_injective (pp : ProofParams) :
    Function.Injective (adaptiveActionStatementRawInstances pp) := by
  intro xs ys eq
  funext p
  have all := congrFun eq p
  have rows := congrArg (fun cols : List (List Fp) => cols.getD 0 []) all
  have len : 0 < (AdaptiveActionStatementShape pp).numInstanceColumns := by
    rw [adaptiveActionStatement_numInstanceColumns]
    decide
  simp only [adaptiveActionStatementRawInstances] at rows
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using len),
    List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using len),
    List.getElem_ofFn, List.getElem_ofFn] at rows
  -- The sole declared column includes all ten fields, in circuit order.
  change actionCircuit.publicInputRows (xs p) ⟨0⟩ = actionCircuit.publicInputRows (ys p) ⟨0⟩ at rows
  rw [actionCircuit_publicInputRows_zero, actionCircuit_publicInputRows_zero] at rows
  have elems := Vector.toList_inj.mp rows
  exact (Function.LeftInverse.injective (f := fun x : Zcash.Circuits.Action.PublicInputs Fp => toElements x)
    (g := fun xs => fromElements xs) ProvableType.fromElements_toElements) elems

/-- Derive the three matching facts from key configuration, injective
ordered column serialization, and the proof writer/reader round trip. -/
theorem Emits.toMatches {producer : Producer (params b)} (emits : Emits b producer) (h : Supported b) :
    Matches h (producer.family b) := by
  refine ⟨rfl, rawInputs_injective _ (emits.rows.trans (columns h).symm), ?_⟩
  rw [← emits.bytes]
  exact emits.points.read_serialize (producer.runAt b (producer.family b).halo2Coins).proofData.wellFormed

/-- The verifier's statement-bound Halo2 challenges, at the same proof and
coins used by the adapter. The representation table does not supply these
challenges, even if the program itself queried a subset of them. -/
theorem Emits.transcript {producer : Producer (params b)} (emits : Emits b producer) :
    let f := producer.family b
    let out := producer.runAt b f.halo2Coins
    f.runRecord (basis b) f.halo2Coins =
      deriveChallengesForStatement halo2Transcript (keyDigest postNu63.description)
        (fun p c => (deployed b).commit ((b.columns (deployed b) p).getD c []))
        out.toAlgebraicWfProof.proof.1 := by
  let f := producer.family b
  let out := producer.runAt b f.halo2Coins
  let commitRows (rows : RawInstances (shape b) Fp) (p : Fin (shape b).numProofs) (c : Nat) :=
    adaptiveActionStatementCommitColumn (params b) (basis b) ((rows p).getD c [])
  have canonical : commitRows (adaptiveActionStatementRawInstances (params b) out.inputs) =
      adaptiveActionStatementInstanceCommitment (params b) (basis b) out.inputs :=
    adaptiveActionStatementValidatedInstances_commitments (params b) (basis b) out.inputs
  have commitments := canonical.symm.trans (congrArg commitRows emits.rows)
  exact (f.runRecord_halo2Coins (basis b) postNu63.description rfl).trans
    (congrArg (fun cols => deriveChallengesForStatement halo2Transcript (keyDigest postNu63.description)
      cols out.toAlgebraicWfProof.proof.1) commitments)

end Producer

end Zcash.Primitives.Ironwood.Deployment
