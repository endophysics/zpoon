import Zcash.Validation.Historical.Ironwood.Producer

namespace Downstream.ActionProducer

open Zcash Zcash.Common Zcash.Snark Zcash.Primitives.Ironwood Zcash.Primitives.Ironwood.Deployment
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Pools.Orchard.Statement (Primitives)
open Zcash.Pools.Orchard.Statement.Ironwood (Compatible)

local instance : Inhabited VestaG := ⟨0⟩

variable {b : Input} {pp : ProofParams}

private abbrev Basis (pp : ProofParams) := AugmentedIndex (2 ^ (AdaptiveActionStatementShape pp).k) → VestaG
private abbrev Rows (pp : ProofParams) := Fin pp.numProofs → Zcash.Circuits.Action.PublicInputs Fp

private abbrev instances (xs : Rows pp) (g : Basis pp) :=
  canonicalAdaptiveStatementInstanceRepresentation pp g xs

/-- A modeled response computes a represented proof after one concrete oracle
answer. Its proof points and prefix coverage are inputs; no private Action
witness, `Matches`, or proof verification verdict is an input to the program. -/
abbrev Response (table : ProducerTable pp) (xs : Rows pp) :=
  (g : Basis pp) → Fp → OnlineMemberProofData
    (vk := adaptiveActionStatementVk pp g)
    (instanceCommitment := adaptiveActionStatementInstanceCommitment pp g xs) g
    (adaptiveStatementInstanceRepresentationList (instances xs g) ++ table.representations g)

/-- This producer's single query absorbs the configured key and the original
ordered public-instance commitments, with coordinates computed from the rows. -/
def checkpoint (xs : Rows pp) (g : Basis pp) (digest : Fp) : AdaptiveActionStatementTranscript pp :=
  ⟨.scalar digest :: (adaptiveStatementInstanceRepresentationList (instances xs g)).map
      (fun a => .point a.point), by
    simp only [List.length_cons, List.length_map, adaptiveStatementInstanceRepresentationList_length]
    let s := AdaptiveActionStatementShape pp
    let n := adaptiveStatementInitLength s
    have finish : n ≤ preIpaLen s n 10 := by simp [preIpaLen]; omega
    simpa only [s, n, adaptiveStatementInitLength, Nat.succ_eq_add_one, Nat.add_comm] using
      finish.trans (Nat.le_add_right _ (3 * s.k))⟩

theorem checkpoint_is_initial (xs : Rows pp) (g : Basis pp) (digest : Fp) :
    (checkpoint xs g digest).val =
      initialTranscript digest (adaptiveActionStatementInstanceCommitment pp g xs) := by
  simp only [checkpoint, initialTranscript, absorbInstanceCommitments,
    adaptiveStatementInstanceRepresentationList, List.map_flatten, List.map_ofFn,
    Function.comp_def, canonicalAdaptiveStatementInstanceRepresentation_point]

private theorem groupPoints_map (xs : List VestaG) :
    transcriptGroupPoints (xs.map (TranscriptElt.point (F := Fp))) = xs := by
  induction xs with
  | nil => rfl
  | cons p tail ih => simp only [List.map_cons, transcriptGroupPoints, ih]

private def queryLabel (xs : Rows pp) (g : Basis pp) (digest : Fp) :
    AlgebraicTranscriptQuery (F := Fp) g (checkpoint xs g digest) where
  representedPoints := adaptiveStatementInstanceRepresentationList (instances xs g)
  points_eq := by
    change _ = transcriptGroupPoints
      ((adaptiveStatementInstanceRepresentationList (instances xs g)).map (fun a => .point a.point))
    simpa only [List.map_map, Function.comp_def] using
      (groupPoints_map ((adaptiveStatementInstanceRepresentationList (instances xs g)).map
        AlgebraicPoint.point)).symm

private def responseOutput {table : ProducerTable pp} {xs : Rows pp} (response : Response table xs)
    (g : Basis pp) (answer : Fp) : AdaptiveActionStatementOutput pp g (table.representations g) :=
  ⟨xs, instances xs g, fun _ _ => rfl, response g answer⟩

/-- Online one-query program with a transcript-dependent continuation. The
canonical instance commitments/representations and the query bound are
constructed here, not part of the assumed response certificate. This is a
modeled worker, not a proof of correspondence for a Rust prover. -/
def modeled (table : ProducerTable pp) (xs : Rows pp) (response : Response table xs) : Producer pp where
  table := table
  program := fun digest g => .query (checkpoint xs g digest) (queryLabel xs g digest) fun answer =>
    .pure (responseOutput response g answer)
  Q := 1
  queryBound := fun _ _ => .query fun _ => .pure _ 0

private abbrev originalQuery (h : Supported b) :=
  checkpoint (statements h) (basis b) (keyDigest postNu63.description)

private theorem modeledQueries (h : Supported b) {table : ProducerTable (params b)}
    (response : Response table (statements h)) (coins : AdaptiveActionStatementTranscript (params b) → Fp) :
    (((modeled table (statements h) response).family b).adversary (basis b)).queries coins =
      [originalQuery h] := rfl

private theorem modeledOutput (h : Supported b) {table : ProducerTable (params b)}
    (response : Response table (statements h)) (coins : AdaptiveActionStatementTranscript (params b) → Fp) :
    (modeled table (statements h) response).runAt b coins =
      responseOutput response (basis b) (coins (originalQuery h)) := rfl

/-- The modeled execution fixes every input row by its physical Action index.
A trace need only report the answer at its one checkpoint. Proof identity is
derived from the writer/reader bridge, not supplied as a parse equality. -/
theorem modeled_emits (h : Supported b) (table : ProducerTable (params b))
    (response : Response table (statements h))
    (traceCoins : ((modeled table (statements h) response).family b).Coins)
    (answer : ((modeled table (statements h) response).family b).halo2Coins (originalQuery h) =
      traceCoins (originalQuery h))
    (sent : serializeProof (response (basis b) (traceCoins (originalQuery h))).algebraicProof.erase =
      b.proof.data.toList)
    (encodable : WirePoints (response (basis b) (traceCoins (originalQuery h))).algebraicProof.erase) :
    (modeled table (statements h) response).Emits b := by
  refine Producer.Emits.ofTrace (modeled table (statements h) response) traceCoins ?_ ?_ ?_ ?_
  · intro t mem
    rw [modeledQueries h response, List.mem_singleton] at mem
    subst t
    exact answer
  · rw [modeledOutput h response]
    exact columns h
  · rw [modeledOutput h response]
    exact sent
  · rw [modeledOutput h response]
    exact encodable

/-- Public downstream consumer: for the original selected site and its
modeled response, an ordered witness return *or* the classified failure.
The example supplies neither wire-point conditions, full-parse equality,
nor event exclusions. -/
theorem modeled_local {scope : MixedBlockValidation.Prepared}
    (site : LocalAuthorization.Site LocalDecision.check scope)
    (modern : site.source.revision = .postNu63)
    (table : ProducerTable (params (input site.source site.plan)))
    (response : Response table (statements (site.supportedPostNu63 modern)))
    (sent : let h := site.supportedPostNu63 modern
      let f := (modeled table (statements h) response).family (input site.source site.plan)
      serializeProof (response (basis (input site.source site.plan))
        (f.halo2Coins (originalQuery h))).algebraicProof.erase = (input site.source site.plan).proof.data.toList)
    {p : Primitives} (agree : Compatible p) :
    let b := input site.source site.plan
    let f := (modeled table (statements (site.supportedPostNu63 modern)) response).family b
    (∃ ws, Extracted b f p ws) ∨ Failure f := by
  let h := site.supportedPostNu63 modern
  let worker := modeled table (statements h) response
  exact site.producerAlternatives modern ⟨worker, columns h, sent⟩ agree

/-- Control: an identity in the right half of any IPA round makes this
well-formed serialization impossible at the accepted site, independently
of every cryptographic event exclusion. -/
theorem identity_ipa_not_emitted {scope : MixedBlockValidation.Prepared}
    (site : LocalAuthorization.Site LocalDecision.check scope)
    (modern : site.source.revision = .postNu63)
    {ps : ProofString (postNu63.shape (input site.source site.plan).actions.length) Fp VestaG}
    (wf : PsWellFormed ps) (i : Fin (postNu63.shape (input site.source site.plan).actions.length).k)
    (identity : (ps.ipaRounds i).2 = 0) :
    serializeProof ps ≠ (input site.source site.plan).proof.data.toList := by
  intro bytes
  obtain ⟨_, read, _⟩ := (site.formalPostNu63 modern).canonical
  rw [← bytes] at read
  exact (WirePoints.of_read_serialize wf read).ipaRight i identity

/-- Control: a different emitted byte span cannot be treated as this modeled
run's parsed proof, even when the ordered public rows agree. -/
theorem different_response_no_match (h : Supported b) (table : ProducerTable (params b))
    (response : Response table (statements h))
    (different : let f := (modeled table (statements h) response).family b
      serializeProof (response (basis b) (f.halo2Coins (originalQuery h))).algebraicProof.erase ≠
        b.proof.data.toList) : ¬ Matches h ((modeled table (statements h) response).family b) := by
  intro linked
  exact different (serializeProof_eq_of_readProof?_eq_some linked.proof)

end Downstream.ActionProducer
