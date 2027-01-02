-- The selected concrete Action verifier is an opt-in legacy import.
import Zcash.Runtime.Historical.SproutAssurance
import Zcash.Chain.Historical.Monetary.ReturnedSprout
import Zcash.Validation.Historical.Ironwood.Producer

namespace Zcash.Chain.Historical.Monetary

open Branch Selection Zcash.Runtime.Historical.BranchProbe
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood
open Zcash.Pools.Sprout.Statement
open Zcash.Primitives.Ironwood.Deployment
open Zcash.Pools.Orchard.Statement (Primitives)

/-- The only Action-specific inputs are a represented producer that emitted
the original proof, pointwise exclusions for that producer, and the same
return's Binding-opening conditions. Selected support and deployment
matching are derived using the returned verifier site. -/
structure ReturnedActionSecurity {result} (site : Zcash.Chain.Historical.Ironwood.LocalSite result)
    (primitives : Primitives) where
  run : site.ProducerRun
  exclusions : Exclusions run.family
  residual : ∀ ws, Extracted (input site.source site.plan) run.family primitives ws →
    ResidualConditions Pallas.group
      (RedPallas.algorithms LocalDecision.aggregate) site.source site.plan site ws

def FullLocalOpeningSecurity.ofProducer {keys primitives e}
    (era : ActionEra e.result.prepared) (compatible : Zcash.Pools.Orchard.Statement.Ironwood.Compatible primitives)
    (sapling : JointSaplingSecurity keys e)
    (action : ∀ {result}, result = e.result →
      ∀ (slot : Nat) (site : Zcash.Chain.Historical.Ironwood.LocalSite result),
        ReturnedActionAt slot site → ReturnedActionSecurity site primitives) :
    FullLocalOpeningSecurity keys primitives e := by
  refine ⟨compatible, ?_, sapling⟩
  intro result same slot site reached
  have active : result.checked.scope.prepared.era.hasIronwood = true := by
    change result.prepared.era.hasIronwood = true
    rw [same]
    rcases era with h | h <;> simp [h, Zcash.Upgrades.Historical.Era.hasIronwood]
  have modern := site.postNu63_of_active active
  let selected := action same slot site reached
  exact ⟨selected.run.family, ⟨site.supportedPostNu63 modern, selected.run.matches modern⟩,
    selected.exclusions, selected.residual⟩

/-- Availability comes from the actual finisher inventory and the scoped
security of its original calls. This constructor does not take ghost holdings,
creator availability, or a proposed accounting family. -/
theorem FullLocalReplay.available {p : Interpreters} {primitives book key result keys e}
    {extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e}
    (scope : ReplayScope book key result e) (seen : LocalProofObserved p LocalDecision.check .fullLocal (some keys) e)
    (parent : StateInvariant e.before) (hash : p.blake = Blake2b256.hash) (era : ActionEra e.result.prepared) :
    ∃ family, FullLocalReplay (p := p) extract (e := e) family := by
  obtain ⟨out, same, done⟩ := seen
  have full := done.source.authorizedActions parent
  obtain ⟨family⟩ := authorizedFamily_of_fullLocal same done full parent hash era (extract e scope)
  exact ⟨⟨_, _, family⟩, scope, out, same, done, full, family, rfl⟩

/-- No independent choice premise is needed. The predicate of available
families already constrains Sapling witnesses to the designated transcript
return and Action witnesses to the designated producer return. -/
noncomputable def FullLocalReplay.extractionChoice {p : Interpreters} {primitives book key result keys}
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e) :
    ExtractionChoice p primitives (FullLocalReplay extract) :=
  ExtractionChoice.arbitrary (FullLocalReplay extract)

/-- A fresh block has one selected family. Changing only the proof of replay
membership or of availability cannot give the two consumers different rows. -/
theorem FullLocalReplay.extractionChoice_agrees {p : Interpreters} {primitives book key result keys e}
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    {left right : SelectedFamily p primitives e}
    (a : (FullLocalReplay.extractionChoice extract).Chosen left)
    (b : (FullLocalReplay.extractionChoice extract).Chosen right) : left = right :=
  a.unique b

/-- Read the owning scheduled job at the *same* slot as the Action opening,
its original source and transcript, the three verified roles, and the same
producer and binding returns. No authorization verdict is reinterpreted. -/
theorem JointActionSite.returnedAt {keys e p pool i source plan ws} {out : Finished LocalDecision.check}
    {security : FullLocalOpeningSecurity keys p e}
    (used : JointActionSite out e p security pool i source plan ws) :
    ∃ (same : out.result = e.result)
      (inventory : LocalAuthorization.Inventory LocalDecision.check out.result.checked.scope)
      (slot : Nat) (site : Zcash.Chain.Historical.Ironwood.LocalSite out.result)
      (ran : LocalAuthorization.runFor true LocalDecision.check out.result.checked.scope = .ok inventory)
      (indexed : inventory.val[slot]? = some site)
      (output : Zcash.Primitives.Ironwood.Deployment.Extracted
        (input site.source site.plan) (security.action same slot site ⟨inventory, ran, indexed⟩).family p ws),
      out.action = some inventory ∧
      (LocalAuthorization.jobs out.result.checked.scope inventory.fullCoverage)[slot]? = some source.job ∧
      site.source.Original e.result.prepared e.result.commitments.projection e.source.raw ∧
      site.source = source ∧ site.plan = plan ∧ source.pool = pool ∧ source.job.txIndex = i ∧
      ActionAuthorization.Verification (RedPallas.algorithms LocalDecision.aggregate) source plan ∧
      ∃ zero, ((security.action same slot site ⟨inventory, ran, indexed⟩).residual ws output).bindingReturned zero := by
  cases used with
  | @recorded inventory slot site ws same returned ran indexed poolEq ordinal original output =>
    have jobAt : (LocalAuthorization.jobs out.result.checked.scope inventory.fullCoverage)[slot]? =
        some site.source.job := by
      rw [← inventory.property, List.getElem?_map, indexed]
      rfl
    let reached : ReturnedActionAt slot site := ⟨inventory, ran, indexed⟩
    have verified := site.localVerification reached.full
    obtain ⟨zero, bound⟩ := ((security.action same slot site reached).residual ws output).binding verified.binding
    exact ⟨same, inventory, slot, site, ran, indexed, output, returned, jobAt, original, rfl, rfl,
      poolEq, ordinal, verified, zero, bound⟩

/-- The selected Sapling transcript is found in the returned inventory with
these keys, the prepared Sapling job at its corresponding slot, and the
original transaction ordinal. The same assignment and paired Binding return
justify the accounting rows. -/
theorem JointSaplingSite.returnedAt {check keys e security i tx ws} {out : Finished check}
    (used : JointSaplingSite out keys e security i tx ws) :
    ∃ (inventory : SaplingGroth16.LocalChecked keys out.result.checked.scope)
      (site : SaplingGroth16.LocalSite keys) (slot : Nat) (job : Job) (a : SaplingCircuit.Assignments),
      out.result = e.result ∧ out.sapling = some ⟨keys, inventory⟩ ∧ inventory.sites[slot]? = some site ∧
      (out.result.prepared.jobs.filter fun j => j.kind == .sapling)[slot]? = some job ∧
      site.Selected out.result.checked.scope job ∧ site.job.txIndex = i ∧
      SaplingGroth16.OpenedBundle (⟨out.result, inventory⟩ : SaplingGroth16.LocalAccepted keys)
        e.source.raw i tx site (SaplingCircuit.selected security.matrices) security.returns a ∧
      security.returns.proofs (SaplingCircuit.selected security.matrices)
        site.transcript = some ws ∧
      ∃ k, security.returns.binding site.transcript = some k ∧ security.returns.paired site.transcript ws k := by
  obtain ⟨inventory, site, a, same, returned, opened, projected, binding⟩ := used.certified
  obtain ⟨slot, indexed⟩ := opened.selected.recorded
  obtain ⟨job, jobAt, selected⟩ := inventory.atSite indexed
  exact ⟨inventory, site, slot, job, a, same, returned, indexed, jobAt, selected, opened.selected.owner,
    opened, projected, binding⟩

/-- A logical Action opening cannot claim a different pool or transaction
ordinal, even if the proof bytes, rows and balance all match. -/
theorem JointActionSite.wrongOwner {keys e p pool i source plan ws} {out : Finished LocalDecision.check}
    {security : FullLocalOpeningSecurity keys p e}
    (wrong : source.pool ≠ pool ∨ source.job.txIndex ≠ i) : ¬ JointActionSite out e p security pool i source plan ws := by
  intro used
  cases used with
  | recorded _ _ _ _ poolEq ordinal _ _ => exact wrong.elim (· poolEq) (· ordinal)

/-- Read back a physical retained ordinal on both branches. The whole edge
is transported, including parent, issuance and accepted transcript, not a
comparison of its contents or a lookup by block digest. -/
theorem SproutReplayCut.sharedAt {book key result common discarded fresh edge} {i : Nat}
    (cut : SproutReplayCut book key result common discarded fresh)
    (original : common.records.reverse[i]? = some edge) :
    book.current.active.records.reverse[i]? = some edge ∧ result.book.current.active.records.reverse[i]? = some edge := by
  have before := (List.getElem?_eq_some_iff.mp original).1
  constructor
  · rwa [cut.old.sproutChronology, List.getElem?_append_left before]
  · rwa [cut.new.sproutChronology, List.getElem?_append_left before]

/-- A post-rewind block ordinal resolves in the actual replay at its
relative offset. This includes sibling branches with repeated raw bytes. -/
theorem SproutReplayCut.freshAt {book key result common discarded fresh i edge}
    (cut : SproutReplayCut book key result common discarded fresh)
    (later : common.records.reverse.length ≤ i)
    (recorded : result.book.current.active.records.reverse[i]? = some edge) :
    fresh[i - common.records.reverse.length]? = some edge ∧ ReplayScope book key result edge := by
  rw [cut.new.sproutChronology, List.getElem?_append_right later] at recorded
  exact ⟨recorded, cut.scope (List.mem_of_getElem? recorded)⟩

/-- On a validated branch, the whole returned edge cannot occur at two
chronological ordinals. The proof uses the installed heights, not uniqueness
of bytes or of any proof payload. -/
theorem CutAncestry.returnedEdge_uniqueOrdinal {p path edge} {i j : Nat}
    (chain : CutAncestry p path) (left : path.records.reverse[i]? = some edge)
    (right : path.records.reverse[j]? = some edge) : i = j := by
  have h := chain.ledgerEpoch.2.1.2.1
  have li := h i (occurrence edge) (by simp only [occurrences, List.getElem?_map, left, Option.map_some])
  have ri := h j (occurrence edge) (by simp only [occurrences, List.getElem?_map, right, Option.map_some])
  omega

/-- Equality of the retained source trace transports the entire opening
lookup at the original ordinal, rather than merely the chosen values. -/
theorem ExtractedSuffix.openingAt_of_retained_trace {p primitives authority base initial old next oldEdges nextEdges oldLive nextLive}
    (kept : ExtractedSuffix p primitives authority base initial old oldEdges oldLive)
    (installed : ExtractedSuffix p primitives authority base initial next nextEdges nextLive)
    (samePrefix : installed.trace.take kept.trace.length = kept.trace)
    {i : Nat} (retained : i < base.records.length + kept.trace.length) :
    installed.openingAt i = kept.openingAt i := by
  simp only [ExtractedSuffix.openingAt_trace]
  split
  · rename_i afterCut
    have before : i - base.records.length < kept.trace.length := by omega
    have read := congrArg (fun xs : List (OpenedBlock p primitives) => xs[i - base.records.length]?) samePrefix
    rw [List.getElem?_take, ite_eq_left before] at read
    rw [read]
  · rfl

section SproutReturns

open Zcash.Pools.Sprout.Circuit Zcash.Pools.Sapling.Circuit.R1CS
open Zcash.Primitives.Groth16 JoinSplitPlan

/-- The extractor supplies data, not just existence. Its specification mentions
only the certified setup, original proof equation, public ports and R1CS. -/
def DesignatedSproutKnowledge (c : CertifiedCircuit) (row : ProofCall) (a : Assignment) : Prop :=
  HistoricalSetup.Association c.key c.artifact →
  SproutProofEquation c.key (groth16Scalars row.input.packed) row.input.proof →
  a.publicInputs = 1 :: groth16Scalars row.input.packed ∧ Satisfied c.artifact.system a

/-- The modeled producer/extractor run for this certified setup is fixed
outside the replay evidence. Its query includes the ticket, exact path,
both original ordinals and the full scheduled call (including the original
source buffer and proof input). `none` records no successful response.
The trace alone asserts neither verifier acceptance nor satisfaction. -/
structure SproutExtractionExperiment (p : Interpreters) (c : CertifiedCircuit) where
  response : (key : Selection.Ticket) → (path : Path) → (i j : Nat) →
    SproutProofAt p.blake path i j → Option Assignment

/-- A successful response of the fixed experiment and conditional circuit
knowledge are separate obligations at the very same call. -/
structure CertifiedSproutReturn {p : Interpreters} {c : CertifiedCircuit}
    (experiment : SproutExtractionExperiment p c) (key : Selection.Ticket) {path : Path} {i j : Nat}
    (call : SproutProofAt p.blake path i j) where
  assignment : Assignment
  returned : experiment.response key path i j call = some assignment
  knowledge : DesignatedSproutKnowledge c call.row assignment

theorem CertifiedSproutReturn.toKnowledge {p : Interpreters} {c : CertifiedCircuit}
    {experiment : SproutExtractionExperiment p c} {key path i j} {call : SproutProofAt p.blake path i j}
    (ret : CertifiedSproutReturn experiment key call) : call.row.Knowledge c.key c.artifact :=
  fun association eq => ⟨ret.assignment, ret.knowledge association eq⟩

/-- Supply evidence only for fresh calls. Replay membership is not a query
key and cannot change the response of the fixed experiment. -/
abbrev ReplaySproutReturns (p : Interpreters) (c : CertifiedCircuit) (book : Selection.Book) (key : Selection.Ticket)
    (chosen : Selection.Result) (experiment : SproutExtractionExperiment p c) :=
  ∀ {i j} (call : SproutProofAt p.blake chosen.book.current.active i j),
    ReplayScope book key chosen call.edge → CertifiedSproutReturn experiment key call

/-- Preserve the assignment component when adapting a knowledge certificate
at a particular returned call to the circuit's semantic projection. -/
def designatedSproutExtract {circuit : CircuitModel} {row : ProofCall}
    {Knowledge : circuit.Assignment → Prop} (returned : { a // Knowledge a })
    (readback : ∀ a, Knowledge a → row.LocalGroth16 → circuit.Satisfies row.input a)
    (correspondence : row.CircuitCorrespondence circuit) : SproutExtractionReturn circuit row :=
  ⟨returned.val, readback returned.val returned.property, correspondence⟩

/-- Use the very assignment designated at this occurrence. The selected
circuit and packing lemmas discharge correspondence, not extraction. -/
def certifiedSproutExtract {p : Interpreters} {book key chosen} (c : CertifiedCircuit)
    {experiment : SproutExtractionExperiment p c} (returns : ReplaySproutReturns p c book key chosen experiment)
    {i j} (call : SproutProofAt p.blake chosen.book.current.active i j)
    (member : ReplayScope book key chosen call.edge) : SproutExtractionReturn (selectedCircuit c.artifact) call.row :=
  designatedSproutExtract (circuit := selectedCircuit c.artifact) (row := call.row)
    (Knowledge := DesignatedSproutKnowledge c call.row)
    ⟨(returns call member).assignment, (returns call member).knowledge⟩
    (fun _ knowledge accepted => by
      obtain ⟨actual, eq⟩ := accepted.equation
      rw [actual.unique c.key] at eq
      refine ⟨accepted.revision, accepted.keyIdentity, ?_, knowledge c.toFileCertificate.association eq⟩
      rw [call.packed, accepted.revision, groth16Scalars_val])
    (ProofCall.selectedCorrespondence c.recognized call.packed)

end SproutReturns

/-- Both Sprout geometry and the exact local proof equation are obtained from
the worker returns. No setup, extraction or private holdings are involved. -/
theorem localReturnedSproutChecks
    {p providers realize limit book key result}
    (laws : StateIOExchanges p providers (replayBackend providers realize))
    (trees : providers.localSprout = true)
    (ownsProof : ∀ b, Returned (backend providers) b → JoinSplitProofAuthorizer providers (realize b))
    (hash : p.blake = Blake2b256.hash)
    (ran : Returned (publishRetained providers limit realize book key) result) (success : result.status = .published)
    (domain : ∀ e, ReplayScope book key result e → ActionEra e.result.prepared) :
    (∀ e, ReplayScope book key result e → SproutReplaySource p providers.script e) ∧
    (∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → call.row.LocalGroth16) := by
  have source : ∀ e, ReplayScope book key result e → SproutReplaySource p providers.script e := by
    obtain ⟨_, _, _, _, owned, _, rewound, suffix, _, seen, _⟩ := publishRetained_sproutSource laws trees ran success
    exact fun e member => seen e (member.on_suffix owned rewound suffix)
  have proof : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → call.row.LocalGroth16 := by
    obtain ⟨_, _, _, _, owned, _, rewound, suffix, _, seen, _⟩ := publishRetained_groth16 laws ownsProof ran success
    intro i j call reached
    have revision := actionEraSproutGroth16 (source call.edge reached).1 (domain call.edge reached) call.checked
    exact (seen call.edge (reached.on_suffix owned rewound suffix)).checkedLocal
      (by simpa only [hash] using call.checked) revision
  exact ⟨source, proof⟩

/-- Bind the designated per-call extraction function to Sprout equations and
source geometry read from the same concrete publication. Signature readback
is separate and cannot substitute for proof acceptance. -/
noncomputable def localReturnedSproutReplay
    {p providers realize limit book key result circuit sha512}
    (laws : StateIOExchanges p providers (replayBackend providers realize))
    (trees : providers.localSprout = true)
    (ownsProof : ∀ b, Returned (backend providers) b → JoinSplitProofAuthorizer providers (realize b))
    (hash : p.blake = Blake2b256.hash)
    (ran : Returned (publishRetained providers limit realize book key) result) (success : result.status = .published)
    (domain : ∀ e, ReplayScope book key result e → ActionEra e.result.prepared)
    (signature : ReplaySproutSignature p sha512 book key result)
    (extract : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → SproutExtractionReturn circuit call.row) :
    ReturnedSproutReplay p providers.script circuit sha512 book key result :=
  let checks := localReturnedSproutChecks laws trees ownsProof hash ran success domain
  ⟨checks.1, checks.2, signature, extract⟩

open Zcash.Runtime.Historical.BranchProbe.WorkerPublication

/-- Neutral monetary publication from a returned replay and its per-attempt
readback. Cut ancestry supplies the actual parents; the returned finisher
supplies the proof families. -/
theorem fullLocalPublishedOfReturn
    {p book key result keys localKeys base primitives notes witnesses subsequent priorEdges priorInventory}
    {check : Checker IO}
    (observed : ∀ c x (ok : Checked c x), Returned (check c x) (.ok ok) →
      LocalProofObserved p LocalDecision.check .fullLocal localKeys (recorded ok))
    (keysSelected : localKeys = some keys)
    (pedersen : p.pedersen = Zcash.Primitives.Pedersen.Protocol.tree)
    (hash : p.blake = Blake2b256.hash)
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (contenders : ∀ tip ∈ eligible book, SourceTotal tip.path (score tip))
    (withinCut : book.current.active.records.length - key.ancestor ≤ priorEdges.length)
    (ran : Returned (publishM check book key) result)
    (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    (security : ∀ e, ReplayScope book key result e →
      ReplayEdgeSecurity cut incumbent key result (FullLocalReplay.extractionChoice extract) e) :
    Published key result incumbent ReplaySelected (FullLocalReplay.extractionChoice extract).Chosen := by
  obtain ⟨tip,common,fresh,picked,owned,agrees,rewound,suffix,sources,seen,_⟩ :=
    publishM_returned observed ran success
  have best := choose_best (work := score) (rank := Tip.rank) (xs := eligible book) (nomination picked).1
  obtain ⟨member,allowed⟩ := eligible_iff.mp best.1
  have greatest : Greatest book.tips book.limits book.current.active tip := by
    refine ⟨member,allowed,score tip,contenders tip best.1,?_⟩
    intro u known policy w total
    have eligible := eligible_iff.mpr ⟨known,policy⟩
    rw [total_unique total (contenders u eligible)]
    exact best.2 u eligible
  refine publication_of_suffix cut incumbent old ?_ pedersen withinCut
    owned greatest agrees rewound suffix sources (fun e mem => .localProofs (seen e mem))
    (FullLocalReplay.extractionChoice extract) security ?_
  · rintro e _ ⟨scope, evidence⟩
    exact .inr ⟨keys,extract e scope,evidence⟩
  · intro e mem parent era
    have scope : ReplayScope book key result e := ⟨tip,common,fresh,owned,rewound,suffix,mem⟩
    exact FullLocalReplay.available scope (keysSelected ▸ seen e mem) parent hash era

/-- Acknowledged returns on the spool route feed the same family constructor.
No second checked incumbent history is needed: secure-cut ancestry already
provides the parent invariant for every reached edge. -/
theorem streamedFullLocalPublished
    {p providers realize context spool spoolFailed limit book key result keys base primitives notes witnesses subsequent
      priorEdges priorInventory}
    (laws : LocalIOExchanges p providers (replayBackend providers realize) .fullLocal)
    (keysSelected : providers.localSapling = some keys)
    (pedersen : p.pedersen = Zcash.Primitives.Pedersen.Protocol.tree)
    (hash : p.blake = Blake2b256.hash)
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (contenders : ∀ tip ∈ eligible book, RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (withinCut : book.current.active.records.length - key.ancestor ≤ priorEdges.length)
    (ran : Returned (chooseRetained providers realize (persistAttempt context spool spoolFailed) limit book key) result)
    (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    (security : ∀ e, ReplayScope book key result e →
      ReplayEdgeSecurity cut incumbent key result (FullLocalReplay.extractionChoice extract) e) :
    Published key result incumbent ReplaySelected (FullLocalReplay.extractionChoice extract).Chosen :=
  fullLocalPublishedOfReturn
    (fun _ _ _ done => attemptWithLocalIronwood_observed laws (persistAttempt_readback done))
    keysSelected pedersen hash cut incumbent old (fun t mem => (contenders t mem).work)
    withinCut ran success extract security

/-- Source geometry, proof acceptance, and the signature role are one
readback from the spooled replay, with no producer or setup assumption. -/
theorem streamedReturnedSproutChecks
    {p providers realize context spool spoolFailed limit book key result}
    {signatureMode : JoinSplitPlan.LocalSignatureMode}
    (laws : StateIOExchanges p providers (replayBackend providers realize))
    (trees : providers.localSprout = true)
    (ownsProof : ∀ b, Returned (backend providers) b →
      JoinSplitProofAuthorizer providers (replayBackend providers realize b))
    (ownsSignatures : ∀ b, Returned (backend providers) b →
      JoinSplitSignatureAuthorizer signatureMode.deployment (realize b))
    (hash : p.blake = Blake2b256.hash)
    (ran : Returned (chooseRetained providers realize (persistAttempt context spool spoolFailed) limit book key) result)
    (success : result.status = .published)
    (domain : ∀ e, ReplayScope book key result e → ActionEra e.result.prepared) :
    (∀ e, ReplayScope book key result e → SproutReplaySource p providers.script e) ∧
    (∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → call.row.LocalGroth16) ∧
    ReplaySproutSignature p Ed25519.concreteSha512 book key result := by
  let Seen (edge : Edge) : Prop :=
    SproutReplaySource p providers.script edge ∧ LocalSproutGroth16 p edge ∧
      MixedBlockValidation.LocalJoinSplitAuthorization signatureMode.deployment p.blake edge.result
  have observed c x (ok : Checked c x)
      (done : Returned (persistAttempt context spool spoolFailed
        (attemptWith providers limit (replayBackend providers realize)) c x) (.ok ok)) : Seen (recorded ok) := by
    have checked := persistAttempt_readback done
    exact ⟨attemptWith_sproutSource laws trees checked, attemptWith_groth16_installed laws ownsProof checked,
      attemptWith_joinsplitAuthorization laws (fun b issued => replayBackend_signatureAuthorizer
        (ownsSignatures b issued)) checked⟩
  have actual : ∀ e, ReplayScope book key result e → Seen e := by
    obtain ⟨_,_,_,_,owned,_,rewound,suffix,_,seen,_⟩ := publishM_returned observed ran success
    exact fun e member => seen e (member.on_suffix owned rewound suffix)
  refine ⟨fun e mem => (actual e mem).1, ?_,
    localReplaySproutSignature (deployment := signatureMode.deployment) (fun e mem => (actual e mem).2.2)⟩
  intro i j call reached
  have verified := actual call.edge reached
  have revision := actionEraSproutGroth16 verified.1.1 (domain call.edge reached) call.checked
  exact verified.2.1.checkedLocal (by simpa only [hash] using call.checked) revision

/-- The spool authorizers identify proof and transaction-signature roles on
each actual fresh call before the user-supplied return is projected. -/
noncomputable def streamedReturnedSproutReplay
    {p providers realize context spool spoolFailed limit book key result circuit}
    {signatureMode : JoinSplitPlan.LocalSignatureMode}
    (laws : StateIOExchanges p providers (replayBackend providers realize))
    (trees : providers.localSprout = true)
    (ownsProof : ∀ b, Returned (backend providers) b →
      JoinSplitProofAuthorizer providers (replayBackend providers realize b))
    (ownsSignatures : ∀ b, Returned (backend providers) b →
      JoinSplitSignatureAuthorizer signatureMode.deployment (realize b))
    (hash : p.blake = Blake2b256.hash)
    (ran : Returned (chooseRetained providers realize (persistAttempt context spool spoolFailed) limit book key) result)
    (success : result.status = .published)
    (domain : ∀ e, ReplayScope book key result e → ActionEra e.result.prepared)
    (extract : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → SproutExtractionReturn circuit call.row) :
    ReturnedSproutReplay p providers.script circuit Ed25519.concreteSha512 book key result :=
  let checks := streamedReturnedSproutChecks (signatureMode := signatureMode) laws trees ownsProof ownsSignatures
    hash ran success domain
  ⟨checks.1, checks.2.1, checks.2.2, extract⟩

end Zcash.Chain.Historical.Monetary
