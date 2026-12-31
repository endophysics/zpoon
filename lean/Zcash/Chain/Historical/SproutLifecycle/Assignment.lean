module

public import Zcash.Chain.Historical.SproutJoinSplitGroth16

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open MixedBlockValidation
open JoinSplitPlan (CircuitModel Ed25519Adapter ProofCall TransactionCalls)
open Zcash.Pools.Sprout.Statement

/-- The chronological block ordinal and the flat original JoinSplit ordinal
select a physical occurrence. The latter is not the in-transaction ordinal:
`row.site` retains that ordinal and the owning transaction ordinal. -/
def SproutOriginalAt (path : Path) (blockIndex rowIndex : Nat) : Prop :=
  ∃ (edge : Edge) (site : SproutSource.Occurrence),
    path.records.reverse[blockIndex]? = some edge ∧
      (SproutSource.fromOriginal edge.result.commitments.projection)[rowIndex]? = some site

/-- The unchanged, scheduled proof and the one transaction authorization which
covers it. The exact proof bytes, revision, verification-key identity and
packed/logical inputs are all in `row.input`. No new validator inputs. -/
structure SproutProofAt (blake : Blake2b256.Interpretation) (path : Path)
    (blockIndex rowIndex : Nat) where
  edge : Edge
  edgeAt : path.records.reverse[blockIndex]? = some edge
  tx : TransactionCalls
  row : ProofCall
  rowAt : (SproutSource.fromOriginal edge.result.commitments.projection)[rowIndex]? = some row.site
  checked : CheckedJoinSplit blake edge.result tx row

variable {p : Interpreters} {script : ScriptLocal.Profile} {path : Path} {blockIndex rowIndex : Nat}

theorem SproutProofAt.original {blake} (call : SproutProofAt blake path blockIndex rowIndex) :
    SproutOriginalAt path blockIndex rowIndex := ⟨call.edge, call.row.site, call.edgeAt, call.rowAt⟩

theorem SproutProofAt.retained {blake} (call : SproutProofAt blake path blockIndex rowIndex) :
    call.edge ∈ path.records := List.mem_reverse.mp (List.mem_of_getElem? call.edgeAt)

theorem SproutHistory.proofAt (history : SproutHistory p script path)
    (atSite : SproutOriginalAt path blockIndex rowIndex) :
    Nonempty (SproutProofAt p.blake path blockIndex rowIndex) := by
  obtain ⟨edge, site, edgeAt, rowAt⟩ := atSite
  obtain ⟨tx, proof, same, checked, _⟩ := history.checkedJoinSplit
    (List.mem_reverse.mp (List.mem_of_getElem? edgeAt)) (List.mem_of_getElem? rowAt)
  exact ⟨⟨edge, edgeAt, tx, proof, same.symm ▸ rowAt, checked⟩⟩

theorem SproutProofAt.source (call : SproutProofAt p.blake path blockIndex rowIndex)
    (history : SproutHistory p script path) :
    SproutAcceptedSource p.sha p.blake call.edge.before
      ⟨call.edge.source.raw, 0, call.edge.source.raw.size⟩
      call.edge.source.receivedAt call.edge.result :=
  (history.edgeSource call.retained).1

/-- The exact bytes and setup of the selected proof are recovered from its
original wire span, not from a proof-byte match against another occurrence. -/
theorem SproutProofAt.proofBytes (call : SproutProofAt p.blake path blockIndex rowIndex)
    (history : SproutHistory p script path) :
    ∃ first last, call.row.site.description.Wire first last ∧ first.bytes = call.edge.source.raw ∧
      call.row.proofSpan = JoinSplitPlan.Description.proofSpan call.row.site.description ∧
      call.row.input.proof = call.row.proofSpan.extract call.edge.source.raw ∧
      call.row.input.revision = JoinSplitPlan.Description.revision call.row.site.description ∧
      call.row.input.keySha256 = JoinSplitPlan.keySha256 call.row.input.revision ∧
      call.row.hSigMessage = JoinSplitPlan.messageFor call.tx.authorization.input.key call.row.site.description ∧
      call.row.hSig = p.blake JoinSplitPlan.hSigPersonalization call.row.hSigMessage ∧
      call.row.publicBytes = call.row.input.inputs.packingBytes ∧
      call.row.input.packed = JoinSplitPlan.pack call.row.input.revision call.row.publicBytes := by
  obtain ⟨_, ok, txMem⟩ := call.checked.inventory
  exact JoinSplitPlan.proof_bytes_source (call.source history).prepared.commitments.projection
    (JoinSplitPlan.check_success ok).1 txMem call.checked.row

/-- The selected retained edge transports the original interval and concrete
equation, using that edge's own `SproutHistory` source, not a detached copy
of a proof payload. -/
theorem SproutProofAt.originalGroth16 (call : SproutProofAt p.blake path blockIndex rowIndex)
    (history : SproutHistory p script path) (verified : call.row.LocalGroth16) :
    call.row.OriginalGroth16 call.tx.authorization call.edge.source.raw :=
  call.checked.originalGroth16 (call.source history) verified

/-- Exact source authorization for the entire transaction's ordered inventory.
The era and signing message come from the selected occurrence's own parent. -/
theorem SproutProofAt.authorizationSource (call : SproutProofAt p.blake path blockIndex rowIndex)
    (history : SproutHistory p script path) :
    ∃ view : JoinSplitPlan.TransactionView,
      call.edge.result.commitments.projection.view.transactions[call.row.site.txIndex]? = some view.supported ∧
      view.authorization = some call.tx.authorization.authorization ∧
      call.tx.authorization.input.key = call.tx.authorization.authorization.publicKey.extract call.edge.source.raw ∧
      call.tx.authorization.input.signature = call.tx.authorization.authorization.signature.extract call.edge.source.raw ∧
      JoinSplitPlan.SigningSource Sha256.hash p.blake call.edge.result.prepared.era view
        call.tx.authorization.input.message := by
  obtain ⟨_, ok, txMem⟩ := call.checked.inventory
  have atTx := JoinSplitPlan.authorization_source (call.source history).prepared.commitments.projection
    (JoinSplitPlan.check_success ok).1 txMem
  rw [← call.checked.source.2.2.2.2.2, call.checked.source.2.2.2.1] at atTx
  exact atTx

/-- One assignment projects once to one witness, so the two old and two new
slots, balance and commitment consequences all refer to the same selection.
The proof acceptance, assignment/circuit and signature conditions are
separate; no proof era supplies extraction by virtue of acceptance. -/
structure SproutAssignment (native : HistoricalPrimitives) (circuit : CircuitModel)
    (sha512 : Ed25519.Sha512) (blake : Blake2b256.Interpretation) (path : Path)
    (blockIndex rowIndex : Nat) where
  call : SproutProofAt blake path blockIndex rowIndex
  proofAccepted : call.row.AcceptedOrLocal native
  assignment : circuit.Assignment
  satisfies : circuit.Satisfies call.row.input assignment
  witness : Witness
  projects : circuit.witness assignment = some witness
  holds : Holds call.row.input.inputs witness
  adapter : Ed25519Adapter
  signature : adapter.Valid sha512 call.tx.authorization.input

/-- A proof-only constructor. Extraction and setup correspondence are
hypotheses on the exact selected call, with an independent authorization. -/
theorem SproutProofAt.assign {blake native circuit sha512} {adapter : Ed25519Adapter}
    (call : SproutProofAt blake path blockIndex rowIndex)
    (accepted : call.row.Accepted native)
    (extraction : call.row.Extracts native circuit)
    (correspondence : call.row.CircuitCorrespondence circuit)
    (signature : adapter.Valid sha512 call.tx.authorization.input) :
    ∃ selected : SproutAssignment native circuit sha512 blake path blockIndex rowIndex,
      selected.call = call := by
  obtain ⟨assignment, witness, satisfies, projects, holds, _⟩ :=
    call.row.statement accepted extraction correspondence
  exact ⟨⟨call, .inl accepted, assignment, satisfies, witness, projects, holds, adapter, signature⟩, rfl⟩

/-- Use the exact locally verified call without a native proof verdict. The
circuit correspondence remains a separate premise at this revision, key
and packed statement. The resulting assignment is shared by all downstream
value, commitment, authority and consumption consequences. -/
theorem SproutProofAt.assignFromGroth16 {blake native circuit sha512} {adapter : Ed25519Adapter}
    (call : SproutProofAt blake path blockIndex rowIndex)
    (accepted : call.row.LocalGroth16)
    (extraction : call.row.LocalExtracts circuit)
    (correspondence : call.row.CircuitCorrespondence circuit)
    (signature : adapter.Valid sha512 call.tx.authorization.input) :
    ∃ selected : SproutAssignment native circuit sha512 blake path blockIndex rowIndex,
      selected.call = call ∧ selected.adapter = adapter := by
  obtain ⟨assignment, witness, satisfies, projects, holds, _⟩ :=
    call.row.localStatement accepted extraction correspondence
  exact ⟨⟨call, .inr accepted, assignment, satisfies, witness, projects, holds, adapter, signature⟩, rfl, rfl⟩

/-- Start with the existing meaning of the reached transaction-signature
adapter. The adapter may differ between creator and spender. -/
theorem SproutProofAt.assignFromAdapter {native circuit sha512 adapter}
    (call : SproutProofAt p.blake path blockIndex rowIndex) (history : SproutHistory p script path)
    (provider : JoinSplitProvider native call.edge.before call.edge.source.raw call.edge.result)
    (meaning : call.tx.authorization.AdapterMeaning native adapter sha512)
    (extraction : call.row.Extracts native circuit)
    (correspondence : call.row.CircuitCorrespondence circuit) :
    ∃ selected : SproutAssignment native circuit sha512 p.blake path blockIndex rowIndex,
      selected.call = call := by
  have source := call.source history
  obtain ⟨signature, proof⟩ := call.checked.native source (by simpa using provider)
  exact call.assign proof extraction correspondence (meaning signature)

/-- Choose once per original proof coordinate on one path, not once per old
slot or per derived property. Checking the coordinate is proof-irrelevant. -/
abbrev SproutAssignments (native : HistoricalPrimitives) (circuit : CircuitModel)
    (sha512 : Ed25519.Sha512) (blake : Blake2b256.Interpretation) (path : Path) : Type :=
  ∀ blockIndex rowIndex, SproutOriginalAt path blockIndex rowIndex →
    SproutAssignment native circuit sha512 blake path blockIndex rowIndex

/-- If every reached exact call has the stated conditional meaning, its
choices can be made coherently over the whole branch. -/
theorem SproutHistory.assignments {native circuit sha512} (history : SproutHistory p script path)
    (assign : ∀ {i j} (call : SproutProofAt p.blake path i j),
      ∃ selected : SproutAssignment native circuit sha512 p.blake path i j, selected.call = call) :
    Nonempty (SproutAssignments native circuit sha512 p.blake path) :=
  ⟨fun _ _ original => Classical.choose (assign (Classical.choice (history.proofAt original)))⟩

end Zcash.Chain.Historical.Branch
