module

public import Zcash.Validation.Historical.Pallas.Interface
public import Zcash.Validation.Historical.ActionAuthorizationProofs
public import Zcash.Block.Supported.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.Pallas

open Zcash.Types Zcash.Encoding.Fields Zcash.Upgrades.Historical
open Zcash.Primitives.Historical Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.Historical (CircuitRevision canonicalProofLength)
open Zcash.Validation.Historical.ActionAuthorization
open Zcash.Validation.Historical.MixedBlockProjection (fingerprintValue headerIdentity)

/-- Readback of one actual logical SDK instance and the associated ordered spend call.
The ephemeral key is checked but is not a Halo2 public input. -/
structure ActionCall where
  ordinal : Nat
  cv : Hash32
  nullifier : Hash32
  rk : Hash32
  cmx : Hash32
  ephemeralKey : Hash32
  signature : ByteArray
  instanceWords : List Hash32
  deriving DecidableEq

/-- The selected SDK Item input. The older SDK's extra private zero padding
is not an additional logical public input. -/
structure SdkInputs where
  pool : Pool
  format : Nat
  revision : CircuitRevision
  flags : Nat
  balance : Int
  anchor : Hash32
  sighash : Zcash.Primitives.Blake2b256.Digest
  proof : ByteArray
  bindingKey : Hash32
  bindingSignature : ByteArray
  actions : List ActionCall
  deriving DecidableEq

def SdkInputs.instances (inputs : SdkInputs) : List (List Hash32) :=
  inputs.actions.map (·.instanceWords)

def ActionCall.ofUse (bytes : ByteArray) (use : ActionUse) (ordinal : Nat) : ActionCall :=
  ⟨ordinal, use.inputs.cv.representation, encodeBase use.inputs.nullifier,
    use.inputs.rk.representation, encodeBase use.inputs.cmx, use.ephemeral.representation,
    use.signature.extract bytes, use.inputs.instanceValues.map encodeBase⟩

/-- This is derived from the checked plan, never filled from a native result. -/
def readback (source : Occurrence) (plan : Plan) : SdkInputs where
  pool := source.pool
  format := match source.transaction with | .v5 _ => 5 | .v6 _ => 6
  revision := source.revision
  flags := source.tail.flags.toNat
  balance := source.tail.balance
  anchor := encodeBase plan.anchor
  sighash := plan.message
  proof := source.proofBytes
  bindingKey := plan.bindingKey.representation
  bindingSignature := source.bindingSignature
  actions := plan.actions.zipIdx.map fun (use, ordinal) => ActionCall.ofUse source.transaction.bytes use ordinal

inductive Error where
  | sourceWire | sourceIdentity | sourceJob | sourceHeight | sourceOccurrence | sourceSpan
  | sourceEra | sourceFlags | sourceProofLength | sourcePrevious
  | plan (failure : PlanError)
  | receiptJob | receiptSource | receiptProof | receiptDigest | receiptBindingKey
  | receiptBindingSignature | receiptRows | receiptAction
  deriving DecidableEq, Repr

private def sdkDifference (expected observed : SdkInputs) : Error :=
  if expected.pool ≠ observed.pool || expected.format ≠ observed.format ||
      expected.revision ≠ observed.revision || expected.flags ≠ observed.flags ||
      expected.balance ≠ observed.balance || expected.anchor ≠ observed.anchor then .receiptSource
  else if expected.proof ≠ observed.proof then .receiptProof
  else if expected.sighash ≠ observed.sighash then .receiptDigest
  else if expected.bindingKey ≠ observed.bindingKey then .receiptBindingKey
  else if expected.bindingSignature ≠ observed.bindingSignature then .receiptBindingSignature
  else if expected.instances ≠ observed.instances ||
      expected.actions.map (·.ordinal) ≠ observed.actions.map (·.ordinal) then .receiptRows
  else .receiptAction

/-- The compact receipt still owns the verification result; this is only its
actual ordered SDK readback attachment. -/
structure Report where
  job : Job
  inputs : SdkInputs

/-- Comparison is exact and proof-producing. No field from the report is used
to build the plan. Failures are integration contradictions, not invalid proofs. -/
@[no_expose]
def compareReport (source : Occurrence) (plan : Plan) (report : Report) :
    Except Error {_u : Unit // report.job = source.job ∧ report.inputs = readback source plan} :=
  if jobEq : report.job = source.job then
    let localInputs := readback source plan
    if inputsEq : report.inputs = localInputs then .ok ⟨(), jobEq, inputsEq⟩
    else .error (sdkDifference localInputs report.inputs)
  else .error .receiptJob

structure PreparedPlan (R : Realization) (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (source : Occurrence) where
  checked : CheckedPlan R.group hash source
  built : buildPlan R.group R.decoder hash source = .ok checked

def preflightOccurrence (R : Realization) (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (source : Occurrence) : Except Error (PreparedPlan R hash source) :=
  match eq : buildPlan R.group R.decoder hash source with
  | .error e => .error (.plan e)
  | .ok plan => .ok ⟨plan, eq⟩

theorem PreparedPlan.executedPreflight {hash : Zcash.Primitives.Blake2b256.Interpretation}
    (plan : PreparedPlan R hash source) : preflightOccurrence R hash source = .ok plan := by
  obtain ⟨checked, built⟩ := plan
  unfold preflightOccurrence
  split
  · rename_i err failure
    rw [built] at failure
    cases failure
  · rename_i result success
    have same := Except.ok.inj (built.symm.trans success)
    subst result
    rfl

def PreparedPlan.confirm {hash : Zcash.Primitives.Blake2b256.Interpretation}
    (plan : PreparedPlan R hash source) (report : Report) :
    Except Error {_u : Unit // report.job = source.job ∧ report.inputs = readback source plan.checked.val} :=
  compareReport source plan.checked.val report

/-- The parser, transaction ordinal, transaction bytes, and exact pool component
remain connected by construction. The job comes from the ordered resolved context. -/
structure SelectedBundle (raw : ByteArray) (era : Era) (job : Job) where
  block : Zcash.Block.Supported.View
  parsed : Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩ = .ok block
  source : Occurrence
  sameJob : source.job = job
  atTransaction : block.transactions[job.txIndex]? = some source.transaction.supported
  poolKind : source.pool.jobKind = job.kind
  allowed : source.transaction.EraAllowed era
  branch : source.transaction.branch = branchId era
  revision : source.pool.revision era = some source.revision
  component : source.transaction.region source.pool = some source.component
  tail : source.component.tail = some source.tail

private def nullInput (input : Zcash.Transaction.Transparent.Wire.InputView) : Bool :=
  input.previousOutput.hash == 0 && input.previousOutput.index == 0xffffffff

private def heightMatches (raw : ByteArray) (block : Zcash.Block.Supported.View) (height : Nat) : Bool :=
  match block.transactions.head? with
  | none => false
  | some coinbase => match coinbase.inputs with
    | [input] => nullInput input && Zcash.Validation.Historical.hasPrefix (input.scriptSig.extract raw)
        (Zcash.Validation.Historical.bip34Prefix height)
    | _ => false

private def contextMatches (job : Job) (tx : TxView) : Bool :=
  let inputs := tx.supported.inputs
  let coinbase := match inputs with | [input] => nullInput input | _ => false
  if coinbase then job.previousOutputs.isEmpty else job.previousOutputs.length == inputs.length

private def jobPool (job : Job) : Option {pool : Pool // pool.jobKind = job.kind} :=
  match job.kind with
  | .orchardVerify => some ⟨.orchard, rfl⟩
  | .ironwoodVerify => some ⟨.ironwood, rfl⟩
  | _ => none

private def modernView (view : Zcash.Transaction.Supported.View) : Option {tx : TxView // tx.supported = view} :=
  match view with
  | .v5 tx => some ⟨.v5 tx, rfl⟩
  | .v6 tx => some ⟨.v6 tx, rfl⟩
  | _ => none

instance (tx : TxView) (era : Era) : Decidable (tx.EraAllowed era) := by
  cases tx <;> unfold TxView.EraAllowed <;> infer_instance

/-- Select from one complete original block, not a reconstruction or an SDK
request echo. `era` is selected by the admitted deployment/height; the exact
wire branch and selected circuit must agree. No UTXO history is synthesized. -/
@[no_expose]
def selectBundle (sha : Zcash.Primitives.Sha256.Interpretation) (raw : ByteArray)
    (era : Era) (job : Job) (expectedSpan : Option Span := none) : Except Error (SelectedBundle raw era job) := do
  let some pool := jobPool job | .error .sourceJob
  unless job.joinSplitIndex == 0 && job.sproutFrontier.isEmpty && job.saplingFrontier.isEmpty &&
      job.orchardFrontier.isEmpty && job.ironwoodFrontier.isEmpty &&
      job.sproutAnchorTrees.isEmpty && job.history.isNone do throw .sourceJob
  match parsed : Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩ with
  | .error _ => throw .sourceWire
  | .ok block =>
    unless fingerprintValue (sha raw) == job.rawSha256 && block.header.parentHash == job.parentHash &&
        headerIdentity sha (block.header.span.extract raw) == job.blockHash do throw .sourceIdentity
    unless heightMatches raw block job.height do throw .sourceHeight
    match indexed : block.transactions[job.txIndex]? with
    | none => throw .sourceOccurrence
    | some view =>
      let some tx := modernView view | .error .sourceEra
      unless expectedSpan.all (· == tx.val.span) do throw .sourceSpan
      if allowed : tx.val.EraAllowed era then
        if branch : tx.val.branch = branchId era then
          match version : pool.val.revision era with
          | none => throw .sourceEra
          | some revision =>
            match region : tx.val.region pool.val with
            | none => throw .sourceOccurrence
            | some component =>
              match tailAt : component.tail with
              | none => throw .sourceOccurrence
              | some tail =>
                unless tail.flags.toNat < pool.val.rawFlagsBound do throw .sourceFlags
                if revision != .insecurePreNu62 &&
                    tail.proof.length != canonicalProofLength component.actions.length then throw .sourceProofLength
                unless contextMatches job tx.val do throw .sourcePrevious
                let source : Occurrence := ⟨job, pool.val, revision, tx.val, component, tail⟩
                pure ⟨block, parsed, source, rfl, indexed.trans (congrArg some tx.property.symm), pool.property,
                  allowed, branch, version, region, tailAt⟩
        else throw .sourceEra
      else throw .sourceEra

theorem SelectedBundle.originalWire (selection : SelectedBundle raw era job) :
    selection.source.transaction.Wire ∧ selection.source.transaction.bytes = raw ∧
      selection.source.transaction.span.Within selection.block.span := by
  have wire := (Zcash.Block.Supported.decodeExact_view_iff _ _).mp selection.parsed
  have atTx := selection.atTransaction
  cases tx : selection.source.transaction with
  | v5 body =>
    rw [tx] at atTx
    obtain ⟨framed, bytes, _, within⟩ := wire.v5_transaction_at atTx
    exact ⟨framed, bytes, within⟩
  | v6 body =>
    rw [tx] at atTx
    obtain ⟨framed, bytes, _, within⟩ := wire.v6_transaction_at atTx
    exact ⟨framed, bytes, within⟩

structure BundleReadback (R : Realization) (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (raw : ByteArray) (era : Era) (job : Job) where
  selection : SelectedBundle raw era job
  plan : PreparedPlan R hash selection.source

def preflightBundle (R : Realization) (sha : Zcash.Primitives.Sha256.Interpretation)
    (hash : Zcash.Primitives.Blake2b256.Interpretation) (raw : ByteArray) (era : Era) (job : Job)
    (expectedSpan : Option Span := none) : Except Error (BundleReadback R hash raw era job) := do
  let selection ← selectBundle sha raw era job expectedSpan
  let plan ← preflightOccurrence R hash selection.source
  pure ⟨selection, plan⟩

def BundleReadback.inputs {hash : Zcash.Primitives.Blake2b256.Interpretation}
    (result : BundleReadback R hash raw era job) : SdkInputs :=
  readback result.selection.source result.plan.checked.val

theorem BundleReadback.sourcePlan {hash : Zcash.Primitives.Blake2b256.Interpretation}
    (result : BundleReadback R hash raw era job) :
    SourcePlan R.group hash result.selection.source result.plan.checked.val :=
  buildPlan_sound result.selection.originalWire.1 result.plan.built

end Zcash.Validation.Historical.Pallas
