module

import all Zcash.Runtime.Historical.MixedBlockProbe
import Zcash.Runtime.Historical.ExecutionConfig
import all Zcash.Runtime.Historical.NoteTree
import Zcash.Validation.Historical.ConcreteSinsemilla
import all Zcash.Runtime.Historical.Pallas.Transport
import Zcash.Validation.Historical.RedPallas.Route
import Zcash.Runtime.Historical.Pedersen
import Zcash.Runtime.Historical.RecoveryLocal
import Zcash.Validation.Historical.ScriptLocal

open Lean Zcash.Primitives.Historical Zcash.Runtime.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.RedPallas
open Zcash.Runtime.Historical.MixedBlockProbe

namespace Zcash.Runtime.Historical.LocalSignatures

private def association : Refusal := plain ("association", "redpallas-report")

-- The compact Receipt deliberately does not retain SDK inputs. Decode each
-- attachment at the same physical position, never by job lookup or count.
private def attachments (state : LocalState.Mode) (standalone : Bool) (proofs : JoinSplitPlan.ProofRoute)
    (finalize : Json)
    (receipts : List Receipt) : Except Refusal Attachments := do
  let frames ← (finalize.getObjVal? "receipts" >>= Json.getArr?).mapError fun _ => association
  -- Internal operations have no wire frame. Only an external slot may
  -- advance this cursor, including when a native negative ends the prefix.
  let rec go (i : Nat) : List Receipt → Except Refusal Attachments
    | [] => if i = frames.size then .ok [] else .error association
    | receipt :: rest => do
      if !state.external receipt.job.kind || (standalone && receipt.job.kind == .joinSplitSignature) ||
          !proofs.external receipt.job then
        return none :: (← go i rest)
      let some frame := frames[i]? | throw association
      let report ← match frame.getObjVal? "actionAuthorization" with
        | .error _ => pure none
        | .ok observation => do
          let inputs ← (Pallas.Transport.readSdk observation).mapError fun _ => association
          (Pallas.Transport.checkShape receipt inputs).mapError fun _ => association
          pure (some inputs)
      return report :: (← go (i + 1) rest)
  go 0 receipts

private def actionSignatures (job : Job) : Bool :=
  job.kind == .orchardSignatures || job.kind == .ironwoodSignatures

private def signatureFailure (kind : String) (job : Job) (failure : RedPallas.Failure) : Refusal :=
  let (code, action) := match failure with
    | .spend ordinal => ("spend", toJson ordinal)
    | .binding => ("binding", Json.null)
  let pool := if job.kind == .orchardVerify || job.kind == .orchardSignatures then "orchard" else "ironwood"
  { failure := (kind, code), detail := some (Json.mkObj [
    ("txIndex", toJson job.txIndex), ("pool", toJson pool), ("action", action)]) }

private def failure : RedPallas.Error → Refusal
  | .association => association
  | .source error => plain ("source", (Pallas.Transport.errorFields error).1)
  | .invalid job e => signatureFailure "signature-invalid" job e
  | .disagreement job e => signatureFailure "disagreement" job e
  | .nativeItem job =>
    plain ("provider", if actionSignatures job then "redpallas-signatures" else "redpallas-item")
  | .validation e => validationFailure e

/-- A recognized terminal native failure ends the attachment stream. Check
    every reached Action against the original prepared jobs, but never demand
    a report for an unexecuted job. This is not a full inventory certificate. -/
private def inspectReached (scope : MixedBlockValidation.Prepared) (mode : MixedBlockValidation.ReceiptMode)
    (jobs : List Job) (receipts : List Receipt) (reports : Attachments) : Decision :=
  let reached := if exactFailedPrefix scope.prepared jobs receipts then jobs.take receipts.length else jobs
  match collect scope reached receipts reports mode with
  | .error e => ⟨[], .error e⟩
  | .ok items => ⟨items, checkItems items⟩

private def authorize (state : LocalState.Mode) (standalone : Bool) (proofs : JoinSplitPlan.ProofRoute) :
    SignatureCheck := fun finalize scope mode jobs receipts =>
  match attachments state standalone proofs finalize receipts with
  | .error error => (.arr #[], .error (none, error))
  | .ok reports =>
    let checked := inspectReached scope mode jobs receipts reports
    let rows := checked.items.toArray.map fun item => Json.mkObj [
      ("job", ((Protocol.encodeJobs [item.job]).getArrVal? 0).toOption.getD .null),
      ("actionAuthorization", Pallas.Transport.sdkJson item.inputs (actionSignatures item.job))]
    (.arr rows, checked.verdict.mapError fun e =>
      let owner := match e with
        | .invalid job _ | .disagreement job _ | .nativeItem job => some job
        | .association | .source _ | .validation _ => none
      (owner, failure e))

/-- Serialize the observed local pair, including the actual echoed request.
No backend is opened and nothing is parsed back into the validator. -/
private def observe (rounds : IO.Ref (Array Json)) (request : NoteTreeStaged.Request)
    (response : Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)) : Transport Unit := do
  let .ok replies := response | return ()
  let render := fun req => liftRefusal <| (NoteTree.requestJson req).mapError fun e =>
    validationFailure (.noteTreeTransport e)
  let call ← render request
  let records ← replies.mapM fun reply => do
    let echo ← render reply.echo
    let value := reply.result.map fun node =>
      Lean.Json.str (Zcash.Runtime.LegacyIdentity.encodeHex (Zcash.Pools.Orchard.NoteTree.nodeBytes node))
    pure (Json.mkObj [("request", echo), ("result", value.getD .null)])
  liftM (rounds.modify (·.push (Json.mkObj [("request", call), ("replies", .arr records.toArray)])) : IO Unit)

private def sinsemilla : LocalNotes where
  exchange rounds request := do
    let response := ConcreteSinsemilla.exchange request
    observe rounds request response
    pure response
  meaning := Zcash.Primitives.Sinsemilla.tree

private def pedersen : LocalSapling where
  checkProfile := ConcretePedersen.checkProfile
  exchange := Pedersen.exchange
  meaning := Zcash.Primitives.Pedersen.Protocol.tree
  recover := Pedersen.recover

/-- Both history executables resolve the complete configuration before loading
    verifying keys or creating any providers. The explicit RedPallas comparison
    needs native signatures; the Sinsemilla tree does not. -/
private structure HistoryPlan where
  authorization : AuthorizationMode
  profile : ScriptLocal.Profile
  comparePallas : Bool
  localNotes : Bool
  localSaplingTree : Bool
  sprout : Bool
  recovery : Option RecoveryMode
  hashMode : String
  genesis : System.FilePath
  native : String
  joinSplitSignatures : Option JoinSplitPlan.LocalSignatureMode
  equihash : Option System.FilePath
  audit : List Nat
  inventory : Bool
  config : Option ExecutionConfig := none

private def coveredPlan (init raw : System.FilePath) (native : String)
    (legacySignature : Option JoinSplitPlan.LocalSignatureMode) (config : Option ExecutionConfig) : HistoryPlan :=
  {
    authorization := (config.map (·.authorization)).getD AuthorizationMode.covered
    profile := ScriptLocal.combined
    comparePallas := false
    localNotes := true
    localSaplingTree := true
    sprout := true
    recovery := none
    hashMode := "--concrete-sha-history"
    genesis := init
    native
    joinSplitSignatures := (config.map (·.signatureMode)).or legacySignature
    equihash := some raw
    audit := []
    inventory := false
    config
  }

private def selectCoveredHistory (args : List String) : Option HistoryPlan := do
  let "--local-validator" :: raw :: init :: "--note-tree" :: native :: extra := args | none
  guard !([raw, init, native].any (fun arg => arg.isEmpty || arg.startsWith "--"))
  let (rest, signatures) ← JoinSplitSignatures.options extra
  guard rest.isEmpty
  if let some (.compare _) := signatures then none
  return coveredPlan (.mk init) (.mk raw) native signatures none

private def selectedPlan (startup : ExecutionConfig.Startup) : HistoryPlan :=
  coveredPlan startup.profile startup.raw "" none (some startup.config)

private def selectedGenesis (plan : HistoryPlan) : IO (Option (State × Json)) :=
  plan.config.mapM fun config => readCheckedGenesis plan.genesis plan.equihash true (some config)

private def selectHistory (args : List String) : Option HistoryPlan := do
  let (flags, rest) := args.span (·.startsWith "--")
  let (auth, flags) := flags.partition AuthorizationMode.isFlag
  let authorization ← AuthorizationMode.select auth
  let (script, flags) := flags.partition ScriptLocal.isFlag
  let profile ← ScriptLocal.select script
  guard (flags.all (fun flag => ["--redpallas-history", "--sinsemilla-history",
      "--concrete-sha-history", "--concrete-blake-history", "--local-pedersen",
      "--local-recovery-keys", "--local-recovery", "--local-sprout"].contains flag) &&
      flags.eraseDups.length == flags.length)
  let sha := flags.contains "--concrete-sha-history"
  let blake := flags.contains "--concrete-blake-history"
  let keys := flags.contains "--local-recovery-keys"
  let complete := flags.contains "--local-recovery"
  let pallas := flags.contains "--redpallas-history"
  guard (!(sha && blake) && !(keys && complete) && !(pallas && authorization.action == .fullLocal))
  guard (!(authorization.state.recovery && (keys || complete)))
  let recovery : Option RecoveryMode := if complete then some .complete else if keys then some .keys else none
  let localNotes := flags.contains "--sinsemilla-history"
  let localSaplingTree := flags.contains "--local-pedersen"
  let hashMode := if sha then "--concrete-sha-history" else if blake then "--concrete-blake-history" else "--checked-history"
  let genesis :: "--note-tree" :: native :: extra := rest | none
  let (extra, joinSplitSignatures) ← JoinSplitSignatures.options extra
  let trees := authorization.state.trees
  let (equihash, audit, inventory) ← checkedHistoryOptions hashMode extra
    (localSaplingTree || recovery.isSome || authorization.state.enabled)
  -- Sinsemilla used to imply comparison. Full-local Action authorization
  -- has no native signature attachments; only the tree operation applies.
  let comparePallas := pallas || (localNotes && authorization.action != .fullLocal)
  return ⟨authorization, profile, comparePallas, localNotes || trees, localSaplingTree || trees,
    flags.contains "--local-sprout" || trees,
    recovery, hashMode, genesis, native, joinSplitSignatures, equihash, audit, inventory, none⟩

private def run (sha blake : String) (plan : HistoryPlan)
    (redJubjub : Option SignatureCheck := none) (localAuth : Option LocalAuthorization := none)
    (initialized : Option (State × Json) := none) :
    IO UInt32 := do
  let state := plan.authorization.state
  let standalone := match plan.joinSplitSignatures with | some (.standalone _) => true | _ => false
  let selected ← plan.config.mapM fun config => do
    let keys ← JoinSplitProofs.loadCoveredKeys config
    pure (⟨config, keys⟩ : (config : ExecutionConfig) × JoinSplitProofs.CoveredKeys config)
  let proofs ← match selected with
    | some ⟨_, keys⟩ => pure keys.route
    | none => do
      let groth16 ← JoinSplitProofs.initializeRoute plan.authorization.sproutGroth16
      let phgr ← JoinSplitProofs.initializePhgrRoute plan.authorization.sproutPhgr
      pure (⟨groth16, phgr⟩ : JoinSplitPlan.ProofRoute)
  -- The covered finisher does not hold a native provider. These legacy
  -- handles are inert and do not even receive the ignored executable paths.
  let history ← History.Backend.create (if state.verdicts then "" else blake)
  try
    let notes ← TreeBackends.create (if state.verdicts then "" else plan.native)
    try
      serveCheckedHistory sha blake history notes plan.genesis plan.hashMode plan.audit plan.inventory
        (if plan.comparePallas then some (authorize state standalone proofs) else none)
        (if plan.localNotes then some {sinsemilla with localHistory := state.trees} else none)
        redJubjub plan.equihash (if plan.localSaplingTree then some pedersen else none)
        (plan.recovery.map fun selected => (selected.name, fun scope rows receiptMode => selected.recover scope rows receiptMode))
        plan.profile plan.sprout plan.joinSplitSignatures
        (plan.authorization.sapling == .compareProofs) localAuth state proofs.groth16 proofs.phgr selected initialized
      return 0
    finally
      notes.stop
  finally
    history.stop

end Zcash.Runtime.Historical.LocalSignatures
