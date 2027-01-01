module

import all Zcash.Runtime.NU8PolicyProbe
import Zcash.Experimental.NU8.Policy.Proofs
import Zcash.Experimental.NU8.ShieldedState.Proofs
import Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.FeesProfile
meta import Zcash.Experimental.NU8.ShieldedState.Exec
meta import Zcash.Experimental.NU8.Policy.Exec
meta import Zcash.Runtime.NU8PolicyProbe
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Runtime.FeesProfile

namespace Tests.JoinedPolicy
 open Lean Zcash.Types Zcash.Experimental.NU8 Zcash.Validation.Historical
 open Zcash.Experimental.NU8.Authorization
 open Zcash.Runtime Zcash.Runtime.NU8PolicyProbe Zcash.Runtime.WireV7.Transport

/-- The state owner rechecks its own context. Its reconstructed request and
proposal must equal the ones consumed by the policy owner, not merely have
the same hash or number of rows. -/
theorem joined {sha state stop input parent funding p candidate}
    (ok : Policy.prepareState sha state stop input parent funding = .ok p)
    (effects : ShieldedState.fromBlock input p.flight.context.block state parent funding p.block = .ok candidate) :
    Policy.PreparedFrom sha (.ofState state stop input parent funding) p ∧
    ShieldedState.Contextual state ⟨input,p.flight.context.block,parent,funding⟩ candidate ∧
    candidate.block = p.block ∧ candidate.request = p.request ∧ candidate.proposal = p.proposal ∧
    candidate.rows = p.proposal.rows.map ShieldedState.events := by
  obtain ⟨prepared,profile,_⟩ := Policy.prepareState_sound ok
  obtain ⟨block,ctx⟩ := ShieldedState.fromBlock_sound
    (q := ⟨input,p.flight.context.block,parent,funding⟩) effects
  have manifest := ctx.manifest
  rw [block] at manifest
  have req := Except.ok.inj (manifest.symm.trans prepared.requested)
  have submitted := ctx.submitted
  rw [req, ← profile] at submitted
  have proposal := Except.ok.inj (submitted.symm.trans prepared.submitted)
  exact ⟨prepared,ctx,block,req,proposal,by rw [ctx.ordered,proposal]⟩

/-- Completion consumes the very proposal whose events were prepared. This
does not install the candidate or establish shielded authorization. -/
theorem joined_completed {sha state stop input parent funding p candidate build answers checked}
    (ok : Policy.prepareState sha state stop input parent funding = .ok p)
    (effects : ShieldedState.fromBlock input p.flight.context.block state parent funding p.block = .ok candidate)
    (done : Policy.finish p build answers = .ok checked) :
    Policy.Completed sha (.ofState state stop input parent funding) build answers p checked ∧
    ShieldedState.Contextual state ⟨input,p.flight.context.block,parent,funding⟩ candidate ∧
    candidate.block = p.block ∧ candidate.request = p.request ∧ candidate.proposal = p.proposal ∧
    candidate.rows = p.proposal.rows.map ShieldedState.events := by
  obtain ⟨prepared,context,block,request,proposal,rows⟩ := joined ok effects
  exact ⟨Policy.finish_sound prepared done,context,block,request,proposal,rows⟩

/-- A downstream consumer obtains the combined resource bound alongside the
same prepared state proposal, without interpreting it as state publication. -/
theorem joined_completed_limit {sha state stop input parent funding p candidate build answers checked}
    (ok : Policy.prepareState sha state stop input parent funding = .ok p)
    (effects : ShieldedState.fromBlock input p.flight.context.block state parent funding p.block = .ok candidate)
    (done : Policy.finish p build answers = .ok checked) :
    checked.charges.total ≤ 20000 ∧ candidate.proposal = p.proposal ∧
    candidate.rows = p.proposal.rows.map ShieldedState.events := by
  obtain ⟨completed,_,_,_,proposal,rows⟩ := joined_completed ok effects done
  obtain ⟨_,_,_,_,_,_,total,_,_,_,_⟩ := completed.resources
  exact ⟨total,proposal,rows⟩

#print axioms joined
#check joined
#print axioms joined_completed
#check joined_completed
#print axioms joined_completed_limit
#check joined_completed_limit

private def fixture (d : Policy.Deployment) (parent : Coins.Parent) (extended : Bool) : Except String State := do
  let some root := d.retained.history | throw "no history"
  let genesis := d.retained.profile.consensus.genesis
  let econ := parent.economics
  let b := econ.balances.physical
  let spr : TreeState := ⟨genesis.emptySproutRoot,genesis.emptySproutFrontier,0⟩
  let sap : TreeState := ⟨genesis.emptySaplingRoot,genesis.emptySaplingFrontier,0⟩
  let sapAnchor ← hash (.str "a607a71fc09b30214856ca76f3f5af961ef7889bd8c111ee98ad4b35b0de3e47")
  let orchardRoot ← hash (.str "eebfee2fc64ebce5505b097bf5a3494ebdbfb492dbabf7b40dc5d62967660e24")
  let frontier ← decodeHex (.str "01000000000000000071d3adabdf82cc6c074a831c08d2dbc3c42efcf7f9b1ce4752fdec60b3287b1c0000")
  let orchard : TreeState := ⟨orchardRoot,frontier,1⟩
  let orchardAnchors := ((∅ : HashSet).insert orchard.root orchard.root).insert
    emptyOrchardState.current.root emptyOrchardState.current.root
  let s : State := {
    profile := d.retained.profile, height := d.retained.height, tip := d.retained.tip,
    chainWork := 0, headers := #[], utxos := ShieldedState.legacyUtxos parent,
    sprout := ⟨spr,(∅ : Std.TreeMap Hash32 TreeState).insert spr.root spr,∅,b.sprout⟩,
    sapling := ⟨true,sap,((∅ : HashSet).insert sap.root sap.root).insert sapAnchor sapAnchor,∅,b.sapling⟩,
    orchard := ⟨true,orchard,orchardAnchors,∅,b.orchard⟩,
    ironwood := {emptyOrchardState with active := true, valueBalance := b.ironwood},
    history := some ⟨0x77190ad9,1,1,root,#[]⟩,
    transparentValueBalance := b.transparent, deferredValueBalance := econ.balances.deferred,
    nsmValueBalance := econ.reserve, «prefix» := ∅ }
  if extended then return s
  else return {s with
    sapling := ⟨true,sap,(∅ : HashSet).insert sap.root sap.root,∅,b.sapling⟩,
    orchard := {emptyOrchardState with active := true, valueBalance := b.orchard},
    history := some ⟨Zcash.Network.NU8.branchId.toNat,1,1,root,#[]⟩}

/-- Preserve every original interval, pool, anchor, nullifier and commitment;
in particular a shuffle within an Action vector is not a new occurrence. -/
private def ordered : List ShieldedState.Events → List Coins.Resolved → Bool
  | [], [] => true
  | r :: rs, tx :: rest =>
    let s := ShieldedState.events tx
    r.ordinal == s.ordinal && r.version == s.version && r.coinbase == s.coinbase &&
    r.source.bytes == s.source.bytes && r.source.position == s.source.position && r.source.limit == s.source.limit &&
    decide (r.sapling = s.sapling ∧ r.orchard = s.orchard ∧ r.ironwood = s.ironwood) && ordered rs rest
  | _, _ => false

private inductive JoinFailure where
  | stateEvents
  | policy (cause : Policy.Failure)

private def finishPrepared (q : Policy.Request) (p : Policy.Prepared) (effect : ShieldedState.Prepared)
    (build : PQ.Build) (answers : Policy.Answers) :
    Coins.Parent × Except JoinFailure Policy.PolicyChecked :=
  if ordered effect.rows p.proposal.rows then
    let (parent, outcome) := Policy.retain q (Policy.finish p build answers)
    (parent, outcome.mapError .policy)
  else (q.parent, .error .stateEvents)

private theorem finishPrepared_retained (q : Policy.Request) (p : Policy.Prepared)
    (effect : ShieldedState.Prepared) (build : PQ.Build) (answers : Policy.Answers) :
    (finishPrepared q p effect build answers).1 = q.parent := by
  unfold finishPrepared
  split <;> rfl

private def exercise (base : Zcash.Network.Historical.Consensus) (j : Json) : Except String String := do
  let id ← j.getObjValAs? String "id"
  let input : Block.Input := ⟨⟨← decodeHex (← j.getObjVal? "sourceHex"),
    ← j.getObjValAs? Nat "start",← j.getObjValAs? Nat "limit"⟩,← j.getObjValAs? Nat "job",
    ← j.getObjValAs? Nat "countBudget",← j.getObjValAs? Nat "budget"⟩
  let d ← deployment base (← j.getObjVal? "parent")
  let (_,profile,r) ← WireV7.BlockReport.decodeResolver base (← j.getObjVal? "resolver")
  let s ← fixture d r.parent (id.startsWith "j-")
  unless s.profile == profile do throw "wrong profile"
  let send ← channel (← j.getObjVal? "shaRows")
  let q := Policy.Request.ofState s d.stop input r.parent r.funding
  let build := Policy.stagedBuilder send input
  let p ← match Policy.prepare q build with
    | .ok p => pure p
    | .error e => let (stage,code) := refused e; throw s!"preparation failed: {stage}/{code}"
  let applyState := fun st => ShieldedState.fromBlock input p.flight.context.block st r.parent r.funding p.block
  let .ok effect := applyState s | throw "effects failed"
  let .error (.selection _) := Policy.prepare {q with deployment := {d with stop := some (s.height + 1)}} build
    | throw "unsupported epoch admitted"
  let .error .parent := applyState {s with history := none} | throw "foreign history admitted"
  let .error .parent := applyState {s with transparentValueBalance := s.transparentValueBalance + 1}
    | throw "foreign pool admitted"
  let .error (.trees _) := applyState {s with sapling := {s.sapling with current := {s.sapling.current with leafCount := 1}}}
    | throw "inconsistent tree admitted"
  unless id.startsWith "j-" do
    return s!"joined {id} rows={effect.rows.length} epoch=refused history=refused pool=refused frontier=refused"
  let .error (.inventory _) := applyState {s with sapling := {s.sapling with anchors := ∅}}
    | throw "foreign anchor state admitted"
  let binding := Legacy.binding p.flight.context.profile p.request
  let buildId : PQ.Build := ⟨← j.getObjValAs? String "binarySha256", ← j.getObjValAs? String "lockSha256"⟩
  let answers : Policy.Answers := ⟨⟨binding,[]⟩,⟨⟨binding,buildId⟩,[]⟩⟩
  unless (Legacy.jobs p.proposal).isEmpty && (PQ.jobs p.proposal).isEmpty do
    throw "unexpected transparent authorization jobs"
  unless p.flight.context.historyReset && s.orchard.current.leafCount == 1 &&
      s.history.map (·.root) == some p.flight.context.block.history do
    throw "activation did not retain prior pool state"
  let ordinals := effect.rows.map (·.ordinal)
  unless ordinals == [0,1,2,3] do throw "wrong ordered occurrence inventory"
  let inventory := fun rows => [
    (ShieldedState.commitments .sapling rows).map (·.ordinal),
    (ShieldedState.commitments .orchard rows).map (·.ordinal),
    (ShieldedState.commitments .ironwood rows).map (·.ordinal)]
  let expected := [[1,2],[1,2],[0,0,2]]
  unless inventory effect.rows == expected do throw "wrong event ordering"
  let cb :: rest := effect.rows | throw "no event rows"
  let some actions := cb.ironwood | throw "missing coinbase actions"
  let altered := fun commitments => { effect with rows :=
    {cb with ironwood := some {actions with commitments}} :: rest }
  let .error .stateEvents :=
      (finishPrepared q p (altered actions.commitments.tail) buildId answers).2
    | throw "omitted event admitted"
  let .error .stateEvents :=
      (finishPrepared q p (altered actions.commitments.reverse) buildId answers).2
    | throw "wrong event order admitted"
  let values := fun pick pool => (pick pool effect.rows).map fun site =>
    encodeHex site.field.value.toWireBytes
  unless values ShieldedState.commitments .sapling == [
      "134b4c085a7e255098f9a9e54c7d2e6ea78f834bde9886dfe2e87bc74dafe257",
      "134b4c085a7e255098f9a9e54c7d2e6ea78f834bde9886dfe2e87bc74dafe257"] &&
    values ShieldedState.commitments .orchard == [
      "71d3adabdf82cc6c074a831c08d2dbc3c42efcf7f9b1ce4752fdec60b3287b1c",
      "71d3adabdf82cc6c074a831c08d2dbc3c42efcf7f9b1ce4752fdec60b3287b1c"] &&
    values ShieldedState.commitments .ironwood == [
      "06f2d52da475347d18a7ea85362afe7a734aa8ec5bc433619c2d6fe82c0e0500",
      "94d9526821853c540d5f2af5b186a460d00ad4a3de01fa353efa07aa817fff24",
      "7266f5ded5a1b9d25e31a432c4ed46513bad899937a0343a86e17f61e239233f"] &&
    values ShieldedState.nullifiers .sapling == [
      "e903000000000000000000000000000000000000000000000000000000000000",
      "ea03000000000000000000000000000000000000000000000000000000000000"] &&
    values ShieldedState.nullifiers .orchard == [
      "d107000000000000000000000000000000000000000000000000000000000000",
      "d207000000000000000000000000000000000000000000000000000000000000"] &&
    values ShieldedState.nullifiers .ironwood == [
      "fe697454c6c5d4ce27570638cf64fc511663d551147905d6813158dc3affaa24",
      "e3d7b6beec3eceae7ba675c92cfe2871c16f90d36477eed6105eb716cebc983c",
      "ba0b000000000000000000000000000000000000000000000000000000000000"] do
    throw "event fields differ from original-byte expectations"
  let counts := [(ShieldedState.commitments .sapling effect.rows).length,
    (ShieldedState.commitments .orchard effect.rows).length,
    (ShieldedState.commitments .ironwood effect.rows).length]
  unless counts == [2,2,3] do throw s!"wrong physical commitment inventory: {repr counts}"
  unless (ShieldedState.commitments .orchard effect.rows.tail).length == 2 do
    throw "disabled old actions omitted"
  unless (ShieldedState.commitments .ironwood (effect.rows.take 1)).length == 2 do
    throw "coinbase event omitted"
  let outcome := (finishPrepared q p effect buildId answers).2
  have _retained : (finishPrepared q p effect buildId answers).1 = r.parent :=
    finishPrepared_retained q p effect buildId answers
  if id == "j-late-20001" then
    let .error (.policy (.resource .sigops)) := outcome | throw "late limit not refused"
  else
    let .ok checked := outcome | throw "completion failed"
    unless checked.charges.total == 1 do throw "wrong completed charge"
  return s!"joined {id} rows=4 commitments=2,2,3 fields=matched activation=prior-history retained=nonempty completion={(if id == "j-late-20001" then "refused" else "ok")} epoch=refused history=refused pool=refused frontier=refused anchor=refused omission=refused order=refused"

#eval show IO Unit from do
  let raw ← FeesProfile.load
  let .ok base := Json.parse raw >>= (·.getObjVal? "consensus") >>= Historical.Protocol.decodeConsensus
    | throw (IO.userError "configured profile")
  let some file ← IO.getEnv "ZPOON_POLICY_JOIN_REQUESTS" | throw (IO.userError "missing joined requests")
  for line in (← IO.FS.lines file) do
    match Json.parse line >>= exercise base with
    | .error e => throw (IO.userError e)
    | .ok result => IO.println result

end Tests.JoinedPolicy
