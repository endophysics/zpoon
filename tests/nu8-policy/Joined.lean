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

#print axioms joined
#check joined

private def fixture (d : Policy.Deployment) (parent : Coins.Parent) : Except String State := do
  let some root := d.retained.history | throw "no history"
  let genesis := d.retained.profile.consensus.genesis
  let econ := parent.economics
  let b := econ.balances.physical
  let spr : TreeState := ⟨genesis.emptySproutRoot,genesis.emptySproutFrontier,0⟩
  let sap : TreeState := ⟨genesis.emptySaplingRoot,genesis.emptySaplingFrontier,0⟩
  return {
    profile := d.retained.profile, height := d.retained.height, tip := d.retained.tip,
    chainWork := 0, headers := #[], utxos := ShieldedState.legacyUtxos parent,
    sprout := ⟨spr,(∅ : Std.TreeMap Hash32 TreeState).insert spr.root spr,∅,b.sprout⟩,
    sapling := ⟨true,sap,(∅ : HashSet).insert sap.root sap.root,∅,b.sapling⟩,
    orchard := {emptyOrchardState with active := true, valueBalance := b.orchard},
    ironwood := {emptyOrchardState with active := true, valueBalance := b.ironwood},
    history := some ⟨Zcash.Network.NU8.branchId.toNat,1,1,root,#[]⟩,
    transparentValueBalance := b.transparent, deferredValueBalance := econ.balances.deferred,
    nsmValueBalance := econ.reserve, «prefix» := ∅ }

private def exercise (base : Zcash.Network.Historical.Consensus) (j : Json) : Except String String := do
  let id ← j.getObjValAs? String "id"
  let input : Block.Input := ⟨⟨← decodeHex (← j.getObjVal? "sourceHex"),
    ← j.getObjValAs? Nat "start",← j.getObjValAs? Nat "limit"⟩,← j.getObjValAs? Nat "job",
    ← j.getObjValAs? Nat "countBudget",← j.getObjValAs? Nat "budget"⟩
  let d ← deployment base (← j.getObjVal? "parent")
  let (_,profile,r) ← WireV7.BlockReport.decodeResolver base (← j.getObjVal? "resolver")
  let s ← fixture d r.parent
  unless s.profile == profile do throw "wrong profile"
  let send ← channel (← j.getObjVal? "shaRows")
  let q := Policy.Request.ofState s d.stop input r.parent r.funding
  let build := Policy.stagedBuilder send input
  let .ok p := Policy.prepare q build | throw "preparation failed"
  let applyState := fun st => ShieldedState.fromBlock input p.flight.context.block st r.parent r.funding p.block
  let .ok effect := applyState s | throw "effects failed"
  let .error (.selection _) := Policy.prepare {q with deployment := {d with stop := some (s.height + 1)}} build
    | throw "unsupported epoch admitted"
  let .error .parent := applyState {s with history := none} | throw "foreign history admitted"
  let .error .parent := applyState {s with transparentValueBalance := s.transparentValueBalance + 1}
    | throw "foreign pool admitted"
  let .error (.trees _) := applyState {s with sapling := {s.sapling with current := {s.sapling.current with leafCount := 1}}}
    | throw "inconsistent tree admitted"
  return s!"joined {id} rows={effect.rows.length} epoch=refused history=refused pool=refused frontier=refused"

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
