module

import Zcash.Experimental.NU8.Acceptance.ProtocolPedersenHistory
meta import Zcash.Experimental.NU8.Acceptance.ProtocolPedersenHistory

open Zcash.Experimental.NU8 Acceptance ProtocolPedersen
open Zcash.Primitives.Historical (Job SourceNativeJob)
open Zcash.Pools.Sapling.Statement (encodeBase)
open Zcash.Validation.Historical

example {m q b out} (_ : Supported q) (prior : Fidelity (ProtocolPedersen.meaning m) q.before)
    (providers : Providers m q b) (run : ProtocolPedersen.validateM b q = .ok out) :
    Source (ProtocolPedersen.meaning m) q out.after ∧
      SaplingTreeValidation.InitialRootAgreement Zcash.Primitives.Pedersen.Protocol.tree q.before.profile :=
  let accepted := validateM_installed prior providers run
  ⟨accepted.source,accepted.initial⟩

-- A retained tree is genuinely represented before the handoff; the local
-- computation does not manufacture ancestry for a supplied frontier.
example {m q s} (ok : ProtocolPedersen.Installed m q s) (old : Leaves)
    (prior : Represents (ProtocolPedersen.meaning m) q.before old) :
    ∃ (c : Zcash.Experimental.NU8.Economics.Candidate) (w : Work),
      SaplingTreeValidation.TreeRepresents Zcash.Primitives.Pedersen.Protocol.tree
      (old.sapling ++ w.effects.inputs.sapling.leaves) s.sapling.current ∧
      (Zcash.Experimental.NU8.ShieldedState.commitments .sapling (c.prepared.proposal.rows.map
        Zcash.Experimental.NU8.ShieldedState.events) = [] → s.sapling.current = q.before.sapling.current) := by
  obtain ⟨_,c,w,_,_,_,_,_,_,tree,_,empty⟩ := ok.extension old prior
  exact ⟨c,w,tree,empty⟩

-- A certified selection image needs no historical Sapling append oracle.
-- The fidelity of its active suffix follows from the actual historical cut.
example {m pr root image}
    (checked : Selection.Certified (ProtocolPedersen.meaning m) root image)
    (authority : HistoricalAuthority m pr root) (residual : HistoricalResidual pr root image)
    (active : image.recent ≠ []) :
    HistoricalSource (withoutSaplingAppend pr) image.past ∧
      Fidelity (ProtocolPedersen.meaning m) image.phase.view ∧
      ∀ context (job : Job) receipt, job.kind = .saplingAppend →
        ¬ SourceNativeJob (withoutSaplingAppend pr) context job receipt := by
  have certified := across checked authority residual
  obtain ⟨_,chain,_⟩ := certified.chain
  exact ⟨certified.authorized,chain.fidelity (certified.activation active).2.2,
    fun _ _ _ => noSaplingAppendMeaning⟩

-- Start with original transaction/output indices, not a flattened leaf hit.
-- Equal commitments at distinct original sites still install in source order.
example {m q s build c w r a trees mmr old i j i' j' tx tx' f f' output output'}
    (step : Transition (ProtocolPedersen.meaning m) q s build c w r a trees mmr)
    (prior : Represents (ProtocolPedersen.meaning m) q.before old)
    (first : c.prepared.block.view.transactions[i]? = some tx)
    (second : c.prepared.block.view.transactions[i']? = some tx')
    (source : Coins.Original c.prepared.request.parameters ⟨i,tx.source,.all⟩ f)
    (source' : Coins.Original c.prepared.request.parameters ⟨i',tx'.source,.all⟩ f')
    (atOutput : (originalSaplingOutputs f)[j]? = some output)
    (atOutput' : (originalSaplingOutputs f')[j']? = some output')
    (equalBytes : output.cmu = output'.cmu) (ordered : i < i' ∨ (i = i' ∧ j < j')) :
    ∃ node node',
      (old.sapling ++ w.effects.inputs.sapling.leaves)[outputPosition q c i j]? = some node ∧
      (old.sapling ++ w.effects.inputs.sapling.leaves)[outputPosition q c i' j']? = some node' ∧
      encodeBase node = encodeBase node' ∧ outputPosition q c i j < outputPosition q c i' j' := by
  obtain ⟨node,left⟩ := output_of_original step prior first source atOutput
  obtain ⟨node',right⟩ := output_of_original step prior second source' atOutput'
  exact ⟨node,node',left.installed,right.installed,left.encoded.trans (equalBytes.trans right.encoded.symm),
    left.ordered ordered⟩

public def main : IO Unit := do
  let r : SaplingTreeStaged.Request := ⟨⟨1,2,3,4⟩,0,⟨.append 8,⟨7,by decide⟩,5,9⟩⟩
  let .ok [reply] := sapling (m := Id) (fun _ _ => ()) r
    | throw (IO.userError "local Pedersen request not answered")
  unless reply.echo = r do throw (IO.userError "foreign compression reply")
  let .ok [opposite] := sapling (m := Id) (fun _ _ => ())
      {r with call := {r.call with left := r.call.right, right := r.call.left}}
    | throw (IO.userError "reversed request not answered")
  -- Freeze the u coordinates from the independent affine signed-window model.
  unless reply.result.val = 0x589532e7aaeee83c3b89f9d4bfce301d734b14f1c63b26b405d146ddffbb0f3d ∧
      opposite.result.val = 0x1eeaae235946c3becf167ebf44cda275ead7df60d4a5a618d895c72fd9b061c1 do
    throw (IO.userError "unexpected ordered compression result")
  IO.println "ok: public NU8 Pedersen request association and ordered children"
