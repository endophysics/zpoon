module

import Zcash.Experimental.NU8.Acceptance.ProtocolPedersenProofs
meta import Zcash.Experimental.NU8.Acceptance.ProtocolPedersenProofs

open Zcash.Experimental.NU8.Acceptance
open Zcash.Experimental.NU8.Acceptance.ProtocolPedersen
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
