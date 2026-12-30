module

import Zcash.Experimental.NU8.Acceptance.SaplingLocal
import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Local

open Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Primitives Zcash.Experimental.NU8 Acceptance
open Zcash.Validation.Historical
open Zcash.Experimental.NU8.Acceptance.SaplingLifecycle

/-- Read the original V7 proof, selected role key, and represented public
    inputs from the accepted transition, without any native Groth16 premise. -/
example {keys m p plan es i tx r v s bs k b rep e}
    (checked : SaplingInputs.V7BundleAt p plan es i tx r v s bs k b rep e (SaplingLocal.primitives keys m))
    {n : Nat} {spend} (hit : b.spends[n]? = some spend) :
    keys.Computed .spend (rep.spend spend) (spend.proof.extract b.source.owner.authCursor.bytes) ∧
      Zcash.Primitives.RedJubjub.ProtocolValid .spendAuth (rep.spend spend).rk spend.auth.message.val spend.auth.signature :=
  ⟨(SaplingLocal.v7Proofs checked).1 n spend hit,
    (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff _ _ _ _).mp
      ((Zcash.Primitives.RedJubjub.tx_iff _ _ _ _).mpr (checked.localVerified.spend n spend hit).2)⟩

example {c : RetainedCore.Controller} {x : RetainedCore.Input} {keys m out}
    (checked : SaplingLocal.Installed keys m (scope c.active.state.view c.generation x) out) :
    ∃ e, (RetainedCore.install out).active.records.head? = some e ∧
      e.before = c.active.state ∧ e.source = x ∧ e.checked.localSapling = out.localSapling := by
  obtain ⟨e,head,parent,source,_,rows,_,_⟩ := SaplingLocal.installedEdge checked
  exact ⟨e,head,parent,source,rows⟩

example {m localKeys image n edge} (replayed : LocalReplay m localKeys image)
    (initial : SaplingTreeValidation.InitialRootAgreement Zcash.Primitives.Pedersen.Protocol.tree image.past.state.profile)
    (atEdge : image.recent[n]? = some edge) : RetainedEdge m image.past image.recent n edge :=
  replayed.edge initial atEdge

/-- A component-level separating test: original canonical public words
    and an output-only shape reach proof decoding. A truncated 191-byte
    proof must not be skipped just because the bundle has no Spends. -/
public def main : IO Unit := do
  let keys : SaplingGroth16.Keys := ⟨
    ← IO.ofExcept ((Groth16.selectedKey .spend).mapError reprStr),
    ← IO.ofExcept ((Groth16.selectedKey .output).mapError reprStr)⟩
  let raw := ByteArray.mk (Array.replicate 255 0)
  let point := Coordinates.group.randomnessBase.representation
  let effect : Zcash.Pools.Sapling.WireV5.Output.View := ⟨⟨0,756⟩,point,0,point⟩
  let digest : Blake2b256.Digest := ⟨(0 : Hash32).toWireBytes,by simp⟩
  let w : Acceptance.RedJubjub.Wire := ⟨raw,none,0,[],[⟨effect,⟨0,191⟩⟩],⟨191,255⟩,digest⟩
  let .error (.proof true 0 (.proof .proofLength)) := LocalSaplingCheck.check keys w
    | throw (IO.userError "truncated output-only proof did not reach exact Groth16 length check")
  IO.println "NU8 local Sapling consumer OK"
