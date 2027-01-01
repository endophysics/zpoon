module

import Tests.HistoricalSourceDomain
import Zcash.Experimental.NU8.Acceptance.LateRecovery
import Zcash.Experimental.NU8.Economics.PreparationProofs
import Zcash.Primitives.Sha256.Exec
import Zcash.Transaction.V7.Coinbase.Exec
import Zcash.Transaction.V7.Shielded.Writer
meta import Tests.HistoricalSourceDomain
meta import Zcash.Experimental.NU8.Acceptance.LateRecovery
meta import Zcash.Experimental.NU8.Economics.PreparationProofs
meta import Zcash.Primitives.Sha256.Exec
meta import Zcash.Transaction.V7.Coinbase.Exec
meta import Zcash.Transaction.V7.Shielded.Writer

namespace Tests.NU8LateRecoveryCases

open Zcash.Types Zcash.Encoding.Fields Zcash.Primitives Zcash.Transaction.V7
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance Zcash.Experimental.NU8.Economics
open Zcash.Pools.Orchard Zcash.Pools.Orchard.Recovery

private def parent : Acceptance.State :=
  let co := Tests.HistoricalSourceDomain.configured
  let co := {co with
    nu7 := some ⟨12,600⟩
    activations := {co.activations with nu8 := some 600}
    pow := {co.pow with powLimit := 2^240}
    subsidy := {co.subsidy with founders := #[⟨"unused", .empty⟩]}}
  let note := {Zcash.Validation.Historical.emptyOrchardState with active := true}
  { profile := ⟨"late-recovery-control", String.ofList (List.replicate 64 '0'), co, false⟩
    height := 600, tip := 0, chainWork := 0, headers := #[], entries := []
    sprout := ⟨⟨0, .empty, 0⟩, ∅, ∅, 0⟩
    sapling := ⟨true, ⟨0, .empty, 0⟩, ∅, ∅, 0⟩
    orchard := note, ironwood := note
    history := some ⟨Zcash.Network.NU8.branchId.toNat, 1, 1, 0, #[]⟩
    transparentValueBalance := 0, deferredValueBalance := 0, fdldf := 0, nsmValueBalance := 0,
    «prefix» := ∅ }

private def expand (seed domain : ByteArray) : Nat :=
  number (Blake2b512.hash ⟨"Zcash_ExpandSeed".toUTF8, by decide⟩ (seed ++ domain)).val

/-- Construct the V3 plaintext, commitment, and both AEAD ciphertexts from
    the encoder side. No recovery result is used to create either Action. -/
private def action (nf : Hash32) (seedByte : UInt8) (value : Nat) : Option WireV5.Action.Value := do
  let diversifier : ByteArray := ⟨#[0x82, 9, 0x15, 7, 0, 0, 6, 1, 0, 0, 0xf0]⟩
  let seed : ByteArray := ⟨Array.replicate 32 seedByte⟩
  let recipient := Pallas.encode Pallas.spendBase
  let rho := wire nf
  let valueBytes := le 8 value
  let plaintext := (⟨#[3]⟩ : ByteArray) ++ diversifier ++ valueBytes ++ seed ++ zeros 512
  let esk := le 32 (expand seed (⟨#[4]⟩ ++ rho) % scalarModulus)
  let psi := le 32 (expand seed (⟨#[9]⟩ ++ rho) % baseModulus)
  let gd ← diversifyBytes diversifier
  let epkBytes ← mulBytes esk gd
  let epk ← Hash32.ofWireBytes epkBytes
  let shared ← mulBytes esk recipient
  let rcm := le 32 (expand seed (⟨#[11]⟩ ++ gd ++ recipient ++ valueBytes ++ rho ++ psi) % scalarModulus)
  let cmxBytes ← (noteCommitBytes rcm gd recipient valueBytes rho psi).toOption.join
  let cmx ← Hash32.ofWireBytes cmxBytes
  let rk ← Hash32.ofWireBytes recipient
  let ock := (Blake2b256.hash ⟨"Zcash_Orchardock".toUTF8, by decide⟩
    (zeros 64 ++ cmxBytes ++ epkBytes)).val
  let key := (Blake2b256.hash ⟨"Zcash_OrchardKDF".toUTF8, by decide⟩ (shared ++ epkBytes)).val
  let enc ← (ChaCha20Poly1305.encryptBytes key (zeros 12) .empty plaintext).toOption
  let out ← (ChaCha20Poly1305.encryptBytes ock (zeros 12) .empty (recipient ++ esk)).toOption
  return ⟨0,nf,rk,cmx,epk,enc,out⟩

private def makeScope (p : Economics.Plan) (actions : List WireV5.Action.Value) : IO Acceptance.Scope := do
  let sig : Shielded.SignatureValue := ⟨⟨#[0]⟩, zeros 64⟩
  let .ok iron := Shielded.Protocol.encode .ironwood
      ⟨actions, 2, ⟨wire Zcash.Pools.Orchard.Historical.emptyRoot,
        zeros (Shielded.Protocol.proofSize actions.length), actions.map (fun _ => sig), sig⟩⟩
    | throw (IO.userError "Ironwood fixture encoding")
  let height := p.cut.height
  let miner := p.subsidy - p.funding.total
  let funding := Coinbase.appendView .empty .empty ⟨height,p.subsidy,p.funding.deposits,⟨0,0⟩,[],none⟩
  let .ok reward := Envelope.encode ⟨⟨0x80000007,0x8787a320,Zcash.Network.NU8.branchId.toNat,height⟩,
      [⟨⟨1,0⟩,miner⟩,⟨⟨4,0⟩,-miner⟩], [⟨⟨1,0⟩,funding⟩,⟨⟨4,0⟩,iron.effect⟩], [⟨⟨4,0⟩,iron.auth⟩]⟩
    | throw (IO.userError "V7 coinbase fixture encoding")
  let header : Zcash.Header.Wire.Value := ⟨4,0,0,0,0,0x1d00ffff,wire 0,.empty⟩
  let encode := fun h => Zcash.Block.Framing.append (· ++ ·) .empty ⟨h,[reward]⟩
  let input := fun (raw : ByteArray) => (⟨⟨raw,0,raw.size⟩,11,1,raw.size⟩ : Block.Input)
  let .ok roots := Block.decodeExact Sha256.hash Blake2b256.Model.hash (input (encode header))
    | throw (IO.userError "fixture block commitments")
  let raw := encode {header with merkleRoot := roots.transactionTree.root, commitment :=
    Zcash.Commitments.HistoryAuthorization.combine Blake2b256.Model.hash 0 roots.authorizationRoot}
  return ⟨parent, none, input raw, 0⟩

private theorem refusedAtSecond {sha q c first bad note calls stop}
    (accepted : Economics.prepare sha q = .ok c) (order : c.job.actions = [first, bad])
    (recovered : LocalExec.recover (first.materialize c.job.source.bytes) = .ok (note, calls))
    (stopped : LocalExec.Stops LocalExec.primitives (Recovery.plan (bad.materialize c.job.source.bytes)) stop)
    (consensus : stop.stage ≠ .transcript) :
    LocalRecovery.collect c.job = .error (LocalRecovery.Refusal.note 1 stop).failure := by
  have prepared := Economics.prepare_sound accepted
  have extracted := LocalRecoverySource.extracted prepared.policy
  have firstAt : (recoveryJob c.prepared).actions[0]? = some first := by rw [← prepared.job, order]; rfl
  have badAt : (recoveryJob c.prepared).actions[1]? = some bad := by rw [← prepared.job, order]; rfl
  obtain ⟨_,_,_,_,firstOwned⟩ := extracted.action firstAt
  obtain ⟨_,_,_,_,badOwned⟩ := extracted.action badAt
  rw [← prepared.job] at firstOwned badOwned
  apply LateRecovery.Refuses.collect prepared
  refine ⟨?_, consensus⟩
  rw [order]
  exact .later firstOwned ((LocalExec.recover_iff LocalExec.outsideProfile ..).mp ⟨calls,recovered⟩)
    (.here badOwned stopped)

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

-- Keep the funding, Action encodings and authentication-context fields
-- identical; mutate just one bit of Action 1's note AEAD tag. The unrelated
-- shielded proof/signature slots are not checked by this component control.
private def probe : IO Unit := do
  let .ok schedule := Economics.plan parent | throw (IO.userError "selected recovery deployment")
  let miner := (schedule.subsidy - schedule.funding.total).toNat
  let .some first := action 17 19 (miner / 2) | throw (IO.userError "first authenticated Action")
  let .some second := action 18 23 (miner - miner / 2) | throw (IO.userError "second authenticated Action")
  let healthy ← makeScope schedule [first, second]
  let .ok good := Economics.prepare Sha256.hash healthy | throw (IO.userError "healthy coinbase policy")
  let .ok goodReplies := LocalRecovery.collect good.job | throw (IO.userError "healthy coinbase recovery")
  require (goodReplies.recoveredOutputs.map (·.outputIndex) == [0,1] &&
    goodReplies.recoveredOutputs.map (·.value) == [Int.ofNat (miner / 2), Int.ofNat (miner - miner / 2)])
    "healthy control did not recover both original outputs in order"
  let damage := {second with encCiphertext := second.encCiphertext.set! 579 (second.encCiphertext[579]! ^^^ 1)}
  let q ← makeScope schedule [first,damage]
  match h : Economics.prepare Sha256.hash q with
  | .error e => throw (IO.userError s!"damaged coinbase stopped before recovery: {reprStr e}")
  | .ok c =>
    match order : c.job.actions with
    | [a,b] =>
      require (a.materialize c.job.source.bytes == first && b.materialize c.job.source.bytes == damage)
        "recovery Action order or original bytes changed"
      match recovered : LocalExec.recover (a.materialize c.job.source.bytes) with
      | .error _ => throw (IO.userError "first Action did not recover")
      | .ok (_,_) =>
        match stopped : LocalExec.recover (b.materialize c.job.source.bytes) with
        | .ok _ => throw (IO.userError "tampered note tag accepted")
        | .error stop =>
          require (stop.stage == .authenticationFailure && stop.operation == some "note" &&
              stop.calls.map (·.role) == ["ock","out","pkd","shared","kdf"])
            "second Action did not reach note AEAD after its exact successful primitive prefix"
          if semantic : stop.stage ≠ .transcript then
            have trace := LocalExec.recover_prefix LocalExec.outsideProfile stopped
            have _ := refusedAtSecond h order recovered trace semantic
            let reached := LocalRecovery.run c.job
            require (reached.rows.map (·.index) == [0] && reached.refused == some (.note 1 stop))
              "collector lost the successful original Action before the refusal"
            let .error (.rejected (.recovery 1 (some .authenticationFailure))) := LocalRecovery.collect c.job
              | throw (IO.userError "recovery collector lost exact consensus cause")
            pure ()
          else throw (IO.userError "operation failure is not a consensus recovery stop")
    | _ => throw (IO.userError "required Ironwood recovery did not select both original Actions")

#eval probe

end Tests.NU8LateRecoveryCases
