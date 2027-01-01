module

meta import Tests.HistoricalSourceDomain
meta import Zcash.Runtime.NU8ScriptReadbackWork
meta import Zcash.Experimental.NU8.Economics.Streams
meta import Zcash.Primitives.Sha256.Exec
meta import Zcash.Transaction.V7.Coinbase.Exec
meta import Zcash.Transaction.V7.Envelope.Writer
meta import Zcash.Transaction.V7.Transparent.Writer
meta import Zcash.Validation.Historical.ScriptLocal

namespace Tests.NU8ScriptReadback

open Zcash.Types Zcash.Encoding.Fields Zcash.Primitives Zcash.Transaction.V7
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance Zcash.Experimental.NU8.Authorization
open Zcash.Pools.Transparent.Script Zcash.Validation.Historical Zcash.Runtime.NU8ScriptReadbackWork

private meta def require (name : String) (actual : Bool) : IO Unit :=
  unless actual do throw (IO.userError name)

private meta def envelope (expiry : Nat) (deltas : List (Envelope.Entry Int)) (t : Transparent.Value)
    (extra : List (Envelope.Entry ByteArray) := []) : IO ByteArray := do
  let .ok payloads := Transparent.encode t | throw (IO.userError "transparent fixture encoding")
  let .ok raw := Envelope.encode ⟨⟨0x80000007,0x8787a320,Zcash.Network.NU8.branchId.toNat,expiry⟩,
    deltas, ⟨⟨0,0⟩,payloads.effect⟩ :: extra, payloads.auth.toList.map (⟨⟨0,0⟩,·⟩)⟩
    | throw (IO.userError "V7 fixture encoding")
  return raw

/-- Prepare genuine wire transactions and recomputed block commitments against a supplied cut.
The ordinary transaction spends the retained legacy and PQ coins, in that order. -/
private meta def prepare (pqBody : ByteArray) : IO Policy.Prepared := do
  let activation := 600
  let height := activation + 1
  let configured := Tests.HistoricalSourceDomain.configured
  let co := {configured with
    nu7 := some ⟨12,600⟩
    activations := {configured.activations with nu8 := some activation}
    pow := {configured.pow with powLimit := 2^240}
    subsidy := {configured.subsidy with founders := #[⟨"unused", .empty⟩]}}
  let profileId := String.ofList (List.replicate 64 '0')
  let profile : Zcash.Network.Historical.Profile := ⟨"readback-test",profileId,co,false⟩
  let cut : Fees.Cut := ⟨profile.profileSha256,Fees.revision,some activation,co.subsidy.maxSubsidy,
    Hash32.zero.toWireBytes,height - 1,height⟩
  let some reserve := Fees.reserve co height 0 0 0 | throw (IO.userError "fixture subsidy")
  let subsidy := reserve.subsidy
  let deposits := Economics.deposits (sourceDeferredContribution co height subsidy) (Economics.future co height subsidy)
  let miner := subsidy - (deposits.map Prod.snd).sum
  let economic := Coinbase.appendView .empty .empty ⟨height,subsidy,deposits,⟨0,0⟩,[],none⟩
  let reward ← envelope height [⟨⟨0,0⟩,-miner⟩,⟨⟨1,0⟩,miner⟩]
    ⟨[],[⟨miner,ByteArray.mk #[0x51]⟩],[],[],none,none⟩ [⟨⟨1,0⟩,economic⟩]
  let legacyPoint : OutPoint := ⟨1,0⟩
  let pqPoint : OutPoint := ⟨2,0⟩
  let legacy : Coins.Coin := ⟨legacyPoint,.legacy ⟨1,ByteArray.mk #[0x00,0xa8,0x75,0x51]⟩,activation,false,7,none⟩
  let some commit := Hash32.ofWireBytes (PQ.VM.bodyCommitment pqBody) | throw (IO.userError "commitment width")
  let pq : Coins.Coin := ⟨pqPoint,.pq ⟨1,0,1,commit⟩,activation,false,7,none⟩
  let spend ← envelope 0 [] ⟨[⟨legacyPoint,0xffffffff⟩],[⟨2,ByteArray.mk #[0x51]⟩],
    [⟨pqPoint,0xffffffff⟩],[],some 0,
    some ⟨[⟨ByteArray.mk #[0],.empty⟩],[⟨ByteArray.mk #[0],appendVarBytes .empty pqBody⟩]⟩⟩
  let d : Policy.Deployment := ⟨⟨profile,height - 1,Hash32.zero,some Hash32.zero⟩,none⟩
  let parent : Coins.Parent := ⟨⟨cut,⟨{Zcash.Accounting.PoolEffects.Deltas.zero with transparent := 2},0,0⟩,0⟩,
    [(legacyPoint,legacy),(pqPoint,pq)]⟩
  let header : Zcash.Header.Wire.Value := ⟨4,Hash32.zero,Hash32.zero,Hash32.zero,0,0,
    Hash32.zero.toWireBytes,.empty⟩
  let encode := fun h => Zcash.Block.Framing.append (· ++ ·) .empty ⟨h,[reward,spend]⟩
  let blockInput := fun (raw : ByteArray) => (⟨⟨raw,0,raw.size⟩,11,2,raw.size⟩ : Block.Input)
  let .ok roots := Block.decodeExact Sha256.hash Blake2b256.Model.hash (blockInput (encode header))
    | throw (IO.userError "fixture commitments")
  let source := encode {header with
    merkleRoot := roots.transactionTree.root
    commitment := Zcash.Commitments.HistoryAuthorization.combine Blake2b256.Model.hash Hash32.zero roots.authorizationRoot}
  let request : Policy.Request := ⟨d,blockInput source,parent,.feesAndFields ⟨cut,subsidy,deposits⟩⟩
  let .ok p := Policy.prepare request (Policy.pureBuilder Sha256.hash request.input)
    | throw (IO.userError "policy refused the Script readback fixture before authorization")
  return p

private meta def probe : IO Unit := do
  -- A committed OP_0 OP_NOP parses and finishes with a false top, not an association error.
  let p ← prepare (ByteArray.mk #[0x00,0x61])
  let [job] := Legacy.jobs p.proposal | throw (IO.userError "one reached V7 legacy job")
  let [pqJob] := PQ.jobs p.proposal | throw (IO.userError "one subsequent PQ job")
  let .ok [] := OldScript.plan p | throw (IO.userError "no older jobs")
  let .hash site .sha256 input _ := Legacy.program job | throw (IO.userError "reached SHA256")
  require "OP_0 supplies an empty operand" input.isEmpty
  let digest := (Sha256.hash input).val
  let wrong := digest.set! 0 (digest[0]! ^^^ 1)
  require "one-bit substitution retains width" (digest.size == 32 && wrong.size == 32 && digest != wrong)
  let scope := Legacy.binding p.flight.context.profile p.request
  let build : PQ.Build := ⟨"no-provider", "no-provider"⟩
  let session : PQ.Session := ⟨scope,build⟩
  let .ok parsed := PQ.VM.parse pqJob.script pqJob.commitment | throw (IO.userError "committed PQ body")
  let .done (.error .falseTop) := PQ.program pqJob parsed | throw (IO.userError "genuine PQ terminal result")
  let pqRow : PQ.Record := ⟨pqJob,some parsed.body.data,[]⟩
  let .error (.script 1 0 .falseTop) := PQ.scan session [pqJob] [pqRow]
    | throw (IO.userError "associated PQ refusal")
  let old : OldScript.Transcript := ⟨scope,[]⟩
  let answer := fun digest => (⟨⟨scope,[⟨job,[.hash site .sha256 input digest]⟩]⟩,⟨session,[pqRow]⟩⟩ : Policy.Answers)
  let honest := answer digest
  let poisoned := answer wrong
  for a in [honest,poisoned] do
    let .ok () := Legacy.scan [job] a.legacy.records | throw (IO.userError "ordinary width-only replay")
    let .error (.consensusPolicy (.authorization (.pqScript 1 0 .falseTop))) := Transparent.check p build a old
      | throw (IO.userError "ordinary check did not reach PQ")
  let .error (.consensusPolicy (.authorization (.pqScript 1 0 .falseTop))) :=
      Transparent.checkLocal ScriptLocal.combined p build honest old
    | throw (IO.userError "honest V7 readback changed the subsequent PQ refusal")
  let .error (.providerPolicy (.authorization .association)) :=
      Transparent.checkLocal ScriptLocal.combined p build poisoned old
    | throw (IO.userError "PQ masked the substituted V7 digest")
  let .error (.consensusPolicy (.authorization (.pqScript 1 0 .falseTop))) :=
      Transparent.checkLocal {} p build poisoned old
    | throw (IO.userError "the native default performed local readback")
  -- Deliberately attach an unrelated old record: it is not reached, even if it would fail readback.
  let foreignOld : OldScript.Transcript := ⟨scope,[⟨9,0,[.hash site .sha256 input wrong]⟩]⟩
  let .error (.consensusPolicy (.authorization (.pqScript 1 0 .falseTop))) :=
      Transparent.checkLocal ScriptLocal.combined p build honest foreignOld
    | throw (IO.userError "scanned an unreached old record")
  let ordinary := Transparent.check p build honest foreignOld
  require "only one local evaluation, no old work"
    ((measured ScriptLocal.combined honest foreignOld ordinary).2 == 1 &&
      (measured {} honest foreignOld ordinary).2 == 0)
  let unrelated := {honest with legacy := {honest.legacy with scope := {scope with job := scope.job + 1}}}
  let early := Transparent.check p build unrelated old
  let .error (.providerPolicy (.authorization (.legacyAssociation .association))) :=
      Transparent.checkLocal ScriptLocal.combined p build unrelated old
    | throw (IO.userError "the earlier association failure was masked")
  require "no local evaluation after early association failure" ((measured ScriptLocal.combined unrelated old early).2 == 0)
  IO.println "NU8 readback: associated PQ falseTop preserved for honest/default, substituted SHA256 refused, no old work"

#eval probe

end Tests.NU8ScriptReadback
