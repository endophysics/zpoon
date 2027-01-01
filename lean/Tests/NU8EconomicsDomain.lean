module

import Zcash.Experimental.NU8.Coins.CompositionProofs
meta import Zcash.Experimental.NU8.Coins.CompositionProofs
import Zcash.Network.NU8
meta import Zcash.Network.NU8
import Zcash.Transaction.V7.Coinbase.Exec
meta import Zcash.Transaction.V7.Coinbase.Exec
import Zcash.Transaction.V7.Envelope.Writer
meta import Zcash.Transaction.V7.Envelope.Writer
import Zcash.Transaction.V7.Transparent.Writer
meta import Zcash.Transaction.V7.Transparent.Writer
import Zcash.Transaction.V7.Shielded.Writer
meta import Zcash.Transaction.V7.Shielded.Writer

namespace Tests.NU8EconomicsDomain
open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types
open Zcash.Transaction.V7 Zcash.Network.Historical Zcash.Validation.Historical
open Zcash.Experimental.NU8 Zcash.Accounting.PoolEffects

private def profile : Profile :=
  ⟨"economic-component", "0000000000000000000000000000000000000000000000000000000000000000",
   ⟨⟨0,0,"",0,.empty,0,.empty⟩,
    ⟨some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 480,some 500⟩,
    ⟨200,9,1,17,16,32,150,75,true,none⟩,
    ⟨2100000000000000,1250000000,0,144,288,100,false,#[⟨"founder",.empty⟩],6,#[],#[]⟩,
    ⟨0,none,0,false,none⟩,none,some ⟨0,500⟩,none⟩,false⟩

private def co := profile.consensus
private def m := co.subsidy.maxMoney
private def height : Nat := 600
private def branch := Zcash.Network.NU8.branchId.toNat
private def cut : Fees.Cut :=
  ⟨profile.profileSha256,Fees.revision,co.activations.nu8,co.subsidy.maxSubsidy,
    (1 : Hash32).toWireBytes,height-1,height⟩
private def parameters : Coins.Parameters := ⟨branch,1,100000⟩
private def scope (bytes : ByteArray) : Cursor := ⟨bytes,0,bytes.size⟩
private def needWire (r : Except DecodeError α) : Except String α :=
  r.mapError fun _ => "fixture wire"

private def opTrue : ByteArray := ⟨#[0x51]⟩
private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
private def sig : Shielded.SignatureValue := ⟨⟨#[0]⟩,zeros 64⟩

-- Original wire is checked by the accounting route, not by any shielded prover.
private def sapling : Except String Shielded.Payloads := needWire <| Shielded.Sapling.encode
  ⟨[⟨1,2,3⟩],[],⟨some (zeros 32),[zeros 192],[sig],[],sig⟩⟩

private def action (pool : Shielded.Pool) (flags : UInt8) : Except String Shielded.Payloads :=
  needWire <| Shielded.Protocol.encode pool
    ⟨[⟨1,2,3,4,5,zeros 580,zeros 80⟩],flags,
      ⟨zeros 32,zeros (Shielded.Protocol.proofSize 1),[sig],sig⟩⟩

private def item (id : Nat) (a : α) : Envelope.Entry α := ⟨⟨id,0⟩,a⟩
private def v7 (deltas : List (Envelope.Entry Int)) (effects auths : List (Envelope.Entry ByteArray)) :
    Except String ByteArray := needWire <| Envelope.encode
  ⟨⟨0x80000007,0x8787a320,branch,0⟩,deltas,effects,auths⟩

private def shieldedOnly (s o fee : Int) : Except String ByteArray := do
  let sp ← sapling
  let orch ← action .orchard 1
  let iron ← action .ironwood 2
  v7 [item 2 s,item 3 o,item 4 (-m),item 5 (-fee)]
    [item 2 sp.effect,item 3 orch.effect,item 4 iron.effect]
    [item 2 sp.auth,item 3 orch.auth,item 4 iron.auth]

private def standalone (s o fee : Int) : Except String Fees.Row := do
  let bytes ← shieldedOnly s o fee
  Fees.inspect co height 1 ⟨1,scope bytes,[]⟩

-- A positive prefix crosses MAX_MONEY before cancellation. This is a
-- standalone public-rule witness, not a claim about a privately backed spend.
#guard match standalone (m / 2 + 1) (m / 2 + 1) 2 with
  | .ok row => Fees.gross Flow.release row.detail == m + 2 &&
      Fees.gross Flow.deposit row.detail == m && row.detail.paid == 2
  | .error _ => false

#guard match standalone (m / 2 + 1) (m / 2 + 1) 3 with
  | .error "balance" => true
  | _ => false

-- The exact zero map sum does not waive an out-of-range individual operand.
#guard match standalone (m + 1) 1 2 with
  | .error "bundleRange" => true
  | _ => false

private def donor (hash : Hash32) (value : Int) : Coins.Coin :=
  ⟨⟨hash,0⟩,.legacy ⟨value,opTrue⟩,490,false,5,none⟩

private def legacy (six : Bool) (point : OutPoint) (outputs : List Int) : ByteArray :=
  let hdr := appendLE (appendLE (appendLE .empty 4 (if six then 0x80000006 else 0x80000005)) 4
    (if six then 0xd884b698 else 0x26a7270a)) 4 branch
  let hd := hdr ++ zeros 8
  let txin := appendLE ((appendLE (point.hash.appendWireBytes (hd.push 1)) 4 point.index.toNat).push 0)
    4 0xffffffff
  let outs := outputs.foldl (fun b value => appendVarBytes (appendI64 b value) opTrue)
    (appendCompactSize64 txin outputs.length)
  outs ++ zeros (if six then 4 else 3)

private def ordinary (c : Coins.Coin) (output : Int) : Except String ByteArray := do
  let t ← needWire <| Transparent.encode
    ⟨[⟨c.point,0xffffffff⟩],[⟨output,opTrue⟩],[],[],some 0,some ⟨[⟨⟨#[0]⟩,.empty⟩],[]⟩⟩
  let sp ← sapling
  let iron ← action .ironwood 2
  v7 [item 2 6,item 4 (-1),item 5 (-2),item 6 (-3)]
    [item 0 t.effect,item 2 sp.effect,item 4 iron.effect]
    ((t.auth.toList.map (item 0)) ++ [item 2 sp.auth,item 4 iron.auth])

private def coinbase (f : Fees.Funding) (collection : Int) (declaredSubsidyOffset : Int) :
    Except String ByteArray := do
  let allowance := f.subsidy - f.total - 4 -- floor(60% * (2+3+2)), not a sum of per-row floors
  let paid := allowance + collection - 5
  let t ← needWire <| Transparent.encode ⟨[],[⟨paid,opTrue⟩],[],[],none,none⟩
  let economics := Coinbase.appendView .empty .empty
    ⟨height,f.subsidy + declaredSubsidyOffset,f.deposits,⟨0,0⟩,[],none⟩
  v7 [item 0 (-paid),item 1 allowance,item 5 collection,item 6 (-5)]
    [item 0 t.effect,item 1 economics] []

private def candidates (turnover output collection : Int) (declaredSubsidyOffset : Int := 0)
    (parentTransparent : Int := 30) :
    Except Coins.ResolverError Coins.EconomicProposal := do
  let first := donor 10 9
  let second := donor 11 10
  let third := donor 12 turnover
  let entries := [first,second,third].map fun c => (c.point,c)
  let base : Fees.Parent := ⟨cut,⟨⟨parentTransparent,0,6,0,0⟩,13,19⟩,20001⟩
  -- Deliberately supplied obligations: this case tests assessment and both
  -- installed lockbox coordinates, not selection of a funding deployment.
  let f : Fees.Funding := ⟨cut,sourceTotalBlockSubsidy co height base.reserve,[(0,11),(1,7)]⟩
  let reward ← (coinbase f collection declaredSubsidyOffset).mapError
    fun _ => .frame 0 .framing
  let spend ← (ordinary third output).mapError fun _ => .frame 3 .framing
  let txs := ([reward,legacy false first.point [7],legacy true second.point [7],spend].zipIdx).map
    fun (bytes,i) => (⟨i,scope bytes,.all⟩ : Coins.Occurrence)
  let parent : Coins.Parent := ⟨base,entries⟩
  let table ← Coins.load co cut entries
  let (rows,_) ← Coins.walk co height (Coins.readFrame parameters) (Coins.retainedIds parent) 0 ∅ table txs
  Coins.assess profile base f rows

-- All three versions reach real inventory resolution and assessment. The V7
-- ordinary row turns over MAX_MONEY transparently at zero net while moving
-- value from Sapling to Ironwood, fee collection and the reserve.
#guard match candidates m m 7 with
  | .ok q =>
    match q.rows with
    | [cb,v5,v6,v7row] =>
      cb.resolved.frame.version == 7 && v5.resolved.frame.version == 5 &&
        v6.resolved.frame.version == 6 && v7row.resolved.frame.version == 7 &&
        ([v5,v6,v7row].map Coins.EconomicRow.paid) == [2,3,2] && q.fees == 7 && q.removals == 8 &&
        v7row.flows.transparent == ⟨m,m⟩ && v7row.flows.deltas.transparent == 0 &&
        v7row.gross Flow.release == m + 6 && v7row.gross Flow.deposit == m + 1 &&
        q.after.physical.sapling == 0 && q.after.physical.ironwood == 1 &&
        q.after.deferred == 24 && q.after.fdldf == 26 && q.change.base.feeContribution == 4 &&
        q.change.base.minerFees == 3 && q.change.base.additionalSubsidy > 0 &&
        q.change.child == 20001 - q.change.base.additionalSubsidy + 12 &&
        q.after.issued + q.change.child - (q.parent.balances.issued + q.parent.reserve) == q.change.scheduled
    | _ => false
  | .error _ => false

-- The above-limit public witness uses a structurally admissible supplied
-- inventory, *not* an actual backed parent: that one live coin alone exceeds
-- the cut's entire booked transparent pool, before the two other inputs.
example : (donor 12 m).payload.value > 30 := by decide

#guard match candidates m (m + 1) 7 with
  | .error (.rule (.output 3 none)) => true
  | _ => false

#guard match candidates (m + 1) (m + 1) 7 with
  | .error .parent => true
  | _ => false

#guard match candidates 7 7 6 with
  | .error (.rule (.coinbase 0 .collection)) => true
  | _ => false

#guard match candidates 7 7 7 1 with
  | .error (.rule (.coinbase 0 .subsidy)) => true
  | _ => false

#guard match candidates 7 7 7 0 (-1) with
  | .error .parent => true
  | _ => false

-- The first input consumes its own live coin; the missing second input must
-- retain both its original index and the transaction's nonzero ordinal.
#guard
  let live := donor 10 5
  let missing := donor 11 5
  let table := (∅ : Coins.Table).insert live.point live
  match Coins.consume co height 3 0 table [⟨live.point,.legacy,0⟩, ⟨missing.point,.legacy,0⟩] with
  | .error (.rule (.input 3 1 .missing)) => true
  | _ => false

-- Individually bounded old outputs totaling MAX_MONEY+1 still fail the
-- historical checked sum in both formats; they do not get V7 arithmetic.
#guard [false,true].all fun six =>
  let input := donor 10 m
  let bytes := legacy six input.point [m,1]
  let previous : Fees.Previous := ⟨input.point.hash.toWireBytes,0,m,opTrue,input.created⟩
  match Fees.inspect co height 1 ⟨1,scope bytes,[previous]⟩ with
  | .error "legacyAmounts" => true
  | _ => false

end Tests.NU8EconomicsDomain
