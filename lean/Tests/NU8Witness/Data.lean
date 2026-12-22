module

public import Tests.NU8Witness.Originals
public import Zcash.Experimental.NU8.Acceptance

@[expose] public section

namespace Tests.NU8Witness
open Zcash.Types Zcash.Transaction Zcash.Encoding.Fields Zcash.Primitives
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical hiding State
open Zcash.Chain.Historical Zcash.Network.Historical

def cbResolved (b : Bool) : Coins.Resolved :=
  ⟨⟨Block.Resolver.occurrence (coinRow b),Coins.digestPoint (coinId b),.old (.v5 (V5Projection.fields (cb b)))⟩,[]⟩
def spendResolved : Coins.Resolved :=
  ⟨⟨Block.Resolver.occurrence spendRow,Coins.digestPoint spendId,.old (.v5 (V5Projection.fields spend))⟩,[donor]⟩
def resolved (b : Bool) := cbResolved b :: (if b then [spendResolved] else [])
def insert (t : Coins.Table) (h : Nat) (r : Coins.Resolved) (v : Int) : Coins.Table :=
  let c := Coins.coinAt h r.frame 0 (.legacy ⟨v,ByteArray.mk #[81]⟩)
  t.insert c.point c
def firstTable : Coins.Table := insert ((∅ : Coins.Table).insert donor.point donor) 499 (cbResolved false) reward
def inventory (b : Bool) : Coins.Table :=
  if b then
    let parent := (∅ : Coins.Table).insert (Coins.coinAt 499 (cbResolved false).frame 0 (.legacy ⟨reward,ByteArray.mk #[81]⟩)).point
      (retainCoin (Coins.coinAt 499 (cbResolved false).frame 0 (.legacy ⟨reward,ByteArray.mk #[81]⟩)))
    let t := insert (parent.insert donor.point donor) 500 (cbResolved true) reward
    insert (t.erase donor.point) 500 spendResolved 7
  else firstTable

def balance (amount : Int) : Fees.Balances := ⟨⟨amount,0,0,0,0⟩,0,0⟩
def economicRow (row : Coins.Resolved) (base : Bool) : Coins.EconomicRow :=
  let flow : Zcash.Accounting.PoolEffects.Contributions :=
    ⟨if base then ⟨0,reward⟩ else ⟨7,7⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
  ⟨row,.old ⟨5,base,0,flow⟩,flow⟩
def economics (b : Bool) : Coins.EconomicProposal :=
  let cut := (flight b).context.block.cut
  let amount := if b then 7 + reward else 7
  ⟨⟨cut,balance amount,0⟩,⟨cut,reward,[]⟩,
   economicRow (cbResolved b) true :: (if b then [economicRow spendResolved false] else []),
   ⟨reward,reward,⟨0,0,0,0⟩,0⟩,balance (amount + reward)⟩
def proposal (b : Bool) : Coins.Proposal :=
  ⟨inventory b,resolved b,if b then [none,none] else [none],economics b⟩
def input (b : Bool) : SourceHistory.Input :=
  ⟨flight b,block b,checked b,record b,proposal b,⟨∅,∅,∅⟩,parentCache b⟩

def state (book : Book) (b : Bool) : State :=
  if b then ((input false).fill emptyTrees cache499).after (prior book) else prior book
def job (book : Book) (b : Bool) := scope (state book b) (gen b) (raw b)
def retained (book : Book) (b : Bool) := (input b).retained (state book b)

end Tests.NU8Witness
