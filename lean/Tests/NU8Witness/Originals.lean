module

public import Tests.NU8Witness.Bytes

@[expose] public section

namespace Tests.NU8Witness
open Zcash.Types Zcash.Transaction Zcash.Encoding.Fields Zcash.Primitives
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical hiding State
open Zcash.Chain.Historical Zcash.Network.Historical

-- A private model. NU7 begins at 498 so the predecessor is a one-leaf
-- V3 frontier. The two retained epochs have different branch domains.
def bits : Nat := 0x200f0f0f
def reward : Int := 104166666
def saplingRoot : Hash32 := 0x3e49b5f954aa9d3545bc6c37744661eea48d7c34e3000d82b7f0010c30f4c2fb
def sproutRoot : Hash32 := 0x59d2cde5e65c1414c32ba54f0fe4bdb3d67618125286e6a191317917c812c6d7
def profile : Profile :=
  ⟨"private-source-example", "0000000000000000000000000000000000000000000000000000000000000000",
   ⟨⟨0, 0, "", sproutRoot, ByteArray.mk #[0,0,0], saplingRoot, ByteArray.mk #[0,0,0]⟩,
    ⟨some 1, some 2, some 3, some 4, some 5, some 6,
     some 7, some 8, some 9, some 10, some 498, some 499⟩,
    ⟨200, 9, 0x0f0f0f * 2^232, 17, 16, 32, 150, 75, true, none⟩,
    ⟨2100000000000000, 1250000000, 0, 144, 288, 100, false,
     #[⟨"founder", ByteArray.empty⟩], 6, #[], #[]⟩,
    ⟨0, none, 0, false, none⟩, none, some ⟨0, 500⟩, none⟩, false⟩

def donor : Coins.Coin := ⟨⟨42,0⟩,.legacy ⟨7,ByteArray.mk #[81]⟩,490,false,5,none⟩
def sapling : TreeState := ⟨saplingRoot,ByteArray.mk #[0,0,0],0⟩
def action : TreeState := Zcash.Validation.Historical.emptyOrchardState.current
def emptyTrees : TreesAt := ⟨sapling,action,action⟩
def pool (t : TreeState) : NotePoolState := ⟨true,t,(∅ : Std.TreeMap Hash32 Hash32).insert t.root t.root,∅,0⟩

abbrev Book := Std.TreeMap Nat PrefixEntry

def prior (book : Book) : State :=
  let sprout : TreeState := ⟨sproutRoot,ByteArray.mk #[0,0,0],0⟩
  ⟨profile,498,498,8466,Array.ofFn (fun j : Fin 113 => ⟨BitVec.ofNat 256 (386+j.val),386+j.val,bits,17⟩),
    [(donor.point,donor)],⟨sprout,(∅ : Std.TreeMap Hash32 TreeState).insert sproutRoot sprout,∅,0⟩,
    pool sapling,pool action,pool action,some cache498,7,0,0,0,book⟩

-- false: activation; true: the next block. Each view retains the full
-- original buffer, including the sibling occurrence when there is one.
def gen (b : Bool) : Nat := if b then 1 else 0
def height (b : Bool) : Nat := 499 + gen b
def raw (b : Bool) : Branch.Input := ⟨if b then bytes500 else bytes499,height b⟩
def limit (b : Bool) : Nat := if b then 1644 else 1568
def cursor (b : Bool) (start : Nat := 0) : Cursor := ⟨(raw b).raw,start,limit b⟩
def cb (b : Bool) : V5.View :=
  ⟨cursor b 1488, ⟨1488,1568⟩, ⟨0x80000005⟩,0x26a7270a,0x42e13092,0,(height b).toUInt32,
   [⟨⟨0,0xffffffff⟩,⟨1546,1550⟩,0xffffffff⟩],[⟨reward,⟨1564,1565⟩⟩],
   ⟨⟨1565,1567⟩,[],[],none,none,[],[],[],none⟩,⟨⟨1567,1568⟩,[],none⟩⟩
def spend : V5.View :=
  ⟨cursor true 1568,⟨1568,1644⟩,⟨0x80000005⟩,0x26a7270a,0x42e13092,0,500,
   [⟨donor.point,⟨1626,1626⟩,0xffffffff⟩],[⟨7,⟨1640,1641⟩⟩],
   ⟨⟨1641,1643⟩,[],[],none,none,[],[],[],none⟩,⟨⟨1643,1644⟩,[],none⟩⟩

def coinId (b : Bool) := if b then coinId500 else coinId499
def coinAuth (b : Bool) := if b then coinAuth500 else coinAuth499
def parentCache (b : Bool) := if b then cache499 else cache498
def headerId (b : Bool) : Hash32 := if b then
  0x07eaa3c9da816c7a2c7ea76b15d85302193767689363879c85383c5bf61adb91 else
  0x077c36c2a9a362191aeb0bf72af9a98b6e7e065ae2543d976fb4d564acad2f5a
def previous (b : Bool) : Hash32 := if b then headerId false else 498
def authRoot (b : Bool) : Hash32 := if b then
  0x4153dbdf5c87b118c14ca6f124c3c1a617251713dc8587b1231c6ce9a311d437 else
  0x1dedca1c01bfd1604b9c2f86281a4f76445a05250e8bc85938c4d29d9e8634c7
def combined (b : Bool) : Hash32 := if b then
  0x34bc5112ace8f57e2225cd883735c7c618c2b09fe70fc9f36118bc5766e52ba8 else
  0xb55b9e3333ad2ab90705af6f7e98bd700a7b0c4d7578ffe65e587ab67b7c5433
def merkle (b : Bool) : Hash32 := if b then
  0x7d72021895a6d03b2fc48d3aa6c641fb55f7dea8f7a3b3fde816b5eda99a72c5 else
  0xe39e0d43e23cbcf2c2ecd59b8f1a916577c68df2c68c6c4659f90e59f15afaed

def header (b : Bool) : Zcash.Header.Wire.View :=
  ⟨cursor b,⟨0,1487⟩,4,previous b,merkle b,combined b,(height b).toUInt32,bits.toUInt32,
    ⟨108,140⟩,⟨143,1487⟩⟩
def view (b : Bool) : Block.Wire.View :=
  ⟨cursor b,⟨0,limit b⟩,header b,⟨1487,1488⟩,
    .old (.v5 (cb b)) :: (if b then [.old (.v5 spend)] else [])⟩

theorem cbDTO (b : Bool) : V5Projection.DTOAdmission (V5Projection.fields (cb b)) :=
  ⟨by change 1 ≤ UInt32.size; decide, (fun _ h => nomatch h), fun _ => rfl⟩
theorem spendDTO : V5Projection.DTOAdmission (V5Projection.fields spend) :=
  ⟨by change 1 ≤ UInt32.size; decide, (fun _ h => nomatch h), fun _ => rfl⟩

def deployment (b : Bool) : Policy.Deployment :=
  ⟨⟨profile,498 + gen b,previous b,some (parentCache b).root⟩,none⟩
def flight (b : Bool) : Policy.Flight :=
  ⟨Policy.selectedContext (deployment b) (cursor b) (header b) (parentCache b).root,
   ⟨view b,.old (.v5 (cb b) (cbDTO b)) :: (if b then [.old (.v5 spend spendDTO)] else [])⟩,
   .old (.v5 (V5Projection.fields (cb b))) :: (if b then [.old (.v5 (V5Projection.fields spend))] else []),0⟩

def coinRow (b : Bool) := Block.row5 0 (cb b) (cbDTO b) (coinId b) (coinAuth b)
def spendRow := Block.row5 1 spend spendDTO spendId spendAuth
def block (b : Bool) : Block.Result :=
  ⟨view b,Zcash.Validation.Historical.MixedBlockProjection.fingerprintValue (if b then rawHash500 else rawHash499),
   headerId b,coinRow b :: (if b then [spendRow] else []),⟨merkle b,false⟩,authRoot b⟩
def checked (b : Bool) : Block.Checked := ⟨combined b⟩
def record (b : Bool) : HeaderRecord := ⟨headerId b,height b,bits,17⟩

-- Only calls to external SHA and Equihash, on the precise bytes demanded.
structure Calls (m : Meaning) : Prop where
  fingerprint0 : m.sha bytes499 = rawHash499
  fingerprint1 : m.sha bytes500 = rawHash500
  header0 : m.sha (bytes499.extract 0 1487) = firstHash499
  id0 : m.sha firstHash499.val = secondHash499
  header1 : m.sha (bytes500.extract 0 1487) = firstHash500
  id1 : m.sha firstHash500.val = secondHash500
  pair : m.sha (coinId500.val ++ spendId.val) = pairHash
  root : m.sha pairHash.val = pairRoot
  pow0 : m.equihash ⟨0,bytes499.extract 0 1487,200,9⟩
  pow1 : m.equihash ⟨1,bytes500.extract 0 1487,200,9⟩

end Tests.NU8Witness
