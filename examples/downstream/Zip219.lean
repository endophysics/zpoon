module

public import Zcash.Experimental.NU8
meta import Zcash.Experimental.NU8

public section

open Zcash.Experimental.NU8.Zip219 Zcash.Network.Historical Zcash.Encoding.Fields

namespace Example.Zip219

-- A local research schedule, not a configured public deployment or a prefix.
private def research : Profile :=
  ⟨"zip219-example", String.ofList (List.replicate 64 '0'),
   ⟨⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩,
    ⟨some 2, some 4, some 6, some 8, some 106, some 108,
     some 280, some 296, some 412, some 420, some 480, some 500⟩,
    ⟨200, 9, 1, 17, 16, 32, 150, 75, false, some 299187⟩,
    ⟨2_100_000_000_000_000, 1_250_000_000, 0, 144, 288, 100, false,
     #[⟨"research", ⟨#[81]⟩⟩], 6, #[], #[]⟩,
    ⟨0, none, 0, false, none⟩, some 408, none, none⟩, false⟩

private def exact (b : ByteArray) : Cursor := ⟨b,0,b.size⟩

-- V5 with one Spend and +1 balancing value. No proof verification here.
private def ordinary : Cursor :=
  let bytes := ByteArray.mk #[5,0,0,128,10,39,167,38,91,22,165,55,0,0,0,0,0,0,0,0,0,0,1]
  exact (bytes ++ ⟨Array.replicate 96 0⟩ ++ ⟨#[0,1]⟩ ++ ⟨Array.replicate (7+32+192+64+64+1) 0⟩)

-- Presence of effecting type 1, even with an opaque nonzero variant.
-- No Coinbase payload, registry, height or subsidy validation is implied.
private def coinbase : Cursor := exact ⟨#[7,0,0,128,32,163,135,135,91,22,165,55,0,0,0,0,
    0,1,1,9,1,85,0]⟩

private def observes (parent : Nat) (active : Bool) : Bool :=
  match run research ⟨⟨parent⟩, parent+1⟩ 1 [ordinary,coinbase] with
  | .ok ⟨a,[⟨0,_,.ok (f,d)⟩,⟨1,_,.ok (g,e)⟩],some (.ok [0,0])⟩ =>
    a == active && f.version == 5 && !f.coinbase && f.spends == 1 && f.flow.delta == -1 &&
      g.version == 7 && g.coinbase && g.flow.delta == 0 &&
      d == (if active then .allowed else .inactive) && e == d
  | _ => false

#guard observes 498 false && observes 499 true

example {r : Report} {after : List Int}
    (ok : run research ⟨⟨499⟩,500⟩ 1 [ordinary,coinbase] = .ok r)
    (active : r.active = true) (checked : r.amount = some (.ok after)) :
    0 ≤ after.getLastD 1 ∧ after.getLastD 1 ≤ 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,range,bound⟩ := run_nonIncrease ok active checked
  exact ⟨range.1,bound⟩

end Example.Zip219
