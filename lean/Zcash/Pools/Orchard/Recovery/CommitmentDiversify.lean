module

public import Zcash.Pools.Orchard.Recovery.KeyAgreement
public import Zcash.Primitives.Pallas.GroupHash.Sound

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

open Statement Zcash.Primitives.Pallas

def diversifyDomain : ByteArray := "z.cash:Orchard-gd".toUTF8

/-- The fixed empty-message image. The coordinates and map witnesses below
    are checked against the actual byte-level GroupHash, not trusted as data. -/
def diversifyFallback : Point := .affine
  10768988237238338371351496677717728370655126853999122676869676565627374112831
  10721465123032558614345956521513689840994419172943221468098712395363447283645
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem diversifyFallback_hash : GroupHash.hash diversifyDomain.data.toList [] = some diversifyFallback := by
  apply GroupHash.Certificate.Verified.sound
  exact ⟨⟨20689748683394573578378328656205194980803520156772873180091143103654917112225,
    20151835557157236195980073324767323545080349233928665208283412888195663687242,
    14134435504698776686444156659012160425620749531871353871307306760243829581772,
    19986878405124426587583997081592184542865122935413000617837922960008599835021,
    12526475172216194233371109214119968516361095861627442480255657840004857111272⟩, by decide +kernel⟩

theorem diversifyFallback_admitted : GroupHash.Admitted diversifyDomain.data.toList [] := by decide

theorem diversify_admitted {d : ByteArray} (width : d.size = 11) :
    GroupHash.Admitted diversifyDomain.data.toList d.data.toList := by
  unfold GroupHash.Admitted
  simp only [Array.length_toList, ByteArray.size_data, width]
  decide

/-- The only exceptional branch retries the empty message, not `d` with a counter. -/
def diversifyResult (point : Point) : Point :=
  match point with
  | .identity => diversifyFallback
  | .affine .. => point

theorem diversifyResult_nonidentity (point : Point) : diversifyResult point ≠ .identity := by
  cases point <;> exact Point.noConfusion

theorem diversifyResult_eq (point : Point) :
    diversifyResult point = if point = .identity then diversifyFallback else point := by
  cases point <;> simp [diversifyResult]

/-- Exact, raw diversifier bytes: no text/hex interpretation or leading-zero stripping. -/
def diversifyBytes (d : ByteArray) : Option ByteArray := do
  if d.size != 11 then none else
    return encode (diversifyResult (← GroupHash.hash diversifyDomain.data.toList d.data.toList))

theorem diversifyBytes_spec {d : ByteArray} (width : d.size = 11) :
    ∃ point, GroupHash.Derives diversifyDomain.data.toList d.data.toList point ∧
      GroupHash.Derives diversifyDomain.data.toList [] diversifyFallback ∧
      diversifyBytes d = some (encode (diversifyResult point)) ∧
      diversifyResult point ≠ .identity ∧ (encode (diversifyResult point)).size = 32 := by
  obtain ⟨p, hp, _⟩ := GroupHash.exists_unique (diversify_admitted width)
  exact ⟨p, hp, GroupHash.hash_eq_some_iff.mp diversifyFallback_hash,
    by simp [diversifyBytes, width, GroupHash.hash_eq_some_iff.mpr hp],
    diversifyResult_nonidentity p, Zcash.Types.Hash32.toWireBytes_size _⟩

end Zcash.Pools.Orchard.Recovery
