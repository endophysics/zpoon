module

public import Zcash.Pools.Sapling.Circuit.SystemStrictRange
public import Zcash.Primitives.Pedersen.Protocol

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.HashRegions

open Statement R1CS
open Zcash.Pools.Sapling.Circuit.System (valueWires)
open System.Strict (ReprSite)
open Zcash.Primitives.Pedersen

/-- The SDK representation gadget reads canonical `v` little-endian, then the
    least significant bit of canonical `u`. The other 254 `u` bits and the
    strict decomposition's prefix products are not consumed by the hash. -/
def reprWires (site : ReprSite) : List Var := site.ports.toList.flatten

def noteBaseSite : SaplingCircuitKind → ReprSite
  | .output => System.Strict.outputSites[0]
  | .spend => System.Strict.spendSites[2]

def spendRecipientSite : ReprSite := System.Strict.spendSites[3]

def recipientWires : SaplingCircuitKind → List Var
  | .output => outputLayout.recipientWord.toList
  | .spend => reprWires spendRecipientSite

def noteWires (kind : SaplingCircuitKind) : List Var :=
  (valueWires kind).toList ++ reprWires (noteBaseSite kind) ++ recipientWires kind

/-- Semantic inputs projected from the same assignment as the gadget rows.
    Output consumes the recipient's raw bits, without requiring a point. -/
def noteBase (kind : SaplingCircuitKind) (σ : Var → Fr) : Point :=
  (noteBaseSite kind).point.read σ

def noteRecipient : SaplingCircuitKind → (Var → Fr) → Zcash.Types.Hash32
  | .output, σ => readWord σ outputLayout.recipientWord
  | .spend, σ => (spendRecipientSite.point.read σ).representation

def merkleWires (layer : Fin 32) : List Var :=
  let loc := spendLayout.merkle[layer]
  loc.left.toList ++ loc.right.toList

/-- `layer` is bottom-up, exactly the integer personalized by the SDK. The
    statement protocol numbers the same levels from the top instead. -/
def merkleMessage (layer : Fin 32) (σ : Var → Fr) : BitVec 516 :=
  let loc := spendLayout.merkle[layer]
  Protocol.merkleBits (31 - layer.val) (readWord σ loc.left).toFin (readWord σ loc.right).toFin

def noteMessage (kind : SaplingCircuitKind) (σ : Var → Fr) : BitVec 582 :=
  Protocol.noteBits (noteBase kind σ).representation (noteRecipient kind σ) (System.captureValue kind σ)

/-- Booleanity alone suffices for raw ports. Packed point ports additionally
    need the canonical representation, not just field-coordinate congruence. -/
def ReadsRepresentation (site : ReprSite) (σ : Var → Fr) : Prop :=
  (reprWires site).map (readBit ∘ σ) = NoteTree.leBits 256 (site.point.read σ).representation.toNat

@[simp] theorem leBits_readWord (σ : Var → Fr) (ws : Vector Var width) :
    NoteTree.leBits width (readWord σ ws).toNat = ws.toList.map (readBit ∘ σ) := by
  rw [readWord_toNat]
  simpa only [List.length_map, Vector.length_toList] using
    System.Strict.leBits_bitsNat (ws.toList.map (readBit ∘ σ))

private theorem leBits_append (hi : BitVec n) (lo : BitVec m) :
    NoteTree.leBits (n + m) (hi ++ lo).toNat = NoteTree.leBits m lo.toNat ++ NoteTree.leBits n hi.toNat := by
  apply List.ext_getElem (by simp [Nat.add_comm])
  intro i left right
  rw [List.getElem_append]
  simp only [NoteTree.leBits_length]
  have get {width value i : Nat} (valid : i < (NoteTree.leBits width value).length) :
      (NoteTree.leBits width value)[i] = value.testBit i := List.getElem_ofFn valid
  rw [get]
  change (hi ++ lo).getLsbD i = _
  rw [BitVec.getLsbD_append]
  split <;> simp only [get, BitVec.getLsbD]

/-- Order-sensitive equality of all 582 consumed bits. Neither the output
    of the hash nor a digest equality is assumed here. -/
theorem noteMessage_bits (kind : SaplingCircuitKind) (σ : Var → Fr)
    (hbase : ReadsRepresentation (noteBaseSite kind) σ)
    (hrecipient : kind = .spend → ReadsRepresentation spendRecipientSite σ) :
    NoteTree.leBits 582 (noteMessage kind σ).toNat =
      NoteTree.leBits 6 (63 : BitVec 6).toNat ++ (noteWires kind).map (readBit ∘ σ) := by
  have hpk : NoteTree.leBits 256 (noteRecipient kind σ).toNat =
      (recipientWires kind).map (readBit ∘ σ) := by
    cases kind
    · exact (hrecipient rfl).symm
    · exact leBits_readWord _ _
  have hgd : NoteTree.leBits 256 (noteBase kind σ).representation.toNat =
      (reprWires (noteBaseSite kind)).map (readBit ∘ σ) := hbase.symm
  rw [noteMessage, Protocol.noteBits_readback, hgd, hpk]
  simp only [noteWires, System.captureValue, UInt64.toNat_ofBitVec, leBits_readWord,
    List.map_append, List.append_assoc, show
    NoteTree.leBits 6 (63 : BitVec 6).toNat = List.replicate 6 true by decide]

/-- No canonical bound is imposed on the two non-strict 255-bit words. -/
theorem merkleMessage_bits (layer : Fin 32) (σ : Var → Fr) :
    NoteTree.leBits 516 (merkleMessage layer σ).toNat =
      NoteTree.leBits 6 (BitVec.ofNat 6 layer.val).toNat ++ (merkleWires layer).map (readBit ∘ σ) := by
  have hl := layer.isLt
  have label : NoteTree.depth - 1 - (31 - layer.val) = layer.val := by
    simp only [NoteTree.depth]
    omega
  let loc := spendLayout.merkle[layer]
  change NoteTree.leBits 516
    (((readWord σ loc.right ++ readWord σ loc.left) ++
      BitVec.ofNat 6 (NoteTree.depth - 1 - (31 - layer.val))).toNat) = _
  rw [label, leBits_append (readWord σ loc.right ++ readWord σ loc.left) (BitVec.ofNat 6 layer.val),
    leBits_append (readWord σ loc.right) (readWord σ loc.left)]
  simp only [merkleWires, leBits_readWord, List.map_append, loc]

end Zcash.Pools.Sapling.Circuit.HashRegions
