module

public import Zcash.Pools.Sprout.Circuit.Projection
public import Zcash.Pools.Sprout.Circuit.LayoutProofs

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Pools.Sprout.Statement

structure OldBounds (s : Build) (ports : OldPorts) : Prop where
  value : BitsBounds s ports.value
  secret : BitsBounds s ports.secret
  rho : BitsBounds s ports.rho
  trapdoor : BitsBounds s ports.trapdoor
  address : BitsBounds s ports.address
  nullifier : BitsBounds s ports.nullifier
  mac : BitsBounds s ports.mac
  path : ports.path.InBounds s

theorem OldBounds.mono {s t : Build} {ports : OldPorts} (h : OldBounds s ports) (e : s.Extends t) :
    OldBounds t ports :=
  ⟨bitsBounds_mono h.value e, bitsBounds_mono h.secret e, bitsBounds_mono h.rho e,
    bitsBounds_mono h.trapdoor e, bitsBounds_mono h.address e, bitsBounds_mono h.nullifier e,
    bitsBounds_mono h.mac e,
    ⟨fun i => bitsBounds_mono (h.path.1 i) e, bitsBounds_mono h.path.2.1 e, h.path.2.2.mono e⟩⟩

structure OldValid (get : Lookup) (ports : OldPorts) : Prop where
  value : BitsValid get ports.value
  secret : BitsValid get ports.secret
  rho : BitsValid get ports.rho
  trapdoor : BitsValid get ports.trapdoor
  address : BitsValid get ports.address
  nullifier : BitsValid get ports.nullifier
  mac : BitsValid get ports.mac
  path : ports.path.Valid get

/-- The old-slot clauses concern the actual decoded ports, under every satisfying
    valuation. No witness source is involved in this predicate. -/
structure OldSemantics (slot : Slot) (hSig anchor : Vector Bit 256)
    (ports : OldPorts) (get : Lookup) : Prop where
  valid : OldValid get ports
  authority : (projectOld get ports).note.addressKey = prfAddr (projectOld get ports).secret 0
  nullifier : readHash get ports.nullifier =
    prfNf (projectOld get ports).secret (projectOld get ports).note.rho
  mac : readHash get ports.mac = prfMac (projectOld get ports).secret slot (readHash get hSig)
  enforcement : (projectOld get ports).note.value ≠ 0 → (projectOld get ports).enforcePath = true
  membership : (projectOld get ports).enforcePath = true →
    (projectOld get ports).path.root (projectOld get ports).note.commitment = readHash get anchor

def OldInputMatches (source : Source) (hSig anchor : Vector Bit 256) (get : Lookup) : Prop :=
  match source with
  | none => True
  | some (p, w) => Statement.Holds p w ∧ readHash get hSig = p.hSig ∧ readHash get anchor = p.anchor

def OldRealizes (source : Source) (slot : Slot) (ports : OldPorts) (get : Lookup) : Prop :=
  match source with
  | none => True
  | some (p, w) => projectOld get ports = w.old slot ∧
    readHash get ports.nullifier = nullifierAt p slot ∧ readHash get ports.mac = macAt p slot

theorem readHash_agrees {s : Build} {get other : Lookup} {word : Vector Bit 256}
    (agree : s.Agrees get other) (bounds : BitsBounds s word) :
    readHash get word = readHash other word := congrArg decodeHash (readBits_agrees agree bounds)

theorem readSecret_agrees {s : Build} {get other : Lookup} {word : Vector Bit 252}
    (agree : s.Agrees get other) (bounds : BitsBounds s word) :
    readSecret get word = readSecret other word := congrArg decodeSecret (readBits_agrees agree bounds)

private theorem path_agrees {s : Build} {get other : Lookup} {ports : PathPorts}
    (agree : s.Agrees get other) (bounds : ports.InBounds s) :
    readPath get ports = readPath other ports := by
  have siblings : ports.siblings.map (readHash get) = ports.siblings.map (readHash other) := by
    ext i hi : 1
    simpa only [Vector.getElem_map, Fin.getElem_fin] using readHash_agrees agree (bounds.1 ⟨i, hi⟩)
  have positions : (fun i : Fin 29 => ports.positions[i].read get) =
      (fun i : Fin 29 => ports.positions[i].read other) := by
    funext i
    exact Bit.read_agrees agree (bounds.2.1 i)
  exact congrArg₂ AuthenticationPath.mk siblings
    (congrArg (fun f => (Sapling.Circuit.Blake.fromBits f).toFin) positions)

theorem projectOld_agrees {s : Build} {get other : Lookup} {ports : OldPorts}
    (agree : s.Agrees get other) (bounds : OldBounds s ports) :
    projectOld get ports = projectOld other ports := by
  simp only [projectOld, readHash_agrees agree bounds.address, readAmount_agrees agree bounds.value,
    readHash_agrees agree bounds.rho, readHash_agrees agree bounds.trapdoor,
    readSecret_agrees agree bounds.secret, path_agrees agree bounds.path, Bit.read_agrees agree bounds.path.2.2]

theorem OldSemantics.agrees {s : Build} {get other : Lookup} {slot : Slot}
    {hSig anchor : Vector Bit 256} {ports : OldPorts} (hm : OldSemantics slot hSig anchor ports get)
    (agree : s.Agrees get other) (bounds : OldBounds s ports)
    (hSigBound : BitsBounds s hSig) (anchorBound : BitsBounds s anchor) :
    OldSemantics slot hSig anchor ports other := by
  have v := hm.valid
  have hv : OldValid other ports :=
    ⟨bitsValid_agrees agree bounds.value v.value, bitsValid_agrees agree bounds.secret v.secret,
      bitsValid_agrees agree bounds.rho v.rho, bitsValid_agrees agree bounds.trapdoor v.trapdoor,
      bitsValid_agrees agree bounds.address v.address, bitsValid_agrees agree bounds.nullifier v.nullifier,
      bitsValid_agrees agree bounds.mac v.mac,
      ⟨fun i => bitsValid_agrees agree (bounds.path.1 i) (v.path.1 i),
        bitsValid_agrees agree bounds.path.2.1 v.path.2.1,
        (Bit.valid_agrees agree bounds.path.2.2).mp v.path.2.2⟩⟩
  have old := projectOld_agrees agree bounds
  exact ⟨hv, by simpa only [old] using hm.authority,
    by simpa only [old, readHash_agrees agree bounds.nullifier] using hm.nullifier,
    by simpa only [old, readHash_agrees agree bounds.mac, readHash_agrees agree hSigBound] using hm.mac,
    by simpa only [old] using hm.enforcement,
    by simpa only [old, readHash_agrees agree anchorBound] using hm.membership⟩

theorem OldRealizes.agrees {s : Build} {get other : Lookup} {source : Source} {slot : Slot}
    {ports : OldPorts} (hm : OldRealizes source slot ports get) (agree : s.Agrees get other)
    (bounds : OldBounds s ports) : OldRealizes source slot ports other := by
  cases source with
  | none => exact trivial
  | some data =>
    obtain ⟨p, w⟩ := data
    simpa only [OldRealizes, projectOld_agrees agree bounds, readHash_agrees agree bounds.nullifier,
      readHash_agrees agree bounds.mac] using hm

end Zcash.Pools.Sprout.Circuit.JoinSplit
