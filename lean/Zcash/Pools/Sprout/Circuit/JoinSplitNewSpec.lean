module

public import Zcash.Pools.Sprout.Circuit.LayoutProofs
public import Zcash.Pools.Sprout.Circuit.Projection

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Pools.Sprout.Statement

structure NewBounds (s : Build) (ports : NewPorts) : Prop where
  value : BitsBounds s ports.value
  address : BitsBounds s ports.address
  rho : BitsBounds s ports.rho
  trapdoor : BitsBounds s ports.trapdoor
  commitment : BitsBounds s ports.commitment

abbrev NewInputValid (phi : Vector Bit 252) (hSig : Vector Bit 256) (get : Lookup) : Prop :=
  BitsValid get phi ∧ BitsValid get hSig

/-- All claims apply to the assigned handles, independently of allocation callbacks. -/
structure NewMeaning (slot : Slot) (phi : Vector Bit 252) (hSig : Vector Bit 256)
    (ports : NewPorts) (get : Lookup) : Prop where
  value : BitsValid get ports.value
  address : BitsValid get ports.address
  rho : BitsValid get ports.rho
  trapdoor : BitsValid get ports.trapdoor
  commitment : BitsValid get ports.commitment
  rho_eq : (projectNew get ports).rho = prfRho (readSecret get phi) slot (readHash get hSig)
  commitment_eq : readHash get ports.commitment = (projectNew get ports).commitment

def NewInputMatches (source : Source) (phi : Vector Bit 252) (hSig : Vector Bit 256)
    (get : Lookup) : Prop :=
  match source with
  | none => False
  | some (p, w) => Holds p w ∧ readSecret get phi = w.phi ∧ readHash get hSig = p.hSig

def NewRealizes (source : Source) (slot : Slot) (ports : NewPorts) (get : Lookup) : Prop :=
  match source with
  | none => False
  | some (p, w) => projectNew get ports = w.new slot ∧
      readHash get ports.commitment = commitmentAt p slot

theorem newReadHash_agrees {s : Build} {x y : Lookup} {word : Vector Bit 256}
    (h : s.Agrees x y) (hb : BitsBounds s word) : readHash x word = readHash y word :=
  congrArg decodeHash (readBits_agrees h hb)

theorem newReadSecret_agrees {s : Build} {x y : Lookup} {word : Vector Bit 252}
    (h : s.Agrees x y) (hb : BitsBounds s word) : readSecret x word = readSecret y word :=
  congrArg decodeSecret (readBits_agrees h hb)

theorem NewBounds.mono {s t : Build} {ports : NewPorts} (hb : NewBounds s ports)
    (he : s.Extends t) : NewBounds t ports :=
  ⟨bitsBounds_mono hb.value he, bitsBounds_mono hb.address he, bitsBounds_mono hb.rho he,
    bitsBounds_mono hb.trapdoor he, bitsBounds_mono hb.commitment he⟩

theorem projectNew_agrees {s : Build} {ports : NewPorts} {x y : Lookup}
    (h : s.Agrees x y) (hb : NewBounds s ports) : projectNew x ports = projectNew y ports := by
  simp only [projectNew, newReadHash_agrees h hb.address, readAmount_agrees h hb.value,
    newReadHash_agrees h hb.rho, newReadHash_agrees h hb.trapdoor]

theorem NewMeaning.agrees {s : Build} {slot : Slot} {phi : Vector Bit 252}
    {hSig : Vector Bit 256} {ports : NewPorts} {x y : Lookup}
    (meaning : NewMeaning slot phi hSig ports x) (h : s.Agrees x y) (hb : NewBounds s ports)
    (hphi : BitsBounds s phi) (hsig : BitsBounds s hSig) : NewMeaning slot phi hSig ports y := by
  refine ⟨bitsValid_agrees h hb.value meaning.value, bitsValid_agrees h hb.address meaning.address,
    bitsValid_agrees h hb.rho meaning.rho, bitsValid_agrees h hb.trapdoor meaning.trapdoor,
    bitsValid_agrees h hb.commitment meaning.commitment, ?_, ?_⟩
  · rw [← projectNew_agrees h hb, ← newReadSecret_agrees h hphi, ← newReadHash_agrees h hsig]
    exact meaning.rho_eq
  · rw [← newReadHash_agrees h hb.commitment, ← projectNew_agrees h hb]
    exact meaning.commitment_eq

theorem NewRealizes.agrees {s : Build} {source : Source} {slot : Slot}
    {ports : NewPorts} {x y : Lookup} (realizes : NewRealizes source slot ports x)
    (h : s.Agrees x y) (hb : NewBounds s ports) : NewRealizes source slot ports y := by
  cases source with
  | none => exact realizes
  | some data =>
    obtain ⟨p, w⟩ := data
    dsimp only [NewRealizes] at realizes ⊢
    rwa [← projectNew_agrees h hb, ← newReadHash_agrees h hb.commitment]

end Zcash.Pools.Sprout.Circuit.JoinSplit
