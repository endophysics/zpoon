module

public import Zcash.Pools.Sprout.Circuit.NoteShape
public import Zcash.Pools.Sprout.Circuit.NoteModel
public import Zcash.Pools.Sprout.Circuit.HashProofs

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

private theorem prfPreimage_bounds (s : Build) (domain : Fin 16) (secret : Vector Bit 252)
    (tail : Vector Bit 256) (hs : BitsBounds s secret) (ht : BitsBounds s tail) :
    BitsBounds s (prfPreimage domain secret tail) :=
  prfPreimage_pred (fun b => b.InBounds s) (fun _ => trivial) domain secret tail hs ht

private theorem commitmentPreimage_bounds (s : Build) (address : Vector Bit 256)
    (value : Vector Bit 64) (rho trapdoor : Vector Bit 256) (ha : BitsBounds s address)
    (hv : BitsBounds s value) (hr : BitsBounds s rho) (ht : BitsBounds s trapdoor) :
    BitsBounds s (commitmentPreimage address value rho trapdoor) :=
  commitmentPreimage_pred (fun b => b.InBounds s) (fun _ => trivial) address value rho trapdoor ha hv hr ht

/-- The actual ordered PRF program is sound for every satisfying lookup and
    constructively realizes the unpadded compression on a satisfying prefix. -/
theorem prfProgram_verified (s : Build) (hw : s.system.WellFormed) (domain : Fin 16)
    (secret : Vector Bit 252) (tail : Vector Bit 256) (hs : BitsBounds s secret) (ht : BitsBounds s tail) :
    Program.Verified s (prfProgram domain secret tail)
      (fun get => BitsValid get secret ∧ BitsValid get tail)
      (fun out get => BitsValid get out ∧
        readHash get out = NoteTree.compress (Statement.prfHead domain (readSecret get secret)) (readHash get tail)) := by
  refine (sha256Block_verified s hw (prfPreimage domain secret tail)
    (prfPreimage_bounds s domain secret tail hs ht)).mono ?_ ?_
  · exact fun get h => prfPreimage_pred (fun b => b.Valid get) (Bit.literal_valid get) domain secret tail h.1 h.2
  · intro out get h
    refine ⟨h.1, (readHash_iff _ _ _).mpr ?_⟩
    rw [h.2, prfPreimage_read, shaCompressBits_eq]

private theorem addressTail_bounds (s : Build) : BitsBounds s (Vector.replicate 256 (.literal false)) := by
  intro i
  simp only [Fin.getElem_fin, Vector.getElem_replicate, Bit.InBounds]

theorem addressProgram_verified (s : Build) (hw : s.system.WellFormed) (secret : Vector Bit 252)
    (hs : BitsBounds s secret) : Program.Verified s (addressProgram secret)
      (fun get => BitsValid get secret)
      (fun out get => BitsValid get out ∧ readHash get out = Statement.prfAddr (readSecret get secret) 0) := by
  refine (prfProgram_verified s hw Statement.addrDomain secret (Vector.replicate 256 (.literal false))
    hs (addressTail_bounds s)).mono ?_ ?_
  · intro get h
    refine ⟨h, fun i => ?_⟩
    simp only [Fin.getElem_fin, Vector.getElem_replicate, Bit.literal_valid]
  · intro out get h
    simpa [Statement.prfAddr] using h

theorem nullifierProgram_verified (s : Build) (hw : s.system.WellFormed) (secret : Vector Bit 252)
    (rho : Vector Bit 256) (hs : BitsBounds s secret) (hr : BitsBounds s rho) :
    Program.Verified s (nullifierProgram secret rho)
      (fun get => BitsValid get secret ∧ BitsValid get rho)
      (fun out get => BitsValid get out ∧
        readHash get out = Statement.prfNf (readSecret get secret) (readHash get rho)) :=
  prfProgram_verified s hw Statement.nfDomain secret rho hs hr

theorem macProgram_verified (s : Build) (hw : s.system.WellFormed) (nonce : Bool)
    (secret : Vector Bit 252) (hSig : Vector Bit 256) (hs : BitsBounds s secret) (hh : BitsBounds s hSig) :
    Program.Verified s (macProgram nonce secret hSig)
      (fun get => BitsValid get secret ∧ BitsValid get hSig)
      (fun out get => BitsValid get out ∧
        readHash get out = Statement.prfMac (readSecret get secret) (nonceSlot nonce) (readHash get hSig)) :=
  prfProgram_verified s hw (Statement.macDomain (nonceSlot nonce)) secret hSig hs hh

theorem rhoProgram_verified (s : Build) (hw : s.system.WellFormed) (nonce : Bool)
    (phi : Vector Bit 252) (hSig : Vector Bit 256) (hp : BitsBounds s phi) (hh : BitsBounds s hSig) :
    Program.Verified s (rhoProgram nonce phi hSig)
      (fun get => BitsValid get phi ∧ BitsValid get hSig)
      (fun out get => BitsValid get out ∧
        readHash get out = Statement.prfRho (readSecret get phi) (nonceSlot nonce) (readHash get hSig)) :=
  prfProgram_verified s hw (Statement.rhoDomain (nonceSlot nonce)) phi hSig hp hh

/-- For notes, the checked program instead computes full, padded SHA-256 of
    the 105-byte message specified by the independent `Statement.Note`. -/
theorem commitmentProgram_verified (s : Build) (hw : s.system.WellFormed) (address : Vector Bit 256)
    (value : Vector Bit 64) (rho trapdoor : Vector Bit 256) (ha : BitsBounds s address)
    (hv : BitsBounds s value) (hr : BitsBounds s rho) (ht : BitsBounds s trapdoor) :
    Program.Verified s (commitmentProgram address value rho trapdoor)
      (fun get => BitsValid get address ∧ BitsValid get value ∧ BitsValid get rho ∧ BitsValid get trapdoor)
      (fun out get => BitsValid get out ∧ readHash get out = (readNote get address value rho trapdoor).commitment) := by
  refine (sha256Note_verified s hw (commitmentPreimage address value rho trapdoor)
    (commitmentPreimage_bounds s address value rho trapdoor ha hv hr ht)).mono ?_ ?_
  · exact fun get h => commitmentPreimage_pred (fun b => b.Valid get) (Bit.literal_valid get)
      address value rho trapdoor h.1 h.2.1 h.2.2.1 h.2.2.2
  · intro out get h
    refine ⟨h.1, (readHash_iff _ _ _).mpr ?_⟩
    rw [h.2, commitmentPreimage_read, shaCommitmentBits_eq]

theorem prfProgram_inBounds (s : Build) (domain : Fin 16) (secret : Vector Bit 252)
    (tail : Vector Bit 256) (hs : BitsBounds s secret) (ht : BitsBounds s tail) :
    BitsBounds ((prfProgram domain secret tail).run s).2 ((prfProgram domain secret tail).run s).1 := by
  unfold prfProgram
  with_reducible exact
    sha256Block_inBounds s (prfPreimage domain secret tail) (prfPreimage_bounds s domain secret tail hs ht)

theorem addressProgram_inBounds (s : Build) (secret : Vector Bit 252) (hs : BitsBounds s secret) :
    BitsBounds ((addressProgram secret).run s).2 ((addressProgram secret).run s).1 := by
  unfold addressProgram
  with_reducible
    exact prfProgram_inBounds s Statement.addrDomain secret (Vector.replicate 256 (.literal false))
      hs (addressTail_bounds s)

theorem nullifierProgram_inBounds (s : Build) (secret : Vector Bit 252) (rho : Vector Bit 256)
    (hs : BitsBounds s secret) (hr : BitsBounds s rho) :
    BitsBounds ((nullifierProgram secret rho).run s).2 ((nullifierProgram secret rho).run s).1 := by
  unfold nullifierProgram
  with_reducible exact prfProgram_inBounds s Statement.nfDomain secret rho hs hr

theorem macProgram_inBounds (s : Build) (nonce : Bool) (secret : Vector Bit 252) (hSig : Vector Bit 256)
    (hs : BitsBounds s secret) (hh : BitsBounds s hSig) :
    BitsBounds ((macProgram nonce secret hSig).run s).2 ((macProgram nonce secret hSig).run s).1 := by
  unfold macProgram
  with_reducible exact prfProgram_inBounds s (Statement.macDomain (nonceSlot nonce)) secret hSig hs hh

theorem rhoProgram_inBounds (s : Build) (nonce : Bool) (phi : Vector Bit 252) (hSig : Vector Bit 256)
    (hp : BitsBounds s phi) (hh : BitsBounds s hSig) :
    BitsBounds ((rhoProgram nonce phi hSig).run s).2 ((rhoProgram nonce phi hSig).run s).1 := by
  unfold rhoProgram
  with_reducible exact prfProgram_inBounds s (Statement.rhoDomain (nonceSlot nonce)) phi hSig hp hh

theorem commitmentProgram_inBounds (s : Build) (address : Vector Bit 256) (value : Vector Bit 64)
    (rho trapdoor : Vector Bit 256) (ha : BitsBounds s address) (hv : BitsBounds s value)
    (hr : BitsBounds s rho) (ht : BitsBounds s trapdoor) :
    BitsBounds ((commitmentProgram address value rho trapdoor).run s).2
      ((commitmentProgram address value rho trapdoor).run s).1 := by
  unfold commitmentProgram
  with_reducible
    exact sha256Note_inBounds s (commitmentPreimage address value rho trapdoor)
      (commitmentPreimage_bounds s address value rho trapdoor ha hv hr ht)

end Zcash.Pools.Sprout.Circuit
