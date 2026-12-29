module

public import Zcash.Pools.Sapling.Circuit.WitnessBuild
public import Zcash.Pools.Sapling.Circuit.WitnessOutputBuild
public import Zcash.Pools.Sapling.Circuit.WitnessFillProof

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessConstruction

open R1CS GadgetRows Statement Statement.Jubjub WitnessPatch Tape
open Zcash.Primitives.Pedersen (pointSpec)
open Zcash.Primitives.Pedersen.Protocol (noteBits segmentMeaning)

private theorem spend_note_out {artifact : Artifact.Validated .spend} (hc : checkCommon artifact = true) :
    let site := HashRegions.noteSite .spend
    site.compiled.out.x = site.out.x ∧ site.compiled.out.y = site.out.y := by
  have hs := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
  exact hashSite_out _ _ (List.all_eq_true.mp hs _ (by simp [HashRegions.captureSites]))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem spend_hash_end : (HashRegions.noteSite .spend).compiled.next = 31605 := by decide

private theorem repr_read {s : Tape} {site : System.Strict.ReprSite} {p : Point}
    (r : ReprAt s site (HashRegions.reprWires site) p) (e : site.point.read s.get = p) :
    HashRegions.ReadsRepresentation site s.get := by
  unfold HashRegions.ReadsRepresentation
  rw [e]
  exact r.repr

structure SpendNoteReady (s t : Tape) (i : SpendInputs) (w : SpendWitness) : Prop where
  next : t.next = 32613
  primary : t.publicInputs = SaplingCircuitKind.spend.primary i
  extension : s.Extends t
  rows : t.Checked ([(HashRegions.noteSite .spend).fragment] ++ noteTail spendNoteRegion)
  commitment : spendLayout.oldCommitment.read t.get = w.oldCommitment
  commitment_x : Before t.next spendLayout.oldCommitment.x
  commitment_y : Before t.next spendLayout.oldCommitment.y
  randomness : WordAt t spendLayout.noteRandomness (BitVec.ofFin w.noteRandomness)

attribute [local irreducible] WitnessFixed.fixedValues fixedRows
  WitnessInputs.wordValues WitnessEdwards.addFromPorts WitnessVariable.values
  HashRegions.Site.witnessValues System.Strict.ReprSite.witnessValues System.Strict.ReprSite.compile

set_option maxRecDepth 8192 in
set_option maxHeartbeats 700000 in
theorem spendNoteLane_complete (artifact : Artifact.Validated .spend) (s : Tape) (i : SpendInputs) (w : SpendWitness)
    (hc : checkCommon artifact = true) (next : s.next = 30623)
    (primary : s.publicInputs = SaplingCircuitKind.spend.primary i)
    (hval : WordAt s spendLayout.value w.value.toBitVec)
    (hgd : spendLayout.diversifiedBase.read s.get = w.diversifiedBase)
    (hpk : spendLayout.transmissionKey.read s.get = w.transmissionKey)
    (gdRepr : ReprAt s (HashRegions.noteBaseSite .spend)
      (HashRegions.reprWires (HashRegions.noteBaseSite .spend)) w.diversifiedBase)
    (pkRepr : ReprAt s HashRegions.spendRecipientSite (HashRegions.reprWires HashRegions.spendRecipientSite)
      w.transmissionKey)
    (hcm : w.oldCommitment = Concrete.primitives.noteCommit w.noteRandomness
      w.diversifiedBase.representation w.transmissionKey.representation w.value) :
    SpendNoteReady s (spendNoteLane s w) i w := by
  let hash := HashRegions.noteSite .spend
  let s1 := s.pedersen hash
  let s2 := s1.noteRandomization spendNoteRegion w.noteRandomness
  change SpendNoteReady s s2 i w
  have one0 := one_of_primary primary
  have e01 : s.Extends s1 := pedersen_extends ..
  have e12 : s1.Extends s2 := noteRandomization_extends ..
  have one1 := (e01.get_eq one trivial).trans one0
  have hBits : BitsAt s hash.wires := (hval.bits.append gdRepr.bits).append pkRepr.bits
  have hm := HashRegions.noteMessage_bits .spend s.get (repr_read gdRepr hgd) (fun _ => repr_read pkRepr hpk)
  have hMsg : HashRegions.noteMessage .spend s.get = noteBits w.diversifiedBase.representation w.transmissionKey.representation w.value := by
    change noteBits (spendLayout.diversifiedBase.read s.get).representation
      (spendLayout.transmissionKey.read s.get).representation
      (UInt64.ofBitVec (readWord s.get spendLayout.value)) = _
    rw [hgd, hpk, hval.read]
  obtain ⟨hRows, content⟩ := pedersen_complete s hash (HashRegions.noteMessage .spend s.get) one0 next
    (by decide) (by decide) hBits (spend_note_out hc) hm
  rw [hMsg] at content
  have n1 : s1.next = noteRandomizationStart .spend := (pedersen_next s hash next).trans spend_hash_end
  obtain ⟨n2, cmRows, rcm, cmPort⟩ := noteRandomization_complete .spend s1 w.noteRandomness _ one1 n1 content
  have hp2 := (noteRandomization_primary s1 spendNoteRegion w.noteRandomness).trans
    ((pedersen_primary s hash).trans primary)
  have cm : spendLayout.oldCommitment.read s2.get = w.oldCommitment :=
    cmPort.reads.point.trans ((notePoint_semantics ..).trans hcm.symm)
  have cmRows' : s2.Checked (noteTail spendNoteRegion) := cmRows
  exact ⟨n2,hp2,e01.trans e12,(hRows.extend e12).append cmRows',cm,cmPort.x,cmPort.y,rcm⟩

end Zcash.Pools.Sapling.Circuit.WitnessConstruction
