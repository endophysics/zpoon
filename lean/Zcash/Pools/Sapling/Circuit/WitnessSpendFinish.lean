module

public import Zcash.Pools.Sapling.Circuit.WitnessSpendNote

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessConstruction

open R1CS GadgetRows Statement Statement.Jubjub WitnessPatch Tape
open Zcash.Pools.Sapling.Circuit.System (RowFragment)

private theorem readPoint_extend {s t : Tape} (h : s.Extends t) (w : XY)
    (hx : Before s.next w.x) (hy : Before s.next w.y) : w.read t.get = w.read s.get := by
  simp only [XY.read, h.get_eq w.x hx, h.get_eq w.y hy]

private theorem spendWitness_eq (w : SpendWitness) (σ : Var → Fr)
    (path : (spendWitness σ).path = w.path)
    (gd : spendLayout.diversifiedBase.read σ = w.diversifiedBase)
    (pk : spendLayout.transmissionKey.read σ = w.transmissionKey)
    (cm : spendLayout.oldCommitment.read σ = w.oldCommitment)
    (ak : spendLayout.authorizationKey.read σ = w.authorizationKey)
    (v : readWord σ spendLayout.value = w.value.toBitVec)
    (rcv : readWord σ spendLayout.valueRandomness = BitVec.ofFin w.valueRandomness)
    (rcm : readWord σ spendLayout.noteRandomness = BitVec.ofFin w.noteRandomness)
    (r : readWord σ spendLayout.randomizer = BitVec.ofFin w.randomizer)
    (nsk : readWord σ spendLayout.provingKey = BitVec.ofFin w.provingKey) : spendWitness σ = w := by
  change spendLayout.path σ = w.path at path
  cases w
  simp [spendWitness, SpendLayout.witness, path, gd, pk, cm, ak, v, rcv, rcm, r, nsk]

/-- Glue the generated Spend sections at the actual shared ports. A later
    allocation cannot change the supplied opening, even when a row refers to
    an earlier section. This is the assembly lemma for the public producer,
    not its independent input domain. -/
theorem spend_finish (artifact : Artifact.Validated .spend) (i : SpendInputs) (w : SpendWitness)
    (currents : WitnessFill.Currents) {s0 s2 s3 : Tape} (hc : check artifact = true)
    (mid : SpendNoteReady s0 s2 i w) (extension : s2.Extends s3)
    (primary : s3.publicInputs = SaplingCircuitKind.spend.primary i) (next : s3.next = 98638)
    (front : ∃ ak nk gd pk : RowFragment,
      System.Strict.akSite.fragment = some ak ∧ System.Strict.nkSite.fragment = some nk ∧
      (HashRegions.noteBaseSite .spend).fragment = some gd ∧ HashRegions.spendRecipientSite.fragment = some pk ∧
      s0.Checked (spendPrefixRows ak nk gd pk))
    (tail : ∃ rho pack : RowFragment, System.Strict.rhoSite.fragment = some rho ∧
      System.nfPackFragment = some pack ∧ s3.Checked (spendTailRows rho pack))
    (gd : spendLayout.diversifiedBase.read s0.get = w.diversifiedBase)
    (gdBefore : Before s0.next spendLayout.diversifiedBase.x ∧ Before s0.next spendLayout.diversifiedBase.y)
    (pk : spendLayout.transmissionKey.read s0.get = w.transmissionKey)
    (pkBefore : Before s0.next spendLayout.transmissionKey.x ∧ Before s0.next spendLayout.transmissionKey.y)
    (ak : spendLayout.authorizationKey.read s0.get = w.authorizationKey)
    (akBefore : Before s0.next spendLayout.authorizationKey.x ∧ Before s0.next spendLayout.authorizationKey.y)
    (val : WordAt s0 spendLayout.value w.value.toBitVec)
    (rcv : WordAt s0 spendLayout.valueRandomness (BitVec.ofFin w.valueRandomness))
    (r : WordAt s0 spendLayout.randomizer (BitVec.ofFin w.randomizer))
    (nsk : WordAt s0 spendLayout.provingKey (BitVec.ofFin w.provingKey))
    (path : (spendWitness s3.get).path = w.path)
    (reps : spendLayout.merkle.map (·.readCurrent s3.get) = currents) :
    s3.publicInputs = SaplingCircuitKind.spend.primary i ∧ spendWitness s3.get = w ∧
      spendLayout.merkle.map (·.readCurrent s3.get) = currents ∧ Satisfied artifact.system s3 := by
  obtain ⟨akF,nkF,gdF,pkF,akf,nkf,gdf,pkf,pr⟩ := front
  obtain ⟨rhoF,packF,rhof,packf,tr⟩ := tail
  have all := (((pr.extend mid.extension).append mid.rows).extend extension).append tr
  have hsched : spendSchedule = some (spendPrefixRows akF nkF gdF pkF ++ [(HashRegions.noteSite .spend).fragment] ++
      noteTail spendNoteRegion ++ spendTailRows rhoF packF) := by
    simp only [spendSchedule, akf,nkf,gdf,pkf,rhof,packf]
    rfl
  have sat := satisfied_of_schedule hc hsched (fits_checked hc next primary) (by
    simpa only [List.append_assoc] using all.holds)
  refine ⟨primary, ?_, reps, sat⟩
  have e03 := mid.extension.trans extension
  exact spendWitness_eq w s3.get path
    ((readPoint_extend e03 _ gdBefore.1 gdBefore.2).trans gd)
    ((readPoint_extend e03 _ pkBefore.1 pkBefore.2).trans pk)
    ((readPoint_extend extension _ mid.commitment_x mid.commitment_y).trans mid.commitment)
    ((readPoint_extend e03 _ akBefore.1 akBefore.2).trans ak)
    (val.extend e03).read (rcv.extend e03).read
    (mid.randomness.extend extension).read (r.extend e03).read (nsk.extend e03).read

end Zcash.Pools.Sapling.Circuit.WitnessConstruction
