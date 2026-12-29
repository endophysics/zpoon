module

public import Zcash.Pools.Sapling.Circuit.HashRegionsRows
public import Zcash.Pools.Sapling.Circuit.SignedWindows
public import Zcash.Pools.Sapling.Circuit.GadgetWindows
public import Zcash.Pools.Sapling.Circuit.GadgetMul

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.HashRegions

open Statement Statement.Jubjub R1CS GadgetRows
open Zcash.Primitives.Pedersen

private theorem leBits_getD (bits : BitVec width) (k : Nat) :
    (NoteTree.leBits width bits.toNat).getD k false = bits.getLsbD k := by
  by_cases hk : k < width
  · have hb : k < (NoteTree.leBits width bits.toNat).length := by simpa
    rw [← List.getElem_eq_getD false (h := hb)]
    exact List.getElem_ofFn hb
  · have hb : (NoteTree.leBits width bits.toNat).length ≤ k := by
      rw [NoteTree.leBits_length]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hb,
      BitVec.getLsbD_of_ge bits k (by omega)]
    rfl

/-- The SDK LC at every literal index reads the corresponding message bit.
    Beyond the end it reads zero, never a further advice/primary slot. -/
theorem Site.port_eval {width : Nat} (s : Site) (bits : BitVec width) (σ : Var → Fr) (h1 : σ one = 1)
    (hb : ∀ v ∈ s.wires, bit (readBit (σ v)) = σ v)
    (hm : NoteTree.leBits width bits.toNat =
      NoteTree.leBits 6 s.personalization.toNat ++ s.wires.map (readBit ∘ σ)) (k : Nat) :
    ((s.port k).lc 1).eval σ = bit (bits.getLsbD k) := by
  have hports : (s.literals.map fun p => p.read σ) = NoteTree.leBits width bits.toNat := by
    rw [hm, Site.literals, List.map_append, List.map_map, List.map_map]
    simp only [Function.comp_def, Selector.read]
    exact congrArg (· ++ _) (List.map_id _)
  have pick : s.port k = (s.literals[k]?).getD (.constant false) := by simp [Site.port]
  rw [← leBits_getD bits k, ← hports, List.getD_eq_getElem?_getD, List.getElem?_map, pick]
  cases hv : s.literals[k]? with
  | none => simp [Selector.lc, bit]
  | some p =>
    have hp : p ∈ s.literals := List.mem_of_getElem? hv
    have hb' : p.Boolean σ := by
      simp only [Site.literals, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨_, _, rfl⟩ | ⟨v, h, rfl⟩
      · trivial
      · exact hb v h
    simpa only [Option.getD_some, Option.map_some, one_mul] using p.eval σ h1 1 hb'

private theorem segmentLength_pos (width i : Nat) (hi : i < segmentCount width) :
    0 < segmentLength width i := by
  simp only [segmentLength, segmentCount, chunkCount] at *
  omega

private theorem segment_reads (bits : BitVec width) (ports : Nat → SignedWindows.Port)
    (i aux : Nat) (σ : Var → Fr) (hi : i < segmentCount width) (hmax : i < 4)
    (h1 : σ one = 1) (hbits : ∀ k, ((ports k).lc 1).eval σ = bit (bits.getLsbD k))
    (h : Holds σ (compileSegment width ports i aux).rows) :
    Reads σ (compileSegment width ports i aux).out (segment bits i • Protocol.segmentMeaning i) :=
  SignedWindows.compile_segment_reads bits i aux ports σ hmax (segmentLength_pos width i hi) h1
    (fun k _ _ => hbits k) h

private theorem groupSegments_succ (bits : BitVec width) (i : Nat) :
    groupSegments bits Protocol.segmentMeaning (i + 1) =
      segment bits i • Protocol.segmentMeaning i + groupSegments bits Protocol.segmentMeaning i := by
  rw [groupSegments, signedTrace_eq, Nat.add_zero, ← segmentScalar, segmentScalar_eq]

/-- Correctness of every reached accumulator, before reduction to the
    final `pointSpec`. The order here is new segment on the left, prior on
    the right, matching both the SDK's rows and `groupSegments`. -/
theorem compile_reads (bits : BitVec width) (ports : Nat → SignedWindows.Port)
    (aux extra : Nat) (σ : Var → Fr) (hcount : extra < segmentCount width) (hmax : extra < 4)
    (h1 : σ one = 1) (hbits : ∀ k, ((ports k).lc 1).eval σ = bit (bits.getLsbD k))
    (h : Holds σ (compile width ports aux extra).rows) :
    Reads σ (compile width ports aux extra).out (groupSegments bits Protocol.segmentMeaning (extra + 1)) := by
  induction extra with
  | zero =>
    rw [groupSegments_succ, groupSegments, add_zero]
    exact segment_reads bits ports 0 aux σ hcount hmax h1 hbits h
  | succ i ih =>
    let prior := compile width ports aux i
    let next := compileSegment width ports (i + 1) prior.next
    change Holds σ (appendSegment prior next).rows at h
    simp only [appendSegment, holds_append] at h
    have hprior := ih (by omega) (by omega) h.1.1
    have hnext := segment_reads bits ports (i + 1) prior.next σ hcount hmax h1 hbits h.1.2
    rw [groupSegments_succ]
    exact add_reads σ h1 hnext hprior h.2

/-- A selected site's rows imply the full affine point for any matching bit
    ports. `hm` concerns only the preimage bits, not any hash equality. -/
theorem Site.reads {width : Nat} (s : Site) (bits : BitVec width) {system : R1CS.System} {assignment : Assignment}
    (hs : Satisfied system assignment) (hc : s.check system = true)
    (hcount : 0 < segmentCount width) (hmax : segmentCount width ≤ 4)
    (hb : ∀ v ∈ s.wires, bit (readBit (assignment.get v)) = assignment.get v)
    (hm : NoteTree.leBits width bits.toNat =
      NoteTree.leBits 6 s.personalization.toNat ++ s.wires.map (readBit ∘ assignment.get)) :
    Reads assignment.get s.out (pointSpec bits Protocol.segmentMeaning) := by
  have hw : width = s.width := by
    simpa only [Site.width, NoteTree.leBits_length, List.length_append, List.length_map] using
      congrArg List.length hm
  subst width
  have h1 := System.get_one hs
  simp only [Site.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hr := s.fragment.holds system assignment hs hc.2
  have r := compile_reads bits s.port s.firstAux (segmentCount s.width - 1) assignment.get
    (by omega) (by omega) h1 (s.port_eval bits assignment.get h1 hb hm) hr
  have hcount' : segmentCount s.width - 1 + 1 = segmentCount s.width := by omega
  rw [hcount', groupPedersen] at r
  change Reads assignment.get s.compiled.out (pointSpec bits Protocol.segmentMeaning) at r
  unfold Reads at r ⊢
  rw [← hc.1.1, ← hc.1.2]
  exact r

private theorem capture_site_check {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind)
    (hc : checkCapture artifact = true) {s : Site} (hm : s ∈ captureSites kind) :
    s.check artifact.system = true := List.all_eq_true.mp hc _ hm

set_option maxRecDepth 1024 in
private theorem rawRecipientWires : System.auxRun 5575 256 = outputLayout.recipientWord.toList := by
  decide

private theorem raw_recipient_ports (artifact : Artifact.Validated .output) (a : Assignment)
    (hs : Satisfied artifact.system a) (hp : System.checkCapturePorts artifact = true) :
    ∀ v ∈ recipientWires .output, bit (readBit (a.get v)) = a.get v := by
  have hr := System.capture_port_holds artifact a hs hp (fragment := System.boolRun 5580 5575 256)
    (by simp [System.captureFragments])
  intro v hv
  apply (boolean_holds a.get (System.get_one hs) v).mp
  apply hr
  simpa only [System.boolRun, rawRecipientWires, recipientWires] using
    List.mem_map.mpr ⟨v, hv, rfl⟩

/-- All 576 advice bits are Boolean once the corresponding independently
    checked boundary fragments hold. `checkPorts` pairs the strict gadget's
    exact rows with the particular wire list consumed by the hash. -/
theorem note_ports {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind) (a : Assignment)
    (hs : Satisfied artifact.system a) (hp : System.checkCapturePorts artifact = true)
    (hbase : (noteBaseSite kind).checkPorts artifact.system (reprWires (noteBaseSite kind)) = true)
    (hrecipient : kind = .spend →
      spendRecipientSite.checkPorts artifact.system (reprWires spendRecipientSite) = true) :
    ∀ v ∈ noteWires kind, bit (readBit (a.get v)) = a.get v := by
  intro v hv
  simp only [noteWires, List.mem_append] at hv
  rcases hv with (hv | hv) | hv
  · exact boolean_row.mp (System.capture_value_bits artifact a hs hp _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
  · exact (noteBaseSite kind).ports_boolean artifact.system a hs _ hbase v hv
  · cases kind
    · exact spendRecipientSite.ports_boolean artifact.system a hs _ (hrecipient rfl) v hv
    · exact raw_recipient_ports artifact a hs hp v hv

/-- Content hash *before* note-commitment randomness. Output's recipient is
    the raw 256-bit advice; for Spend both point representations are strict. -/
theorem note_reads {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind) (a : Assignment)
    (hs : Satisfied artifact.system a) (hc : checkCapture artifact = true)
    (hb : ∀ v ∈ noteWires kind, bit (readBit (a.get v)) = a.get v)
    (hbase : ReadsRepresentation (noteBaseSite kind) a.get)
    (hrecipient : kind = .spend → ReadsRepresentation spendRecipientSite a.get) :
    Reads a.get (noteSite kind).out (pointSpec (noteMessage kind a.get) Protocol.segmentMeaning) := by
  have hm : noteSite kind ∈ captureSites kind := by cases kind <;> simp [captureSites]
  have rows := capture_site_check artifact hc hm
  apply (noteSite kind).reads (noteMessage kind a.get) hs rows (by decide) (by decide)
  · cases kind <;> exact hb
  · cases kind <;> exact noteMessage_bits _ _ hbase hrecipient

/-- Validate the strict range scans and their use of the exact selected
    advice wires. Raw Output advice does not pass through this scan. -/
def checkNoteRepresentations {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind) : Bool :=
  let check (site : System.Strict.ReprSite) := site.checkPorts artifact.system (reprWires site) && site.checkRange
  check (noteBaseSite kind) && (match kind with
    | .output => true
    | .spend => check spendRecipientSite)

/-- Selected note contents derived solely from satisfied checked row
    fragments, with no external representation or hash assumption. -/
theorem note_reads_checked {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind) (a : Assignment)
    (hs : Satisfied artifact.system a) (hc : checkCapture artifact = true)
    (hp : System.checkCapturePorts artifact = true) (hr : checkNoteRepresentations artifact = true) :
    Reads a.get (noteSite kind).out (pointSpec (noteMessage kind a.get) Protocol.segmentMeaning) := by
  simp only [checkNoteRepresentations, Bool.and_eq_true] at hr
  obtain ⟨⟨hbPorts, hbRange⟩, hk⟩ := hr
  have hpk : kind = .spend →
      spendRecipientSite.checkPorts artifact.system (reprWires spendRecipientSite) = true ∧
        spendRecipientSite.checkRange = true := by
    rintro rfl
    simpa only [Bool.and_eq_true] using hk
  apply note_reads artifact a hs hc (note_ports artifact a hs hp hbPorts (fun h => (hpk h).1))
  · exact (noteBaseSite kind).reprBits_of_checked artifact.system a hs _ hbPorts hbRange
  · intro h
    exact spendRecipientSite.reprBits_of_checked artifact.system a hs _ (hpk h).1 (hpk h).2

/-- The exact Boolean advice for the two non-strict Merkle representatives
    follows from the separately checked path-prefix rows. -/
theorem merkle_ports (artifact : Artifact.Validated .spend) (a : Assignment)
    (hs : Satisfied artifact.system a) (hp : System.checkCapturePorts artifact = true)
    (layer : Fin 32) : ∀ v ∈ merkleWires layer, bit (readBit (a.get v)) = a.get v := by
  let w := System.pathWires layer
  have hr := System.capture_path_rows artifact a hs hp layer
  intro v hv
  change v ∈ w.leftBits ++ w.rightBits at hv
  apply (boolean_holds a.get (System.get_one hs) v).mp
  apply hr
  rcases List.mem_append.mp hv with hl | hright
  · simp [System.PathWires.rows]
    exact Or.inr (Or.inr (Or.inl ⟨_, hl, rfl⟩))
  · simp [System.PathWires.rows]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hright, rfl⟩))))

/-- Every checked Merkle hash returns the full point for the two wire words,
    in conditional left/right order. No canonicalization of either word. -/
theorem merkle_reads (artifact : Artifact.Validated .spend) (a : Assignment)
    (hs : Satisfied artifact.system a) (hc : checkCapture artifact = true)
    (hp : System.checkCapturePorts artifact = true) (layer : Fin 32) :
    Reads a.get (merkleSite layer).out (pointSpec (merkleMessage layer a.get) Protocol.segmentMeaning) := by
  have hm : merkleSite layer ∈ captureSites .spend := by simp [captureSites]
  exact (merkleSite layer).reads (merkleMessage layer a.get) hs (capture_site_check artifact hc hm)
    (by decide) (by decide) (merkle_ports artifact a hs hp layer) (merkleMessage_bits layer a.get)

/-- At each nonterminal level the recovered `u` wire is literally the next
    path gadget's current node. -/
theorem merkle_next (layer : Fin 32) (hn : layer.val + 1 < 32) :
    (merkleSite layer).out.x = (System.pathWires ⟨layer.val + 1, hn⟩).current := by
  change Var.aux (33992 + 1381 * layer.val) = Var.aux (32613 + 1381 * (layer.val + 1) - 2)
  congr 1
  omega

theorem merkle_first_input :
    (System.pathWires ⟨0, by decide⟩).current = spendLayout.oldCommitment.x := rfl

theorem merkle_last_output : (merkleSite ⟨31, by decide⟩).out.x = .aux 76803 := rfl

/-- The actual next-layer node (or final root) is the `u` wire of the hash. -/
theorem merkle_u (artifact : Artifact.Validated .spend) (a : Assignment)
    (hs : Satisfied artifact.system a) (hc : checkCapture artifact = true)
    (hp : System.checkCapturePorts artifact = true) (layer : Fin 32) :
    let loc := spendLayout.merkle[layer]
    ofField (a.get (merkleSite layer).out.x) = Protocol.merkleCRH (31 - layer.val)
      (readWord a.get loc.left).toFin (readWord a.get loc.right).toFin := by
  dsimp only
  rw [Protocol.merkleCRH_refines]
  exact congrArg ofField (merkle_reads artifact a hs hc hp layer).1

end Zcash.Pools.Sapling.Circuit.HashRegions
