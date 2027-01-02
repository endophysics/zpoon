import Ironwood.Circuits.Action.Shape.Compilation
import Ironwood.Snark.Keygen.CertificateWindowProjectionRunningSum

namespace Zcash.Snark.Keygen

open Halo2 Zcash.Circuits Zcash.Circuits.Action

set_option linter.unusedSimpArgs false

private def replayCall {F α : Type} [FiniteField F]
    (output : RegionIndex → α) (synthesize : Circuit F α) (count : ℕ) : Circuit F α := fun i =>
  (output i, synthesize.operations i, i + count)

@[local congr]
private theorem replayCall_congr {F α : Type} [FiniteField F]
    {program program' : Circuit F α} (output : RegionIndex → α) (count : ℕ)
    (h : program = program') :
    replayCall output program count = replayCall output program' count :=
  congrArg (replayCall output · count) h

private theorem call_eq_replayCall {F : Type} [FiniteField F] {CI Cfg : Type}
    {Input Output : TypeMap} [CircuitType Input] [CircuitType Output]
    (self : FormalCircuit F CI Cfg Input Output) (cfg : Cfg) (input : Var Input F) :
    self.call cfg input =
      replayCall (self.output cfg input) (self.synthesize cfg input) (self.regionCount input) :=
  funext (self.call_eq cfg input)

private theorem regionCall_eq_synthesize {F : Type} [FiniteField F] {CI Cfg : Type}
    {Input Output : TypeMap} [CircuitType Input] [CircuitType Output]
    (self : FormalRegionCircuit F CI Cfg Input Output) (cfg : Cfg) (off : ℕ)
    (input : Var Input F) : self.call cfg off input = self.synthesize cfg off input := by
  funext i
  have hout : self.output cfg off input i = (self.synthesize cfg off input).output i :=
    self.elaborated.output_eq cfg off input i
  rw [FormalRegionCircuit.call_eq, hout]
  rfl

private theorem toFormal_synthesize {F : Type} [FiniteField F] {CI Cfg : Type}
    {Input Output : TypeMap} [CircuitType Input] [CircuitType Output]
    (self : FormalRegionCircuit F CI Cfg Input Output) (name : String)
    (cfg : Cfg) (input : Var Input F) :
    (self.toFormal name).synthesize cfg input = assignRegion name (self.synthesize cfg 0 input) :=
  rfl

private def replayFold {F α β : Type} [FiniteField F]
    (step : ℕ → α → Circuit F β) (toInput : β → α) (init : α) : ℕ → Circuit F α
  | 0 => pure init
  | m + 1 => do
    let acc ← replayFold step toInput init m
    let out ← step m acc
    pure (toInput out)

private theorem foldCall_eq_replay {F : Type} [FiniteField F] {CI Cfg : Type}
    {Input Output : TypeMap} [CircuitType Input] [CircuitType Output]
    (self : ℕ → FormalCircuit F CI Cfg Input Output) (cfg : Cfg)
    (toInput : Var Output F → Var Input F) (init : Var Input F) (n : ℕ) :
    FormalCircuit.foldCall self toInput cfg init n =
      replayFold (fun i input =>
        replayCall ((self i).output cfg input) ((self i).synthesize cfg input)
          ((self i).regionCount input)) toInput init n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [FormalCircuit.foldCall, replayFold, call_eq_replayCall, ih]

open Sinsemilla.Merkle.CalculateRoot in
private theorem merkle_synthesize_replay G Q hQ l₀ d hd wsib wswap cfg input :
    (circuit G Q hQ l₀ d hd wsib wswap).synthesize cfg input = (do
      let acc ← replayFold (fun i input =>
        replayCall ((layerAt G Q hQ l₀ wsib wswap i).output cfg input)
          ((layerAt G Q hQ l₀ wsib wswap i).synthesize cfg input)
          ((layerAt G Q hQ l₀ wsib wswap i).regionCount input)) toInput input d
      pure acc.node) := by
  rw [← foldCall_eq_replay]
  rfl

private def half : Fp :=
  (14474011154664524427946373126085988481681528240970780357977338382174983815169 : ℕ)

private theorem inv_two : (2 : Fp)⁻¹ = half := by
  apply inv_eq_of_mul_eq_one_right
  apply ZMod.val_injective
  decide +kernel

private theorem invTwoPowS_eq (n : ℕ) : LookupRangeCheck.invTwoPowS n = half ^ n := by
  rw [LookupRangeCheck.invTwoPowS, ← inv_pow, inv_two]

local macro "open_replay_calls" "[" lemmas:Lean.Parser.Tactic.simpLemma,* "]" : term => `(by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs =>
    simp (config := { zeta := false }) only
      [call_eq_replayCall, regionCall_eq_synthesize, toFormal_synthesize, invTwoPowS_eq, $lemmas,*])

set_option maxHeartbeats 90000 in
private def shortReplay B cfg input :
    { program // (Ecc.MulFixed.Short.circuit B).synthesize cfg input = program } :=
  open_replay_calls [Ecc.MulFixed.Short.circuit, Ecc.MulFixed.Short.synthesize,
    WindowProjectionRunningSum.shortInnerRegion_eq_replay, Ecc.MulFixed.Short.mswRegion]

private theorem shortReplay_eq B cfg input :
    (Ecc.MulFixed.Short.circuit B).synthesize cfg input = (shortReplay B cfg input).val :=
  (shortReplay B cfg input).property

set_option maxHeartbeats 90000 in
private def fullReplay B cfg input :
    { program // (Ecc.MulFixed.FullWidth.circuit B).synthesize cfg input = program } :=
  open_replay_calls [Ecc.MulFixed.FullWidth.circuit, Ecc.MulFixed.FullWidth.synthesize,
    WindowProjection.innerRegion_eq_replay]

private theorem fullReplay_eq B cfg input :
    (Ecc.MulFixed.FullWidth.circuit B).synthesize cfg input = (fullReplay B cfg input).val :=
  (fullReplay B cfg input).property

set_option maxHeartbeats 90000 in
private def baseReplay B cfg input :
    { program // (Ecc.MulFixed.BaseFieldElem.circuit B).synthesize cfg input = program } :=
  open_replay_calls [Ecc.MulFixed.BaseFieldElem.circuit, Ecc.MulFixed.BaseFieldElem.synthesize,
    Ecc.MulFixed.BaseFieldElem.inner, WindowProjectionRunningSum.baseInnerRegion_eq_replay,
    Ecc.MulFixed.BaseFieldElem.witnessCheck13, LookupRangeCheck.witnessCheck,
    LookupRangeCheck.witnessCheckDecomposed, LookupRangeCheck.witnessShortCheck,
    LookupRangeCheck.shortRangeCheck]

private theorem baseReplay_eq B cfg input :
    (Ecc.MulFixed.BaseFieldElem.circuit B).synthesize cfg input = (baseReplay B cfg input).val :=
  (baseReplay B cfg input).property

set_option maxHeartbeats 90000 in
private def noteReplay G R Q hQ cfg input :
    { program // (NoteCommit.Main.circuit G R Q hQ).synthesize cfg input = program } :=
  open_replay_calls [NoteCommit.Main.circuit, NoteCommit.Main.synth, NoteCommit.Main.synthGates,
    NoteCommit.Main.synthChecks, NoteCommit.Main.synthPieces, NoteCommit.Main.synthDecompositions,
    NoteCommit.Main.synthCanonicity, NoteCommit.Main.synthRhoPsiCanonicity,
    NoteCommit.Main.synthGdPkdValueCanonicity,
    NoteCommit.YCanonicityCheck.circuit, NoteCommit.YCanonicityCheck.synth,
    Sinsemilla.CommitDomain.commit, Sinsemilla.CommitDomain.synthesize,
    Sinsemilla.HashToPoint.hashCircuit, Sinsemilla.HashToPoint.hashMessage,
    Sinsemilla.HashToPoint.hashRegion, Sinsemilla.HashToPoint.hashRegionSynthesize,
    Sinsemilla.Chain.circuit, Sinsemilla.Chain.slot, Sinsemilla.HashPiece.circuit,
    Sinsemilla.HashPiece.circuitBody, Sinsemilla.HashPiece.loop,
    fullReplay_eq, LookupRangeCheck.witnessCheck, LookupRangeCheck.witnessCheckDecomposed,
    LookupRangeCheck.witnessShortCheck, LookupRangeCheck.shortRangeCheck]

private theorem noteReplay_eq G R Q hQ cfg input :
    (NoteCommit.Main.circuit G R Q hQ).synthesize cfg input = (noteReplay G R Q hQ cfg input).val :=
  (noteReplay G R Q hQ cfg input).property

private theorem actionCompilationConfig_eq :
    TopLevelCompilation.config actionFormalCircuit = actionConfig := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 250000 in
private def actionOperationsReplay : { ops : Operations Fp // actionOperations = ops } :=
  open_replay_calls
      [actionOperations, TopLevelCompilation.operations, ↓actionCompilationConfig_eq,
      actionFormalCircuit,
      Circuit.circuit, Circuit.mainPost, Circuit.baseCircuit,
      Circuit.main, CircuitPreNU63.synthesize, Circuit.synthesizeBase, Circuit.synthChecks_eq,
      Circuit.synthNotes_eq, Circuit.synthChecksProgram, Circuit.synthNotesProgram,
      Circuit.synthWitness,
      merkle_synthesize_replay, Sinsemilla.Merkle.CalculateRoot.layerAt,
      Sinsemilla.Merkle.Layer.circuit, Sinsemilla.Merkle.HashLayer.circuit,
      Sinsemilla.Merkle.HashLayer.synthesize, Sinsemilla.Merkle.Gate.circuit, noteReplay_eq,
      Sinsemilla.HashToPoint.hashCircuit, Sinsemilla.HashToPoint.hashMessage,
      Sinsemilla.HashToPoint.hashRegion, Sinsemilla.HashToPoint.hashRegionSynthesize,
      Sinsemilla.Chain.circuit, Sinsemilla.Chain.slot,
      Sinsemilla.HashPiece.circuit, Sinsemilla.HashPiece.circuitBody, Sinsemilla.HashPiece.loop,
      ValueCommit.circuit, SpendAuthority.circuit, DeriveNullifier.circuit,
      DeriveNullifier.synthesize, AddressIntegrity.circuit,
      Ecc.Mul.mul, Ecc.Mul.mainCircuit, Ecc.Mul.synthesize, Ecc.Mul.mainSynthesize,
      Ecc.MulOverflow.circuit, Ecc.MulOverflow.synthesize,
      Ecc.MulComplete.assign_region, Ecc.MulComplete.assignRegionSynthesize,
      Ecc.MulComplete.round, Ecc.MulComplete.roundSynthesize,
      Ecc.MulIncomplete.loop, Ecc.MulIncomplete.loopProgram, Ecc.MulIncomplete.double_and_add,
      shortReplay_eq, fullReplay_eq, baseReplay_eq, LookupRangeCheck.witnessCheck,
      LookupRangeCheck.witnessCheckDecomposed, LookupRangeCheck.witnessShortCheck,
      LookupRangeCheck.shortRangeCheck,
      Poseidon.hash, Poseidon.synthesize, Poseidon.permuteRegion, Poseidon.permuteSynthesize,
      Sinsemilla.CommitDomain.commit, Sinsemilla.CommitDomain.synthesize,
      CommitIvk.Main.circuit, CommitIvk.Main.synth, CommitIvk.Main.synthPieces,
      CommitIvk.Canonicity.circuit, CommitIvk.Canonicity.synth]

/-- The Action synthesis stream with its outer opaque call boundaries opened. -/
def actionReducedOperations : Operations Fp := actionOperationsReplay.val

theorem actionOperations_eq_reduced : actionOperations = actionReducedOperations :=
  actionOperationsReplay.property

end Zcash.Snark.Keygen
