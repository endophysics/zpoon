import Zcash.Pools.Orchard.Statement.Ironwood.Path
import Zcash.Primitives.Ironwood.Wire
import Zcash.Validation.Historical.Ironwood.Observed
import Zcash.Meta.IronwoodAudit

open Zcash.Primitives.Ironwood Zcash.Validation.Historical.Ironwood

/-- The gate certifies successful production of a canonical typed proof
with no leftover bytes. Neither a capture nor a stored verdict is a premise. -/
example {b : Input} (h : Supported b) (ok : b.check h postNu63 = true) :
    ∃ ps, (Zcash.Snark.readProof? (postNu63.shape b.actions.length)).run b.proof.data.toList =
        some (ps, []) ∧ Zcash.Snark.serializeProof ps = b.proof.data.toList :=
  ((Input.check_iff h _).mp ok).canonical

/-- Check the key description and the actual transcript encoding separately. -/
theorem transcriptReadback {s : Replay.Source} {tap : Replay.Boundary}
    (ok : Replay.run s tap = .formalAccept) :
    tap.description = postNu63.description ∧
    Zcash.Snark.hexDecode? tap.vkTranscript =
      some (Zcash.Snark.scalarRepr Zcash.Snark.Fixture.capturedVkTranscriptRepr).toList := by
  obtain ⟨_, _, _, _, key, transcript, _⟩ := Replay.run_sound ok
  exact ⟨key, transcript⟩

run_cmd Zcash.Meta.IronwoodAudit.report #[
  ``Zcash.Primitives.Ironwood.Supported, ``Zcash.Primitives.Ironwood.Input.columns,
  ``Zcash.Primitives.Ironwood.Input.columnAt, ``Zcash.Primitives.Ironwood.Input.widths, ``Zcash.Primitives.Ironwood.exactLength,
  ``Zcash.Validation.Historical.Ironwood.Replay.Boundary.Transcript,
  ``transcriptReadback, ``Zcash.Primitives.Ironwood.Input.check_iff,
  ``Zcash.Validation.Historical.Ironwood.SelectedUse.inputAt_eq, ``Zcash.Validation.Historical.Ironwood.publish_sound,
  ``Zcash.Validation.Historical.Ironwood.formalOfMixedStep, ``Zcash.Validation.Historical.Ironwood.Replay.runInput_sound,
  ``Zcash.Primitives.Ironwood.Input.wireAt, ``Zcash.Primitives.Ironwood.scalar_readback,
  ``Zcash.Validation.Historical.Ironwood.SelectedUse.supported, ``Zcash.Validation.Historical.Ironwood.SelectedUse.rowAt,
  ``Zcash.Validation.Historical.Ironwood.SelectedUse.check_iff, ``Zcash.Validation.Historical.Ironwood.SelectedUse.fromReplay,
  ``Zcash.Validation.Historical.Ironwood.Replay.run_sound, ``Zcash.Primitives.Ironwood.Input.Accepted.canonical,
  ``Zcash.Validation.Historical.Ironwood.Replay.runInput_iff,
  ``Zcash.Validation.Historical.Ironwood.Replay.runInput_iff_local,
  ``Zcash.Snark.deployedAcceptsRawBytes_canonical, ``Zcash.Snark.deployedAccepts_verifierEq,
  ``Zcash.Snark.readCons_eq, ``Zcash.Snark.deriveChallengesForStatement,
  ``Zcash.Snark.halo2Transcript, ``Zcash.Snark.Fixture.vk, ``Zcash.Snark.Fixture.capturedURS,
  ``Zcash.Arithmetic.Msm.evalNat_eq_evalNatFast, ``Zcash.Primitives.Pallas.toField,
  ``Zcash.Pools.Orchard.Statement.ActionRelation] #[
  ``Zcash.Validation.Historical.Ironwood.publish, ``Zcash.Validation.Historical.Ironwood.inputAt,
  ``Zcash.Primitives.Ironwood.Input.check, ``Zcash.Validation.Historical.Ironwood.Replay.run, ``Zcash.Validation.Historical.Ironwood.Replay.runInput, ``Zcash.Snark.readProof?]
