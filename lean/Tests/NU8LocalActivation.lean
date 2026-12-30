module

import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.LocalActivation

namespace Tests.NU8LocalActivation

open Zcash.Chain.Historical Zcash.Validation.Historical
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
open Zcash.Pools.Orchard.NoteTree

private def corruptOrchard (path : Branch.Path) : Branch.Path :=
  { path with state := { path.state with orchard := { path.state.orchard with
      current := { path.state.orchard.current with frontier := ⟨#[0x02]⟩ } } } }

/-- The bad tag keeps the same activation route, count, root and ancestry.
The checked embedding, not dispatch, is what excludes this predecessor. -/
example {m keys path} (lane : Selection.route ⟨path, []⟩ = .ok .activation)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen path.state.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla) :
    Selection.route ⟨corruptOrchard path, []⟩ = .ok .activation ∧
      ¬ CheckedLocal (Selection.primitives m) keys (corruptOrchard path) := by
  have sameLane : Selection.route ⟨corruptOrchard path, []⟩ = .ok .activation := lane
  refine ⟨sameLane, ?_⟩
  intro checked
  obtain ⟨_, represented⟩ := checked.fidelity sameLane initialS initialM
  obtain ⟨frontier, format, _⟩ := represented.orchard
  have decoded : Codec.decode ⟨#[0x02]⟩ = .ok frontier := Codec.decode_iff.mpr format
  have bad : Codec.decode ⟨#[0x02]⟩ = .error (.outerTag 2) := rfl
  rw [bad] at decoded
  contradiction

end Tests.NU8LocalActivation
