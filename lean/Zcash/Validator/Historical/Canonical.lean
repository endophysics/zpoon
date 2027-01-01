import Zcash.Validator.Historical.Session
import Zcash.Runtime.Historical.CanonicalKeys

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical
open WorkerReplay WorkerPublication

/-- Real local genesis opening at the selected artifact pins. The caller still
supplies the original bytes, genesis meaning and primitive reference services. -/
theorem openGenesis_canonical {memory : Memory} {sdk cfg raw s}
    (source : Opening sdk cfg.profile raw) (execution : cfg.execution = .local sdk)
    (refs : StartHost) (physical : refs.live 9 s)
    (allocation : ∀ p root t, RawLocalOpening.Opened refs RawLocalOpening.canonicalKeys sdk cfg.profile raw p root t → ReadyToOpen memory cfg p root t) :
    At (openGenesis cfg raw) s (fun out t => ∃ h i root,
      out = .ok h ∧ i.state = root ∧ i.rank = 0 ∧ i.generation = 0 ∧
      LocalHeader.GenesisSource cfg.profile raw root ∧ GenesisDerived cfg.profile root ∧
      Selection.findTip i.book 0 = some ⟨0,⟨root,[]⟩⟩ ∧ (∀ input, i.fresh 0 input) ∧
      i.sink = cfg.sink ∧ LiveAt memory sdk root h i t) :=
  openGenesis_complete source execution RawLocalOpening.canonicalKeys refs physical allocation

namespace Session

/-- The initial step of a mixed session does not require the caller to
reconstruct immutable key material. -/
theorem Supply.openGenesis_canonical {memory : Memory} {sdk cfg raw s}
    (source : Opening sdk cfg.profile raw)
    (execution : cfg.execution = .local sdk)
    (refs : StartHost)
    (physical : refs.live 9 s)
    (allocation : ∀ p root t, RawLocalOpening.Opened refs RawLocalOpening.canonicalKeys sdk cfg.profile raw p root t → ReadyToOpen memory cfg p root t) :
    Supply memory sdk s .start (openGenesis cfg raw)
      (fun out next _ => ∃ h i root,
        out = .ok h ∧ i.state = root ∧ i.rank = 0 ∧ i.generation = 0 ∧
        LocalHeader.GenesisSource cfg.profile raw root ∧ GenesisDerived cfg.profile root ∧
        Selection.findTip i.book 0 = some ⟨0,⟨root,[]⟩⟩ ∧
        (∀ input, i.fresh 0 input) ∧ i.sink = cfg.sink ∧
        next = .live root h i ∧ RankCoordinates i) :=
  .openGenesis_complete source execution RawLocalOpening.canonicalKeys refs physical allocation

end Session
end Zcash.Validator.Historical.Proofs
