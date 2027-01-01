import Zcash.Runtime.NU8SelectionSessionStartup
import Zcash.Runtime.NU8SelectionSessionQuota
import Zcash.Runtime.NU8SourceOpening

namespace Zcash.Runtime.NU8Capacity.Selection

/-- Dedicated local startup obtains its keys and original historical replay
from the selected raw deployment. The same concrete primitive interpretation
is used for subsequent mixed commands, including reached original refusals
and stopped private replacements before or after activation. -/
abbrev selector_worker_concrete_source_session {startup sdk profileBytes raw overlay height live paths lines residual}
    {s : World}
    (opening : NU8SourceOpening.LocalOpening startup sdk profileBytes raw overlay (some height) live)
    (workers : Option Nat) (frames : Nat) (batch : Option NU8BatchOwner.Options)
    (original : ∀ setup, (opening.worker workers frames batch).Established setup →
      SourceHistorical.OriginalPrefix setup lines sdk opening.keys.sapling opening.keys.phgr opening.keys.groth16)
    (host : NU8SourceOpening.PrefixHost opening
      (opening.originalSource (NU8SourceSupply.concreteMeaning.operations opening.keys.sapling residual) original) paths) :=
  selector_worker_local_source_session (s := s) (opening.worker workers frames batch)
    (host.prefix (NU8SourceSupply.concreteMeaning.operations opening.keys.sapling residual))

/-- The selected concrete startup and its actual live owner feed the same
source prefix induction. Refused work contributes its actual debit slice to
the cumulative ledger without installing its private checked prefix. -/
abbrev selector_worker_concrete_recorded_source_session
    {startup sdk profileBytes raw overlay height live paths lines residual} {s : World}
    (opening : NU8SourceOpening.LocalOpening startup sdk profileBytes raw overlay (some height) live)
    (workers : Option Nat) (frames : Nat) (batch : Option NU8BatchOwner.Options)
    (original : ∀ setup, (opening.worker workers frames batch).Established setup →
      SourceHistorical.OriginalPrefix setup lines sdk opening.keys.sapling opening.keys.phgr opening.keys.groth16)
    (host : NU8SourceOpening.PrefixHost opening
      (opening.originalSource (NU8SourceSupply.concreteMeaning.operations opening.keys.sapling residual) original) paths) :=
  selector_worker_local_recorded_source_session (s := s) (opening.worker workers frames batch)
    (host.prefix (NU8SourceSupply.concreteMeaning.operations opening.keys.sapling residual))

end Zcash.Runtime.NU8Capacity.Selection
