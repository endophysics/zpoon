import Zcash.Validator.Historical.Proofs

namespace Downstream.HistoricalValidator

open Zcash.Validator.Historical

/-- The caller supplies only the deployment policy and original bytes. A
publication can report an installed decision even if output was interrupted. -/
private def advance (h : Handle) (raw : ByteArray) (receivedAt : Nat) : ExceptT Error IO Publication := do
  let parent ← ExceptT.mk (current h)
  let occurrence ← ExceptT.mk (receive h parent ⟨raw, receivedAt⟩)
  let _ ← ExceptT.mk (validate h occurrence)
  let choice ← ExceptT.mk (nominate h)
  ExceptT.mk (install h choice)

def fromGenesis (config : Config) (genesis raw : ByteArray) (receivedAt : Nat) : IO (Except Error Publication) := do
  match ← openGenesis config genesis with
  | .error e => return .error e
  | .ok h =>
    try (advance h raw receivedAt).run
    finally discard (close h)

open Zcash.Validator.Historical.Proofs

/-- The successor is prescribed by the source relation. The only other
inputs locate the occurrence and provide the reached host resources. -/
theorem retain {sdk parent input child} (edge : Valid sdk parent input child)
    (site : Pending sdk parent input) (host : CheckHost site) : RetainedOriginal site host child :=
  validate_complete edge site host

/-- Obtain a selected publication without supplying a successful check,
replay, winner, or installed book. -/
theorem replace {sdk root} (contest : Contest sdk root) (host : PublishHost contest) :
    InstalledWinner contest host :=
  install_complete contest host

/-- A non-vacuous original proof occurrence. The very same selected key
checks its bytes on the production route and satisfies the historical law. -/
theorem retainedSprout {sdk parent input child} (edge : Valid sdk parent input child)
    (original : HasOriginalPhgr parent input) (site : Pending sdk parent input) (host : CheckHost site) :
    RetainedOriginal site host child ∧ CheckedOriginalPhgr site :=
  validate_phgr edge original site host

end Downstream.HistoricalValidator
