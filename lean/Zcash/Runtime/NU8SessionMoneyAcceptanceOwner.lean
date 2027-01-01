module

public import Zcash.Runtime.NU8SessionMoneyAcceptance
public import Zcash.Runtime.NU8AcceptanceSessionCharges

public section

namespace Zcash.Runtime.NU8AcceptanceSession

open Zcash.Experimental.NU8 Acceptance Monetary
open Parallel.SpendBatch (OwnedSession)
open NU8BatchPublication NU8BatchOwner
open Zcash.Runtime.NU8AttemptCapacity (observedWorker)
open Zcash.Runtime.NU8Capacity.AcceptanceWorker (InstallCell)
open Zcash.Runtime.NU8Capacity.Selection (SessionDebits sessionDebits)

/-- The measured acceptance endpoint exports one retrospective accounting:
open the installed suffix and close the chronology of all real charges,
including private attempts the same command declined to install. -/
theorem RecordedSession.settledMoney {cfg judge first origin returned exit m p past initial authority historic recent live}
    {choice : OpeningChoices p} {d : Deployment} {owner : OwnedSession cap} {path : owner.Coordinates}
    (record : RecordedSession cfg judge first origin returned exit)
    (effects : OwnerEffects cfg d) (closed : Closed d path) (later : OwnerContinues d exit d.last)
    (start : RetainedOpenings m p past initial choice authority
      (historic := historic) first.installed.1.active recent live)
    (reader : ∀ {cell before after s t} (frame : RecordedTurn cfg judge cell before after s t),
      AcceptanceReader m (observedWorker cfg.providers cfg.action before.installed.1.session frame.attempts cfg.execution))
    (law : ∀ {cell before after s t} (frame : RecordedTurn cfg judge cell before after s t),
      AcceptanceTurnMoneyLaws (past := past) (initial := initial) (authority := authority)
        choice historic frame.turn (reader frame)) :
    ∃ (cs : List Charge) (cell : InstallCell) (last : Cursor) (u v : NU8Capacity.World)
      (recorded : RecordedPrefix cfg judge cell first u last v),
      PrefixCharges d recorded cs ∧ SessionDebits d origin exit cs path ∧ returned = last.installed.1 ∧
      ∃ opened inventory, Nonempty (RetainedOpenings m p past initial choice authority
        (historic := historic) returned.active opened inventory) := by
  obtain ⟨cs,cell,last,u,v,recorded,projected,paid,same⟩ := record.accounted effects
  refine ⟨cs,cell,last,u,v,recorded,projected,sessionDebits paid closed later,same,?_⟩
  rw [same]
  exact recorded.money start reader law

end Zcash.Runtime.NU8AcceptanceSession
