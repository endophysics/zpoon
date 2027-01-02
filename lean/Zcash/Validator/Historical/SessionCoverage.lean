import Zcash.Validator.Historical.SessionAlternatives

namespace Zcash.Validator.Historical.Proofs.Session

open Zcash.Runtime.Historical.BranchProbe.WorkerReplay

/-- The caller supplies command arguments, their capability provenance and
physical service, not a choice of proof branch or a parent interpretation.
The selected effect describes the very result passed to the continuation. -/
theorem command_complete {memory sdk laws owner ledger s α} (command : Command α)
    (owned : Owns memory sdk owner s) (framed : ledger.Holds memory s) (initial : owner.Founded)
    (slot : owner.Elected) (custody : owner.Custody) (host : Environment memory sdk laws s owner ledger command) :
    At command.run s (fun out t => ∃ next after effect,
      FramedSupply memory sdk laws ledger s owner command.run effect ∧ effect out next after t ∧
      Owns memory sdk next t ∧ after.Holds memory t ∧ List.Sublist ledger after ∧
      next.Founded ∧ next.Elected ∧ next.Custody ∧ owner.Preserves next ∧
      command.Issues owner ledger out next after ∧ next.Interpreted) := by
  obtain ⟨_,step,issues⟩ := command_supply command owned framed initial slot custody host
  refine (step.run owned framed).weaken ?_
  rintro _ _ ⟨next,after,result,live,kept,monotone⟩
  have origin := step.founded result initial
  obtain ⟨ranks,preserved⟩ := step.custody custody owned framed result live kept
  exact ⟨next,after,_,step,result,live,kept,monotone,origin,step.elected slot result,
    ranks,preserved,issues _ _ _ _ result,live.interpreted origin⟩

private theorem start_success {memory sdk s α} {act : IO (Except Error α)}
    {effect x next t} (step : Supply memory sdk s .start act effect) (result : effect (.ok x) next t) :
    ∃ (h : Handle), ∃ root i, HEq x h ∧ next = .live root h i ∧ i.state = root ∧ i.rank = 0 ∧ RankCoordinates i := by
  cases step with
  | openGenesis_complete =>
    obtain ⟨h,i,root,eq,state,rank,_,_,_,_,_,_,_,owner,coordinates,_⟩ := result
    cases eq
    exact ⟨_,root,i,HEq.rfl,owner,state,rank,coordinates⟩
  | _ => cases result.1

/-- Starting with no issued capabilities, the handle actually returned is
the working owner, with rank zero. In particular a client may call `current`
on that handle without any new host availability or token premise. -/
theorem FramedSupply.opened {memory sdk laws s} {act : IO (Except Error Handle)}
    {effect h next after t} (step : FramedSupply memory sdk laws [] s .start act effect)
    (result : effect (.ok h) next after t) :
    ∃ root i, next = .live root h i ∧ i.state = root ∧ i.rank = 0 ∧ RankCoordinates i := by
  cases step with
  | probe member => cases member
  | command _ supply =>
    obtain ⟨_,root,i,eq,data⟩ := start_success supply result.1
    exact ⟨root,i,(eq_of_heq eq).symm ▸ data⟩

/-- The empty owner has no assumed ancestry. A successful opening establishes
the genesis certificate and every later bind derives its own interpretation. -/
theorem Program.fromGenesis {memory sdk laws β s program} {post : β → Owner → SpentInventory → World → Prop}
    (ready : Program.Ready memory sdk laws post .start [] s program) :
    At program.runIO s (fun a t => ∃ final ledger, post a final ledger t ∧ final.Founded ∧
      final.Elected ∧ final.Custody ∧ final.Interpreted ∧ Owns memory sdk final t ∧ ledger.Holds memory t ∧
      FramedTrace memory sdk laws .start [] s program.runIO a final ledger t) := by
  refine (Program.run ready True.intro SpentInventory.Holds.empty True.intro True.intro True.intro).weaken ?_
  rintro _ _ ⟨final,ledger,result,origin,slot,ranks,read,live,kept,_,trace⟩
  exact ⟨final,ledger,result,origin,slot,ranks,read,live,kept,trace⟩

end Zcash.Validator.Historical.Proofs.Session
