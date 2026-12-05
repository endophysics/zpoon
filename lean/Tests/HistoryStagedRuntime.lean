import Zcash.Validation.Historical.HistoryStaged

namespace Tests.HistoryStagedRuntime

open Zcash.Commitments.History (Epoch HashCall Plan)
open Zcash.Primitives.Blake2b256 (Digest)
open Zcash.Primitives.Blake2b256.Batch (Reply Request Stage)
open Zcash.Validation.Historical.HistoryStaged

private def bytes (width : Nat) (value : UInt8) : ByteArray :=
  ⟨Array.replicate width value⟩

private def epoch : Epoch := ⟨.v2, 0x5437f330⟩

private def carry : HashCall := ⟨epoch, .carry, 4, 2, bytes 424 0xaa⟩

private def stagedPlan : Plan Digest := .hash carry fun digest =>
  Plan.request ⟨epoch, .root, 0, 6, digest.val ++ bytes 180 0xbb⟩

private def runControl (fault : Request → Except Error (List Reply))
    (plan : Plan Digest := stagedPlan) (phase : Phase := .next) (job : Nat := 7) :
    Except Error Digest × List Request :=
  (run (m := StateM (List Request)) (fun _ request => do
    modify (request :: ·)
    pure (if request.stage = .historyCarry then fault request else .ok [⟨request, bytes 32 0x22⟩]))
    job phase plan).run []

private def replyWith (changed : Request → Request) (request : Request) : Except Error (List Reply) :=
  .ok [⟨changed request, bytes 32 0x11⟩]

private def checkNoContinuation (name : String) (fault : Request → Except Error (List Reply))
    (expected : Error) : IO Unit := do
  match runControl fault with
  | (.error found, [first]) =>
    unless found == expected && first.stage == .historyCarry do
      throw (IO.userError s!"{name} had the wrong failure disposition")
  | _ => throw (IO.userError s!"{name} got past the first round")

#eval do
  let (result, observed) := runControl (replyWith id)
  match result, observed with
  | .ok root, [final, first] =>
    unless first.job == 7 && first.occurrence == 1 && first.stage == Stage.historyCarry &&
        first.index == 17_179_869_186 && first.signingRequest == none && first.version == none &&
        final.stage == Stage.historyRoot && final.index == 6 && final.personalization == epoch.personalization &&
        final.input == bytes 32 0x11 ++ bytes 180 0xbb && root.val == bytes 32 0x22 do
      throw (IO.userError "healthy digest did not feed the exact dependent request")
    let trace : List (List Reply) := [[⟨first, bytes 32 0x11⟩], [⟨final, bytes 32 0x22⟩]]
    match replay 7 .next stagedPlan (trace ++ [[Reply.mk final (bytes 32 0x22)]]) with
    | .error (.reply .wrongCardinality) => pure ()
    | _ => throw (IO.userError "replay accepted an unconsumed reply round")
  | _, _ => throw (IO.userError "healthy carry/root schedule did not complete")
  checkNoContinuation "missing reply" (fun _ => .ok []) (.reply .wrongCardinality)
  checkNoContinuation "extra reply" (fun request => .ok (List.replicate 2 ⟨request, bytes 32 0x11⟩)) (.reply .wrongCardinality)
  checkNoContinuation "digest width" (fun request => .ok [⟨request, bytes 31 0x11⟩]) (.reply .digestWidth)
  checkNoContinuation "transport failure" (fun _ => .error .transportFailure) .transportFailure
  checkNoContinuation "foreign job" (replyWith fun request => { request with job := 6 }) (.reply .requestMismatch)
  checkNoContinuation "wrong phase" (replyWith fun request => { request with occurrence := 0 }) (.reply .requestMismatch)
  checkNoContinuation "wrong role" (replyWith fun request => { request with stage := .historyBag }) (.reply .requestMismatch)
  checkNoContinuation "wrong range" (replyWith fun request => { request with index := request.index + 1 }) (.reply .requestMismatch)
  checkNoContinuation "wrong branch" (replyWith fun request => { request with personalization := (⟨.v2, 0xc8e71055⟩ : Epoch).personalization }) (.reply .requestMismatch)
  checkNoContinuation "wrong bytes" (replyWith fun request => { request with input := bytes 424 0xab }) (.reply .requestMismatch)
  checkNoContinuation "foreign signing ordinal" (replyWith fun request => { request with signingRequest := some 0 }) (.reply .requestMismatch)
  checkNoContinuation "foreign digest version" (replyWith fun request => { request with version := some 6 }) (.reply .requestMismatch)
  let badRange := Plan.request { carry with start := 2 ^ 32 - 1 }
  let badWidth := Plan.request { carry with message := bytes 423 0xaa }
  for (plan, phase, job) in [(badRange, Phase.next, 7), (badWidth, Phase.next, 7),
                            (stagedPlan, Phase.parent, 7), (stagedPlan, Phase.next, 2 ^ 64)] do
    match runControl (replyWith id) plan phase job with
    | (.error .requestLimit, []) => pure ()
    | _ => throw (IO.userError "an out-of-domain request reached the provider")
  let (budget, calls) := (runLoop (m := StateM Nat) (fun _ request => do
    modify (· + 1)
    pure (.ok [⟨request, bytes 32 1⟩])) 7 .next 1 stagedPlan).run 0
  match budget, calls with
  | .error .roundLimit, 1 => pure ()
  | _, _ => throw (IO.userError "an exhausted round budget did not stop the dependent request")

end Tests.HistoryStagedRuntime
