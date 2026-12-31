module

public import Zcash.Runtime.NU8HistoricalPrefixCapacity
public import Zcash.Runtime.NU8HistoricalAttemptCapacity
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8Capacity

open Zcash.Experimental.NU8
open Zcash.Runtime.NU8Prefix

abbrev HistoricalAttemptPrefixSupply (m : Acceptance.Meaning) (live : Nat → World → Prop) :
    HistoricalPrefixSupply :=
  fun p use actions c x s =>
    HistoricalAttemptService m p use actions c x s (live (c.generation + 1)) (fun _ => True)

/-- The selected historical producer discharges delivery for the concrete
receipt schedule, without asking the file contract to assume check success. -/
theorem historical_attempt_prefix_delivery (m : Acceptance.Meaning) (live : Nat → World → Prop) :
    HistoricalPrefixDelivery m historicalReceiptMode live (HistoricalAttemptPrefixSupply m live) := by
  intro p limit use actions c x s service budget hs
  exact (historical_attempt_complete service budget hs).weaken (fun _ _ ⟨ht,ok,eq,_,step⟩ =>
    ⟨ht,ok,eq,step⟩)

/-- The ordinary startup worker reaches its original historical cut using the
selected historical producer and the real file/cleanup actions. -/
theorem replayTo_historical_complete {m input legacyH600 cut supervision localSinsemilla localPedersen
    script localSapling actions sprout lines s} {live : World → Prop}
    {positioned : IO.FS.Handle → Nat → World → Prop} {finished : World → Prop}
    {initialized : ReplaySetup → Prop}
    (start : At (prepareReplay input legacyH600 cut supervision localPedersen script localSapling sprout) s
      (fun setup t => live t ∧ setup.initial.height = 0 ∧ setup.initial.profile = setup.deployment ∧
        initialized setup))
    (openFile : ∀ setup t, initialized setup → live t →
      At (IO.FS.Handle.mk input.advance .read) t (fun file u => live u ∧ positioned file 0 u))
    (setupMode : ∀ file t, live t → positioned file 0 t →
      At (historicalUse localSinsemilla localPedersen) t (fun _ u => positioned file 0 u))
    (files : ∀ setup file use t u v, initialized setup →
      IO.FS.Handle.mk input.advance .read t = .ok file u →
      historicalUse localSinsemilla localPedersen u = .ok use v → positioned file 0 v →
      HistoricalPrefixFile m historicalReceiptMode setup file use actions lines
        (positioned file) (HistoricalAttemptPrefixSupply m (positioned file)))
    (cleanup : ∀ setup file t, initialized setup → positioned file setup.last t →
      At (stopReplay setup.providers supervision) t (fun _ u => finished u)) :
    At (replayTo input legacyH600 cut supervision localSinsemilla localPedersen script localSapling actions sprout) s
      (fun r t => finished t ∧ ∃ setup, initialized setup ∧
        HistoricalReplay m (historicalReceiptMode setup.providers actions) setup lines r) :=
  replayTo_complete start openFile setupMode files (fun file => historical_attempt_prefix_delivery m (positioned file)) cleanup

end Zcash.Runtime.NU8Capacity
