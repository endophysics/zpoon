module

public import Zcash.Runtime.NU8HistoricalPrefixCapacity
public import Zcash.Runtime.NU8HistoricalAttemptCapacity
public import Zcash.Validation.Historical.StateInvariant
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8Capacity

open Zcash.Experimental.NU8 Zcash.Primitives Zcash.Validation.Historical
open Zcash.Chain.Historical Zcash.Runtime.Historical Zcash.Runtime.NU8Prefix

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

/-- The service admitted on the original next line supplies a preparation
whose entire transaction-hash ranges are vacant at the actual parent.
Together with `HistoricalPrefixReached.excludes_coin`, this excludes any
substitute that adds one of those coins, regardless of its source annotation. -/
theorem HistoricalPrefixFile.admitted_vacancy {m setup file use actions lines live start c s t}
    (files : HistoricalPrefixFile setup file use actions lines live (HistoricalAttemptPrefixSupply m live) start)
    (reached : HistoricalPrefixReached setup file use actions lines start c s)
    (room : c.generation < setup.last) (before : live c.generation s)
    (after : live (c.generation + 1) t)
    (read : file.getLine s = .ok (lines (c.generation + 1)) t) :
    ∃ x scope, decodeAdvance (c.generation + 1) c.generation (lines (c.generation + 1))
      setup.providers.joinSplitSignatures = .ok x ∧
      MixedBlockValidation.prepare m.sha Blake2b256.Model.hash c.active.state
        ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt = .ok scope ∧
      SourceVacantTransactions c.active.state.utxos scope.commitments.projection.block.transactions := by
  obtain ⟨x,decoded,service⟩ := files.admit c s t reached room before after read
  obtain ⟨backend,w,ran,hw⟩ := (service.backend after).run (historicalProofMode actions)
  obtain ⟨scope,prepared,_⟩ := service.prepare backend w ran hw
  exact ⟨x,scope,decoded,prepared.source,prepareBlock_success_vacant _ _ _ _
    (MixedBlockValidation.prepare_success_preparation _ _ _ _ _ _ prepared.source)⟩

/-- Apply the selected services to a file whose already-open session starts
at this world. No file or provider is picked again during the range loop. -/
theorem replayFile_historical_complete {m setup file use actions lines live s}
    (height : setup.initial.height = 0) (profile : setup.initial.profile = setup.deployment)
    (files : HistoricalPrefixFile setup file use actions lines live (HistoricalAttemptPrefixSupply m live) s)
    (start : live 0 s) :
    At (replayFile setup file use actions) s (fun r t => live setup.last t ∧
      HistoricalReplay m (historicalReceiptMode setup.providers actions) setup lines r) :=
  replayFile_complete height profile files (historical_attempt_prefix_delivery m live) start

/-- The ordinary startup worker reaches its original historical cut using the
selected historical producer and the real file/cleanup actions. -/
theorem replayTo_historical_complete {m input legacyH600 cut supervision localSinsemilla localPedersen
    script localSapling actions sprout signatures lines s} {live : World → Prop}
    {positioned : IO.FS.Handle → Nat → World → Prop} {finished : World → Prop}
    {initialized : ReplaySetup → Prop}
    (start : At (prepareReplay input legacyH600 cut supervision localPedersen script localSapling sprout signatures) s
      (fun setup t => live t ∧ setup.initial.height = 0 ∧ setup.initial.profile = setup.deployment ∧
        initialized setup))
    (openFile : ∀ setup t, initialized setup → live t →
      At (IO.FS.Handle.mk input.advance .read) t (fun file u => live u ∧ positioned file 0 u))
    (setupMode : ∀ file t, live t → positioned file 0 t →
      At (historicalUse localSinsemilla localPedersen) t (fun _ u => positioned file 0 u))
    (files : ∀ setup file use t u v, initialized setup →
      IO.FS.Handle.mk input.advance .read t = .ok file u →
      historicalUse localSinsemilla localPedersen u = .ok use v → positioned file 0 v →
      HistoricalPrefixFile setup file use actions lines
        (positioned file) (HistoricalAttemptPrefixSupply m (positioned file)) v)
    (cleanup : ∀ setup file t, initialized setup → positioned file setup.last t →
      At (stopReplay setup.providers supervision) t (fun _ u => finished u)) :
    At (replayTo input legacyH600 cut supervision localSinsemilla localPedersen script localSapling actions sprout
      signatures) s
      (fun r t => finished t ∧ ∃ setup, initialized setup ∧
        HistoricalReplay m (historicalReceiptMode setup.providers actions) setup lines r) :=
  replayTo_complete start openFile setupMode files (fun file => historical_attempt_prefix_delivery m (positioned file)) cleanup

end Zcash.Runtime.NU8Capacity
