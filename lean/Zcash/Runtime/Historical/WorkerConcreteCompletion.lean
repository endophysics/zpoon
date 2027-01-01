module

public import Zcash.Runtime.Historical.WorkerHashLaws
public import Zcash.Validation.Historical.ConcreteBlakeProofs
import all Zcash.Runtime.Historical.WorkerAuthorization
import all Zcash.Runtime.Historical.BranchRuntime
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerPreparation

open WorkerAuthorization BranchStagedIO
open Zcash.Chain.Historical.Branch Zcash.Validation.Historical Zcash.Primitives

private theorem transport_refused {why : Failure} {out : α} : ¬ Returns (throw why : Transport α) out := by
  rintro ⟨_, _, h⟩
  cases h

private theorem core_lowBlake {p job blake scope rows calls}
    (ran : Returns (authorizeCore p job blake scope rows) calls)
    (req : List Blake2b256.Batch.Request) (low : (req.head?.bind (·.signingRequest)).getD 0 < 4) :
    calls.val.blake req = blake req := by
  unfold authorizeCore at ran
  obtain ⟨_, _, ran⟩ := transport_bind ran
  obtain ⟨note, _, ran⟩ := transport_bind ran
  cases note with
  | error => exact (transport_refused ran).elim
  | ok noteJob =>
    obtain ⟨sapling, _, ran⟩ := transport_bind ran
    cases sapling with
    | error => exact (transport_refused ran).elim
    | ok saplingJob =>
      dsimp only at ran
      split at ran
      · obtain ⟨_, _, ran⟩ := transport_bind ran
        cases challenge : p.scriptChallenge with
        | none =>
          simp only [challenge] at ran
          obtain ⟨_, _, ran⟩ := transport_bind ran
          split at ran
          · obtain ⟨_, refused, _⟩ := transport_bind ran
            exact (transport_refused refused).elim
          · obtain ⟨_, _, ran⟩ := transport_bind ran
            cases pure_returns ran
            simp [authorizeExchanges, ScriptTrace.Capture.exchange, low]
        | some challenge =>
          simp only [challenge] at ran
          obtain ⟨_, _, ran⟩ := transport_bind ran
          obtain ⟨_, _, ran⟩ := transport_bind ran
          obtain ⟨_, _, ran⟩ := transport_bind ran
          split at ran
          · obtain ⟨_, refused, _⟩ := transport_bind ran
            exact (transport_refused refused).elim
          · obtain ⟨_, _, ran⟩ := transport_bind ran
            cases pure_returns ran
            simp [authorizeExchanges, ScriptTrace.Capture.exchange, low]
      · obtain ⟨_, refused, _⟩ := transport_bind ran
        exact (transport_refused refused).elim

private theorem issued_lowBlake {p b scope rows calls}
    (issued : Returned (backend p) b) (ran : Returns (b.authorize scope rows) calls)
    (req : List Blake2b256.Batch.Request) (low : (req.head?.bind (·.signingRequest)).getD 0 < 4) :
    calls.blake req = b.blake req := by
  obtain ⟨base, rfl, core⟩ := backend_core issued
  have eq {input output} (ran : Returns (base.authorize scope input) output) :
      output.blake req = base.blake req := by
    rw [core] at ran
    obtain ⟨actual, entered, done⟩ := transport_bind ran
    cases pure_returns done
    exact core_lowBlake entered req low
  cases route : p.proofRoute.enabled with
  | false =>
    have ran' : Returns (base.authorize scope rows) calls := by
      simpa [withSproutGroth16, route] using ran
    simpa [withSproutGroth16, route] using eq ran'
  | true =>
    obtain ⟨_, _, _, entered, rfl⟩ := withSproutGroth16_returned route ran
    unfold sealSproutProofSchedule
    split <;> simpa only [withSproutGroth16, route, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using eq entered

private theorem woven_returned {p : Providers} {base scope rows final}
    (enabled : p.state.enabled = true)
    (ran : Returns ((withState p.state p.receiptMode base).authorize scope rows) final) :
    ∃ calls internal, Returns (base.authorize scope rows) calls ∧
      final = stateExchanges p.state calls internal := by
  simp only [withState, enabled, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
  obtain ⟨_, _, ran⟩ := transport_bind ran
  obtain ⟨calls, issued, ran⟩ := transport_bind ran
  obtain ⟨packet, _, ran⟩ := transport_bind ran
  exact ⟨calls, packet.receipts, issued, (pure_returns ran).symm⟩

/-- The selected state owner replaces the three tree/history exchanges with
local producers and owns Script signing batches. Its remaining BLAKE calls
reach the same local digest function issued for preparation. The laws concern
actual successful replies, not host provisioning. -/
theorem configuredCompletionReplies {p providers b equihash replay scope rows calls}
    (hashes : LocalDigests p b)
    (blake : p.blake = Blake2b256.hash)
    (sinsemilla : p.sinsemilla = Sinsemilla.tree)
    (pedersen : p.pedersen = Pedersen.Protocol.tree)
    (trees : providers.state.trees = true) (verdicts : providers.state.verdicts = true)
    (issued : Returned (backend providers) b)
    (ran : Returns ((configured providers equihash replay b).authorize scope rows) calls) :
    BlakeReplies p.blake calls.blake ∧ HistoryReplies p.blake calls.history ∧
      NoteReplies p.sinsemilla calls.note ∧ SaplingReplies p.pedersen calls.sapling := by
  have enabled : providers.state.enabled = true := by simp [LocalState.Mode.enabled, trees]
  rw [configuredCall] at ran
  obtain ⟨original, internal, authorized, rfl⟩ := woven_returned enabled (selectedState_returned ran)
  simp only [verdicts, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at authorized
  simp only [stateExchanges, trees, verdicts, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro req reply digests returned checked
    unfold localScriptBlake at returned
    split at returned
    · have h : ConcreteBlake.exchange req = reply := pure_returns returned
      simpa only [blake, ← h, show Blake2b256.Batch.ideal Blake2b256.hash req = ConcreteBlake.exchange req from rfl]
        using checked
    · rename_i high
      rw [issued_lowBlake issued authorized req (Nat.lt_of_not_ge high)] at returned
      exact hashes.replies.2 req reply digests returned checked
  · intro call req reply returned
    have h := pure_returns returned
    simpa only [blake, historyExchange, ConcreteBlake.historyExchange, show
      Blake2b256.Batch.ideal Blake2b256.hash [req] = ConcreteBlake.exchange [req] from rfl] using h
  · intro req replies _ returned _ reply member echoed
    rw [sinsemilla]
    exact ConcreteSinsemilla.truthful req replies (pure_returns returned) reply member echoed
  · intro req replies _ returned _ reply member echoed
    rw [pedersen]
    exact ConcretePedersen.truthful req replies (pure_returns returned) reply member echoed

end Zcash.Runtime.Historical.BranchProbe.WorkerPreparation
