module

public import Zcash.Runtime.Historical.LocalActionIO
public import Zcash.Runtime.Historical.WorkerPreparationResources
public import Zcash.Validation.Historical.ConcreteBlakeProofs
import all Zcash.Runtime.Historical.BranchRuntime
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open BranchStagedIO Zcash.Chain.Historical.Branch Zcash.Validation.Historical Zcash.Primitives

/-- Read the internal receipt sequence from this call. In particular neither a
cached successful reply nor a native completion bundle may replace it. -/
theorem selected_authorize_returned {p : Providers} {mode b scope rows e}
    (selected : p.execution.isSome = true) (issued : Returned (backend p mode) b)
    (ran : Returns (b.authorize scope rows) e) :
    ∃ internal, localRows p mode scope rows = .ok internal ∧ e = localExchanges b.job internal := by
  obtain ⟨_, _, issued⟩ := issued
  rw [backend_local_authorize selected issued] at ran
  obtain ⟨s, _, ran⟩ := ran
  unfold localAuthorize at ran
  cases computed : localRows p mode scope rows with
  | error why => rw [computed] at ran; cases ran
  | ok internal =>
    rw [computed] at ran
    exact ⟨internal, rfl, (Except.ok.inj (EST.Out.ok.inj ran).1).symm⟩

/-- The selected history checker is invoked with `id`, not the wrapped
compatibility backend. Derive all six callback laws at the issued backend
and its own returned completion, including fresh retained rechecks. -/
theorem selectedExchanges {p : Interpreters} {old : Providers} {config}
    (selected : old.execution = some config) (concrete : old.localHash = true)
    (sha : p.sha = Sha256.hash) (blake : p.blake = Blake2b256.hash)
    (sinsemilla : p.sinsemilla = Sinsemilla.tree) (pedersen : p.pedersen = Pedersen.Protocol.tree) :
    LocalIOExchanges p old id .fullLocal := by
  have enabled : old.execution.isSome = true := by simp [selected]
  refine ⟨by decide, fun _ _ ran => MixedBlockCommitments.Staged.preflight_resources ran, ?_, ?_⟩
  · rintro b ⟨_, _, issued⟩
    unfold backend at issued
    obtain ⟨_, _, _, issued⟩ := returned_bind issued
    obtain ⟨trace, _, _, returned⟩ := returned_bind issued
    cases (EST.Out.ok.inj returned).1
    constructor
    · rintro req reply ⟨s, _, ran⟩
      simp only [id, enabled, ↓reduceIte, HashBackend.shaExchange] at ran
      rw [sha]
      exact Except.ok.inj (EST.Out.ok.inj ran).1
    · rintro req reply digests ⟨s, _, ran⟩ checked
      change (blakeExchange old trace req).run s = _ at ran
      rw [blakeExchange_concrete concrete] at ran
      have h : ConcreteBlake.exchange req = reply := Except.ok.inj (EST.Out.ok.inj ran).1
      rw [blake, show Blake2b256.Batch.ideal Blake2b256.hash req = ConcreteBlake.exchange req from rfl, h]
      exact checked
  · intro b issued scope rows e ran
    obtain ⟨_, _, rfl⟩ := selected_authorize_returned enabled issued ran
    simp only [localExchanges]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro req reply digests returned checked
      have h : ConcreteBlake.exchange req = reply := pure_returns returned
      rw [blake, show Blake2b256.Batch.ideal Blake2b256.hash req = ConcreteBlake.exchange req from rfl, h]
      exact checked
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

end Zcash.Runtime.Historical.BranchProbe
