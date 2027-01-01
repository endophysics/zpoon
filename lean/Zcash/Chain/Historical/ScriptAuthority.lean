module

public import Zcash.Chain.Historical.ScriptInstalled
public import Zcash.Validation.Historical.LocalScriptAuthority

@[expose] public section

namespace Zcash.Validation.Historical.ScriptExecution

open Zcash.Upgrades.Historical Zcash.Pools.Transparent.Script Zcash.Primitives.Historical
open Zcash.Transaction.SignatureDigest
open Zcash.Primitives.Blake2b256 (Digest)

variable {hash : Zcash.Primitives.Blake2b256.Interpretation} {state : State}
  {events : List VM.Event}

/-- The selected word reaches the actual ZIP 243 digest used by the VM,
including the original V4 overlap. This is a readback from an accepted
input, not a theorem about a caller-supplied branch word or Script verdict. -/
theorem AcceptedInput.nu5_v4_digest {accepted : MixedBlockValidation.Accepted}
    {v : Zcash.Transaction.V4.View} {n : Nat} {trial : VM.Trial} {digest : ByteArray} {valid : Bool}
    (source : AcceptedInput sha hash p state raw receivedAt accepted ordinal dto
      (ScriptDigest.TxView.ofView accepted.prepared.era (.v4 v)) i wire previous coin events)
    (atNu5 : sourceEraAt state.profile.consensus (state.height + 1) = some .nu5)
    (atTrial : events[n]? = some (VM.Event.verify trial digest valid)) :
    ∃ d : Digest, d.val = digest ∧
      V4.DigestSpec hash v
        ⟨0xc2d6d0b4, UInt32.ofNat trial.tag.toNat, .transparent i trial.candidate.site.program coin.value⟩ d ∧
      valid = p.verify trial.candidate.key trial.der digest := by
  have era : accepted.prepared.era = .nu5 := prepared_nu5 source.mixed.1 atNu5
  obtain ⟨bound, actual, _⟩ := source.trial atTrial
  change trial.candidate.operand = trial.der.push trial.tag ∧
    ∃ (resolved : Output) (d : Digest), previous[i]? = some resolved ∧ d.val = digest ∧
      V4.DigestSpec hash v ⟨UInt32.ofNat (branchId accepted.prepared.era), UInt32.ofNat trial.tag.toNat,
        .transparent i trial.candidate.site.program resolved.value⟩ d at bound
  obtain ⟨_, resolved, d, atCoin, same, reads⟩ := bound
  have exactCoin := Option.some.inj (atCoin.symm.trans source.success.spent)
  subst resolved
  have word : UInt32.ofNat (branchId accepted.prepared.era) = 0xc2d6d0b4 := by
    rw [era, nu5_branch_word]
    decide
  exact ⟨d, same, word ▸ reads, actual⟩

end Zcash.Validation.Historical.ScriptExecution

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Upgrades.Historical Zcash.Pools.Transparent.Script
open Zcash.Transaction.SignatureDigest Zcash.Primitives.Historical
open Zcash.Primitives.Blake2b256 (Digest)

variable {p : Interpreters} {vm : VM.Primitives}

/-- Recover the authorities from an original, resolved V4 occurrence on a
retained edge. `published_input` establishes this premise for a successful
replacement, including the fresh selected suffix. No policy is inherited
from a discarded branch. -/
theorem ScriptOccurrence.nu5_v4_digest {e : Edge} {v : Zcash.Transaction.V4.View}
    (occurrence : ScriptOccurrence p e vm n dto (.v4 v) i wire)
    (atNu5 : sourceEraAt e.before.profile.consensus (e.before.height + 1) = some .nu5) :
    ∃ (previous : List Output) (coin : Output) (events : List VM.Event),
      previous[i]? = some coin ∧ ∀ (j : Nat) (trial : VM.Trial) digest valid,
      events[j]? = some (VM.Event.verify trial digest valid) →
      ∃ d : Digest, d.val = digest ∧
        V4.DigestSpec p.blake v
          ⟨0xc2d6d0b4, UInt32.ofNat trial.tag.toNat, .transparent i trial.candidate.site.program coin.value⟩ d ∧
        valid = vm.verify trial.candidate.key trial.der digest := by
  obtain ⟨_, previous, coin, events, _, source, _⟩ := occurrence
  exact ⟨previous, coin, events, source.success.spent, fun _ _ _ _ atTrial => source.nu5_v4_digest atNu5 atTrial⟩

end Zcash.Chain.Historical.Branch
