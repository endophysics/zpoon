module

public import Zcash.Experimental.NU8.Acceptance.State
public import Zcash.Header.Historical.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Chain.Historical Zcash.Header.Historical

/-- The selected configured research interval, not a rule for public networks. -/
def stopHeight : Nat := 640

def scope (s : State) (generation : Nat) (x : Branch.Input) : Scope :=
  ⟨s,some stopHeight,⟨⟨x.raw,0,x.raw.size⟩,generation,2000000,2000000⟩,x.receivedAt⟩

/-- Values obtained from the decoded configured genesis and frozen decision.
Exact base-genesis fidelity is established by the runtime importer; arbitrary
states meeting this predicate are not asserted reachable. -/
def Configured (s : State) : Prop :=
  s.profile.consensus.activations.nu7 = some 480 ∧
  s.profile.consensus.activations.nu8 = some 600 ∧
  ((s.profile.consensus.nu7 = some ⟨20001,600⟩ ∧
    (s.profile.profileSha256 = "f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e" ∨
     s.profile.profileSha256 = "e2f9817806dd36f96be3f99a92aa5f1f93095b1febe6c8124a92af78d3453421")) ∨
   (s.profile.consensus.nu7 = some ⟨20001,486⟩ ∧
    s.profile.profileSha256 = "f141fbf0cd34475fb7a7a960f18d3964a564ea55f36f885d06a8d8f800e93bc7"))

def Supported (q : Scope) : Prop :=
  Configured q.before ∧ q.stop = some stopHeight ∧ 599 ≤ q.before.height ∧
  q.before.height + 1 < stopHeight ∧ q.before.headers.size = historicalHeaderCapacity ∧
  q.before.history.isSome = true ∧ q.input.cursor.position = 0 ∧
  q.input.cursor.limit = q.input.cursor.bytes.size

instance (s : State) : Decidable (Configured s) := by unfold Configured; infer_instance
instance (q : Scope) : Decidable (Supported q) := by unfold Supported; infer_instance


end Zcash.Experimental.NU8.Acceptance
