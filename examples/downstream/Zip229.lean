module

public import Zcash.Validation.Historical.V6SignatureDigestProofs
public import Zcash.Validation.Historical.V6PreparedSigningStagedProofs

public section

namespace Downstream.Zip229

open Zcash.Validation.Historical
open Zcash.Validation.Historical.V6ComputedProjection
open Zcash.Validation.Historical.V6SignatureDigest

/-- The selected record is computed from its original block occurrence. A
resolved signing entry is attributed to the supplied parent or an earlier
checked original output; any earlier V6 occurrence has its own computed DTO. -/
theorem ordered_source {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index inputIndex : Nat}
    {view : Zcash.Transaction.V6.View} {prepared : Prepared} {previous : List Output} {output : Output}
    (invariant : StateInvariant state) (ordinary : 0 < index)
    (accepted : preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous))
    (resolved : previous[inputIndex]? = some output) :
    ∃ blockView transaction original input,
      BlockComputed hash raw blockView index original view transaction ∧
      transaction.inputs[inputIndex]? = some input ∧
      ((∃ coin : Utxo, state.utxos[input.point]? = some coin ∧ coin.output = output) ∨
        ∃ earlier < index, OriginalOutputAt sha hash raw blockView block earlier input.point output) ∧
      (∀ j < index, ∀ originalV6 : Zcash.Transaction.V6.View,
        blockView.transactions[j]? = some (.v6 originalV6) →
        ∃ restricted predecessor, BlockComputed hash raw blockView j originalV6 restricted predecessor) := by
  obtain ⟨blockView, transaction, original, _, _, _, _, _, occurrence, checked, _, _, origins⟩ :=
    preparedContextAtRaw_ordinary invariant ordinary accepted
  obtain ⟨input, atInput, origin⟩ := origins inputIndex output resolved
  refine ⟨blockView, transaction, original, input, occurrence.computed, atInput, origin, ?_⟩
  intro j before originalV6 atV6
  obtain ⟨priorView, predecessor, checkedPrior⟩ := checked.atIndex j before
  have same := Option.some.inj (checkedPrior.wireAt.symm.trans atV6)
  cases same
  rcases checkedPrior.projection with legacy | v5 | v6
  · obtain ⟨domain, _⟩ := legacy
    exact (Zcash.Transaction.Identity.PreV5.identityDomain_v6 originalV6 domain).elim
  · obtain ⟨_, impossible, _⟩ := v5
    cases impossible
  · obtain ⟨actual, restricted, same, computed⟩ := v6
    cases same
    exact ⟨restricted, predecessor, computed⟩

/-- Use the checked signing endpoint rather than providing a vector, branch,
amount, or redeem script to the digest construction. Source provenance still
requires the external `FaithfulTransparentRequest` relation. -/
def sign (sha : LegacyHash) (hash : V6Hash) (raw : ByteArray) (state : State)
    (block : Zcash.Primitives.Historical.Block) (receivedAt index : Nat) (request : TransparentRequest) :
    Except V6SignatureDigest.Error Zcash.Transaction.SignatureDigest.V6.Signature :=
  preparedTransparentAtRaw sha hash raw state block receivedAt index request

/-- The public transparent signing wrapper preserves the independent V6
source/context specification of the returned digest. Script-request
provenance is deliberately a separate external relation. -/
theorem sign_semantics {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {request : TransparentRequest} {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (invariant : StateInvariant state)
    (accepted : sign sha hash raw state block receivedAt index request = .ok signature) :
    ∃ view prepared previous,
      PreparedOriginalContext sha hash raw state block index view prepared previous ∧
        V6EraAllowed prepared ∧ V6BranchAgreement view prepared ∧
          request.hashType = Int.ofNat request.hashTypeByte.toNat ∧
            request.signatureWithHashType = request.signature.push request.hashTypeByte ∧
              Zcash.Transaction.SignatureDigest.V6.LegalHashType request.hashType ∧
                Zcash.Transaction.SignatureDigest.V6.ContextValid view
                  (transparentContext request previous) ∧
                  Zcash.Transaction.SignatureDigest.V6.DigestSpec hash view
                    (transparentContext request previous) signature := by
  exact preparedTransparentAtRaw_semantics invariant (by simpa [sign] using accepted)

/-- Public Orchard action signing keeps its action ordinal and the matching
original authorization field separate from the common V6 digest message. -/
def orchardActionSign (sha : LegacyHash) (hash : V6Hash) (raw : ByteArray) (state : State)
    (block : Zcash.Primitives.Historical.Block) (receivedAt transactionIndex actionIndex : Nat) :
    Except V6SignatureDigest.Error Zcash.Transaction.SignatureDigest.V6.Signature :=
  preparedShieldedUseAtRaw sha hash raw state block receivedAt transactionIndex (.orchardAction actionIndex)

def orchardActionAuthorization (sha : LegacyHash) (hash : V6Hash) (raw : ByteArray) (state : State)
    (block : Zcash.Primitives.Historical.Block) (receivedAt transactionIndex actionIndex : Nat) :
    Except V6SignatureDigest.Error Zcash.Encoding.Fields.Span :=
  preparedShieldedAuthorizationAtRaw sha hash raw state block receivedAt transactionIndex
    (.orchardAction actionIndex)

/-- Public Ironwood action signing uses its distinct source role and exact
authorization field, despite sharing the common shielded digest target. -/
def ironwoodActionSign (sha : LegacyHash) (hash : V6Hash) (raw : ByteArray) (state : State)
    (block : Zcash.Primitives.Historical.Block) (receivedAt transactionIndex actionIndex : Nat) :
    Except V6SignatureDigest.Error Zcash.Transaction.SignatureDigest.V6.Signature :=
  preparedShieldedUseAtRaw sha hash raw state block receivedAt transactionIndex (.ironwoodAction actionIndex)

def ironwoodActionAuthorization (sha : LegacyHash) (hash : V6Hash) (raw : ByteArray) (state : State)
    (block : Zcash.Primitives.Historical.Block) (receivedAt transactionIndex actionIndex : Nat) :
    Except V6SignatureDigest.Error Zcash.Encoding.Fields.Span :=
  preparedShieldedAuthorizationAtRaw sha hash raw state block receivedAt transactionIndex
    (.ironwoodAction actionIndex)

/-- A successful Orchard action wrapper has an independently specified common
digest and the same bounded 64-byte original field at its selected ordinal. -/
theorem orchard_action_sign_semantics {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {state : State} {block : Zcash.Primitives.Historical.Block}
    {receivedAt transactionIndex actionIndex : Nat}
    {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (invariant : StateInvariant state)
    (accepted : orchardActionSign sha hash raw state block receivedAt transactionIndex actionIndex =
      .ok signature) :
    ∃ view prepared previous span first last,
      PreparedOriginalContext sha hash raw state block transactionIndex view prepared previous ∧
        V6EraAllowed prepared ∧ V6BranchAgreement view prepared ∧
          ShieldedUseAllowed view prepared (.orchardAction actionIndex) ∧
            orchardActionAuthorization sha hash raw state block receivedAt transactionIndex actionIndex = .ok span ∧
              ShieldedAuthorizationAt view (.orchardAction actionIndex) span ∧
                Zcash.Encoding.Fields.BytesSpec 64 first span last ∧
                  first.bytes = raw ∧ first.limit = view.cursor.limit ∧
                    Zcash.Transaction.SignatureDigest.V6.ContextValid view (shieldedContext previous) ∧
                      Zcash.Transaction.SignatureDigest.V6.DigestSpec hash view
                        (shieldedContext previous) signature := by
  exact preparedShieldedUseAtRaw_semantics invariant (by simpa [orchardActionSign] using accepted)

/-- A successful Ironwood action wrapper has the same independent digest
meaning while retaining its distinct bounded source authorization field. -/
theorem ironwood_action_sign_semantics {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {state : State} {block : Zcash.Primitives.Historical.Block}
    {receivedAt transactionIndex actionIndex : Nat}
    {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (invariant : StateInvariant state)
    (accepted : ironwoodActionSign sha hash raw state block receivedAt transactionIndex actionIndex =
      .ok signature) :
    ∃ view prepared previous span first last,
      PreparedOriginalContext sha hash raw state block transactionIndex view prepared previous ∧
        V6EraAllowed prepared ∧ V6BranchAgreement view prepared ∧
          ShieldedUseAllowed view prepared (.ironwoodAction actionIndex) ∧
            ironwoodActionAuthorization sha hash raw state block receivedAt transactionIndex actionIndex = .ok span ∧
              ShieldedAuthorizationAt view (.ironwoodAction actionIndex) span ∧
                Zcash.Encoding.Fields.BytesSpec 64 first span last ∧
                  first.bytes = raw ∧ first.limit = view.cursor.limit ∧
                    Zcash.Transaction.SignatureDigest.V6.ContextValid view (shieldedContext previous) ∧
                      Zcash.Transaction.SignatureDigest.V6.DigestSpec hash view
                        (shieldedContext previous) signature := by
  exact preparedShieldedUseAtRaw_semantics invariant (by simpa [ironwoodActionSign] using accepted)

/-- A common shielded digest does not collapse Orchard and Ironwood authorization
sites. Each plan retains its own original signature span and request identity. -/
theorem distinct_action_requests (job occurrence orchardIndex ironwoodIndex : Nat) :
    Staged.requestScope job occurrence (.shielded (.orchardAction orchardIndex)) ≠
      Staged.requestScope job occurrence (.shielded (.ironwoodAction ironwoodIndex)) := by
  intro same
  have impossible := Staged.shielded_scope_injective job occurrence same
  contradiction

def actionSigningPlan (sha : LegacyHash) (hash : V6Hash) (raw : ByteArray) (state : State)
    (block : Zcash.Primitives.Historical.Block) (receivedAt job occurrence actionIndex : Nat)
    (ironwood : Bool) : Except V6SignatureDigest.Error Staged.Plan :=
  let use := if ironwood then ShieldedUse.ironwoodAction actionIndex else .orchardAction actionIndex
  Staged.planAtRaw sha hash raw state block receivedAt job occurrence (.shielded use)

end Downstream.Zip229
