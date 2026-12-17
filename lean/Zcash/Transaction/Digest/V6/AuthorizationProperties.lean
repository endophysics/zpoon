module

public import Zcash.Transaction.Digest.V6.FieldsReconstruction
public import Zcash.Transaction.AuthorizationCommitment.V6.Proofs

@[expose] public section

namespace Zcash.Transaction.Digest.V6.Fields

open Zcash.Encoding.Fields

/-- The exact ordered authorization fields recovered from selected payloads.
Sapling's conditional anchor follows its binding signature; each named action
pool carries its own proof, signatures, binding signature, and anchor. -/
theorem transparent_authorization_fields_payload (view : Zcash.Transaction.V6.View) :
    Zcash.Transaction.AuthorizationCommitment.V6.transparentScriptFields view =
      (authorizationPayload view).transparent.scriptSigs.map
        (Zcash.Encoding.Fields.appendVarBytes ByteArray.empty) := by
  simp [Zcash.Transaction.AuthorizationCommitment.V6.transparentScriptFields,
    Zcash.Transaction.AuthorizationCommitment.V6.transparentScriptField,
    authorizationPayload, List.map_map, Function.comp_def]

theorem sapling_authorization_fields_payload (view : Zcash.Transaction.V6.View) :
    Zcash.Transaction.AuthorizationCommitment.V6.saplingAuthorizationFields view =
      (authorizationPayload view).sapling.spendProofs ++
        (authorizationPayload view).sapling.spendAuthSigs ++
          (authorizationPayload view).sapling.outputProofs ++
            (authorizationPayload view).sapling.bindingSig.toList ++
              (if view.sapling.spends = [] then [] else
                (authorizationPayload view).sapling.anchor.toList.map (·.toWireBytes)) := by
  cases binding : view.sapling.bindingSig <;> cases anchor : view.sapling.anchor <;>
    simp [Zcash.Transaction.AuthorizationCommitment.V6.saplingAuthorizationFields,
      authorizationPayload, binding, anchor]

theorem orchard_authorization_fields_payload (view : Zcash.Transaction.V6.View) :
    Zcash.Transaction.AuthorizationCommitment.V6.orchardAuthorizationFields view =
      match (authorizationPayload view).orchard with
      | none => []
      | some payload => payload.proof :: payload.actionSigs ++
        [payload.bindingSig, payload.anchor.toWireBytes] := by
  cases tail : view.orchard.tail <;>
    simp [Zcash.Transaction.AuthorizationCommitment.V6.orchardAuthorizationFields,
      Zcash.Transaction.AuthorizationCommitment.V6.actionAuthorizationFields,
      authorizationPayload, tail]

theorem ironwood_authorization_fields_payload (view : Zcash.Transaction.V6.View) :
    Zcash.Transaction.AuthorizationCommitment.V6.ironwoodAuthorizationFields view =
      match (authorizationPayload view).ironwood with
      | none => []
      | some payload => payload.proof :: payload.actionSigs ++
        [payload.bindingSig, payload.anchor.toWireBytes] := by
  cases tail : view.ironwood.tail <;>
    simp [Zcash.Transaction.AuthorizationCommitment.V6.ironwoodAuthorizationFields,
      Zcash.Transaction.AuthorizationCommitment.V6.actionAuthorizationFields,
      authorizationPayload, tail]

private theorem transparent_authorization_message_eq {left right : Zcash.Transaction.V6.View}
    (same : authorizationPayload left = authorizationPayload right) :
    Zcash.Transaction.AuthorizationCommitment.V6.transparentScriptsMessage left =
      Zcash.Transaction.AuthorizationCommitment.V6.transparentScriptsMessage right := by
  have fields :
      Zcash.Transaction.AuthorizationCommitment.V6.transparentScriptFields left =
        Zcash.Transaction.AuthorizationCommitment.V6.transparentScriptFields right := by
    rw [transparent_authorization_fields_payload, transparent_authorization_fields_payload, same]
  simp [Zcash.Transaction.AuthorizationCommitment.V6.transparentScriptsMessage, fields]

private theorem sapling_authorization_message_eq {left right : Zcash.Transaction.V6.View}
    (spendsEmpty : (left.sapling.spends = []) = (right.sapling.spends = []))
    (same : authorizationPayload left = authorizationPayload right) :
    Zcash.Transaction.AuthorizationCommitment.V6.saplingAuthorizationMessage left =
      Zcash.Transaction.AuthorizationCommitment.V6.saplingAuthorizationMessage right := by
  have fields :
      Zcash.Transaction.AuthorizationCommitment.V6.saplingAuthorizationFields left =
        Zcash.Transaction.AuthorizationCommitment.V6.saplingAuthorizationFields right := by
    simp only [sapling_authorization_fields_payload, spendsEmpty, same]
  simp [Zcash.Transaction.AuthorizationCommitment.V6.saplingAuthorizationMessage, fields]

private theorem orchard_authorization_message_eq {left right : Zcash.Transaction.V6.View}
    (same : authorizationPayload left = authorizationPayload right) :
    Zcash.Transaction.AuthorizationCommitment.V6.orchardAuthorizationMessage left =
      Zcash.Transaction.AuthorizationCommitment.V6.orchardAuthorizationMessage right := by
  have fields :
      Zcash.Transaction.AuthorizationCommitment.V6.orchardAuthorizationFields left =
        Zcash.Transaction.AuthorizationCommitment.V6.orchardAuthorizationFields right := by
    rw [orchard_authorization_fields_payload, orchard_authorization_fields_payload, same]
  simp [Zcash.Transaction.AuthorizationCommitment.V6.orchardAuthorizationMessage, fields]

private theorem ironwood_authorization_message_eq {left right : Zcash.Transaction.V6.View}
    (same : authorizationPayload left = authorizationPayload right) :
    Zcash.Transaction.AuthorizationCommitment.V6.ironwoodAuthorizationMessage left =
      Zcash.Transaction.AuthorizationCommitment.V6.ironwoodAuthorizationMessage right := by
  have fields :
      Zcash.Transaction.AuthorizationCommitment.V6.ironwoodAuthorizationFields left =
        Zcash.Transaction.AuthorizationCommitment.V6.ironwoodAuthorizationFields right := by
    rw [ironwood_authorization_fields_payload, ironwood_authorization_fields_payload, same]
  simp [Zcash.Transaction.AuthorizationCommitment.V6.ironwoodAuthorizationMessage, fields]

/-- Changes to effects preserve the V6 authorization tree when the branch,
selected authorization payload, and the conditional Sapling-anchor presence
are fixed. The last premise is necessary because the anchor is included iff
the source has at least one spend. -/
theorem authorizationTree_eq_of_authorizationPayload {left right : Zcash.Transaction.V6.View}
    (branch : left.branchId = right.branchId)
    (spendsEmpty : (left.sapling.spends = []) = (right.sapling.spends = []))
    (same : authorizationPayload left = authorizationPayload right) :
    Zcash.Transaction.AuthorizationCommitment.V6.tree left =
      Zcash.Transaction.AuthorizationCommitment.V6.tree right := by
  have transparent := transparent_authorization_message_eq same
  have sapling := sapling_authorization_message_eq spendsEmpty same
  have orchard := orchard_authorization_message_eq same
  have ironwood := ironwood_authorization_message_eq same
  simp only [Zcash.Transaction.AuthorizationCommitment.V6.tree, branch, transparent, sapling, orchard, ironwood]

/-- The same explicit premises preserve the authorizing-data commitment under
every fixed BLAKE2b interpretation, without any injectivity assumption. -/
theorem authorization_eq_of_authorizationPayload (hash : Zcash.Primitives.Blake2b256.Interpretation)
    {left right : Zcash.Transaction.V6.View}
    (branch : left.branchId = right.branchId)
    (spendsEmpty : (left.sapling.spends = []) = (right.sapling.spends = []))
    (same : authorizationPayload left = authorizationPayload right) :
    Zcash.Transaction.AuthorizationCommitment.V6.digest hash left =
      Zcash.Transaction.AuthorizationCommitment.V6.digest hash right := by
  simp only [Zcash.Transaction.AuthorizationCommitment.V6.digest,
    authorizationTree_eq_of_authorizationPayload branch spendsEmpty same]
end Zcash.Transaction.Digest.V6.Fields
