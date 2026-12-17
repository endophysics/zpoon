module

public import Zcash.Transaction.Digest.V6.FieldsReconstruction
public import Zcash.Transaction.V6.LocalityProofs
public import Zcash.Transaction.Digest.V6.EffectProperties
public import Zcash.Transaction.Digest.V6.AuthorizationProperties
public import Zcash.Transaction.SignatureDigest.V6.NoninterferenceProofs

@[expose] public section

namespace Zcash.Transaction.Digest.V6.Fields

open Zcash.Encoding.Fields

/-- Every valid V6 source exposes the two selected payloads without retaining a
residual source object in either payload. -/
theorem source_projection {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (_wire : Zcash.Transaction.V6.ViewWireSpec cursor view next) :
    Projection view (effectPayload view) (authorizationPayload view) :=
  ⟨rfl, rfl⟩

/-- Equal materialized V6 values have equal selected effect and authorization
payloads. This is a field projection fact, not a claim about final hashes. -/
theorem payloads_eq_of_materialize_eq {left right : Zcash.Transaction.V6.View}
    (same : left.materialize = right.materialize) :
    effectPayload left = effectPayload right ∧
      authorizationPayload left = authorizationPayload right := by
  constructor
  · rw [effectPayload_materialize, effectPayload_materialize, same]
  · rw [authorizationPayload_materialize, authorizationPayload_materialize, same]

/-- Replacing bytes strictly outside the exact consumed V6 interval preserves
all selected data. The replacement frame is explicit: a changed interval or
another occurrence cannot instantiate this theorem. -/
theorem payloads_replace_source {cursor next replacement : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) :
    effectPayload (view.replaceSource replacement) = effectPayload view ∧
      authorizationPayload (view.replaceSource replacement) = authorizationPayload view :=
  payloads_eq_of_materialize_eq (wire.materialize_replace_source frame)
/-- The original header-and-shielded source relation supplies every named V6
effect dependency. Transparent payload agreement is intentionally absent: it
is discharged only by the mode-specific `RawModeAgreement`. -/
theorem signatureEffectAgreement_of_originalHeaderShieldedEffectAgreement
    {lc ln rc rn : Cursor} {left right : Zcash.Transaction.V6.View}
    (leftWire : Zcash.Transaction.V6.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V6.ViewWireSpec rc right rn)
    (same : OriginalHeaderShieldedEffectAgreement left right) :
    Zcash.Transaction.SignatureDigest.V6.EffectAgreement left right :=
  ⟨(header_eq_of_originalHeaderShieldedEffectAgreement same).2.2.1,
    headerNode_eq_of_originalHeaderShieldedEffectAgreement same,
    saplingNode_eq_of_originalHeaderShieldedEffectAgreement same,
    orchardNode_eq_of_originalHeaderShieldedEffectAgreement leftWire rightWire same,
    ironwoodNode_eq_of_originalHeaderShieldedEffectAgreement leftWire rightWire same⟩

/-- Effect-payload equality remains a sufficient corollary for every shielded
root dependency required by the V6 signature construction. -/
theorem signatureEffectAgreement_of_effectPayload {lc ln rc rn : Cursor}
    {left right : Zcash.Transaction.V6.View}
    (leftWire : Zcash.Transaction.V6.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V6.ViewWireSpec rc right rn)
    (same : effectPayload left = effectPayload right) :
    Zcash.Transaction.SignatureDigest.V6.EffectAgreement left right :=
  signatureEffectAgreement_of_originalHeaderShieldedEffectAgreement leftWire rightWire
    (originalHeaderShieldedEffectAgreement_of_effectPayload same)

/-- With valid fixed/transported contexts and an explicitly equal
context-selected transparent child, authorization-only changes preserve the
V6 signature digest. The context guard remains a premise; no proof or
signature verification is asserted. -/
theorem signature_eq_of_effectPayload (hash : Zcash.Primitives.Blake2b256.Interpretation)
    {lc ln rc rn : Cursor} {left right : Zcash.Transaction.V6.View}
    {leftContext rightContext : Zcash.Transaction.SignatureDigest.V6.Context}
    (leftWire : Zcash.Transaction.V6.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V6.ViewWireSpec rc right rn)
    (leftValid : Zcash.Transaction.SignatureDigest.V6.ContextValid left leftContext)
    (rightValid : Zcash.Transaction.SignatureDigest.V6.ContextValid right rightContext)
    (same : effectPayload left = effectPayload right)
    (transparent :
      Zcash.Transaction.SignatureDigest.V6.transparentSignatureNode left leftContext =
        Zcash.Transaction.SignatureDigest.V6.transparentSignatureNode right rightContext) :
    Zcash.Transaction.SignatureDigest.V6.digest hash left leftContext =
      Zcash.Transaction.SignatureDigest.V6.digest hash right rightContext :=
  Zcash.Transaction.SignatureDigest.V6.AuthorizationInvariant.digest_eq hash leftValid rightValid
    ⟨signatureEffectAgreement_of_effectPayload leftWire rightWire same, transparent⟩
/-- A fixed valid context and the selected V6 effect fields determine the
signing result even when authorization bytes and original coordinates change. -/
theorem signature_eq_of_reanchoring (hash : Zcash.Primitives.Blake2b256.Interpretation)
    {lc ln rc rn : Cursor} {left right : Zcash.Transaction.V6.View}
    {context : Zcash.Transaction.SignatureDigest.V6.Context}
    (leftWire : Zcash.Transaction.V6.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V6.ViewWireSpec rc right rn)
    (valid : Zcash.Transaction.SignatureDigest.V6.ContextValid left context)
    (reanchored : EffectPreservingReanchoring left right) :
    Zcash.Transaction.SignatureDigest.V6.digest hash left context =
      Zcash.Transaction.SignatureDigest.V6.digest hash right context := by
  have same := transparent_eq_of_effectPayload reanchored
  have inputs : Zcash.Transaction.SignatureDigest.V6.inputEffects left =
      Zcash.Transaction.SignatureDigest.V6.inputEffects right := by
    simpa only [Zcash.Transaction.SignatureDigest.V6.inputEffects, List.map_map, Function.comp_def] using
      congrArg (List.map fun (input : TransparentInputEffect) => (input.previousOutput, input.sequence)) same.1
  have outputs : Zcash.Transaction.SignatureDigest.V6.outputEffects left =
      Zcash.Transaction.SignatureDigest.V6.outputEffects right := same.2
  exact signature_eq_of_effectPayload hash leftWire rightWire valid
    (Zcash.Transaction.SignatureDigest.V6.contextValid_of_sameEffects inputs outputs valid) reanchored
    (Zcash.Transaction.SignatureDigest.V6.transparent_eq_of_sameEffects inputs outputs
      (transparentNode_eq_of_effectPayload reanchored) valid)

/-- Changing the backing bytes outside the selected interval leaves every
checked signing mode unchanged under the same fixed context. -/
theorem signature_locality {cursor next replacement : Cursor} {view : Zcash.Transaction.V6.View}
    (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement)
    (context : Zcash.Transaction.SignatureDigest.V6.Context)
    (valid : Zcash.Transaction.SignatureDigest.V6.ContextValid view context) :
    Zcash.Transaction.SignatureDigest.V6.digest hash (view.replaceSource replacement) context =
      Zcash.Transaction.SignatureDigest.V6.digest hash view context :=
  (signature_eq_of_reanchoring hash wire (wire.replace_source frame) valid
    (payloads_replace_source wire frame).1.symm).symm

/-- Original-source mode invariance needs only the unchanged header and
shielded effects, valid contexts, and a mode-specific transparent agreement.
The latter carries the actual selected ordinal transport and retains sequence
agreement for NONE and SINGLE. -/
theorem modeNoninterference_of_originalHeaderShieldedEffectAgreement
    {lc ln rc rn : Cursor} {left right : Zcash.Transaction.V6.View}
    {leftContext rightContext : Zcash.Transaction.SignatureDigest.V6.Context}
    {leftIndex rightIndex : Nat} {tag : Int}
    (leftWire : Zcash.Transaction.V6.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V6.ViewWireSpec rc right rn)
    (same : OriginalHeaderShieldedEffectAgreement left right)
    (mode : Zcash.Transaction.SignatureDigest.V6.NoneMode tag ∨
      Zcash.Transaction.SignatureDigest.V6.SingleMode tag ∨
        Zcash.Transaction.SignatureDigest.V6.AnyoneCanPay tag)
    (agreement : Zcash.Transaction.SignatureDigest.V6.RawModeAgreement left right
      leftContext rightContext leftIndex rightIndex tag) :
    Zcash.Transaction.SignatureDigest.V6.ModeNoninterference left right
      leftContext rightContext :=
  ⟨signatureEffectAgreement_of_originalHeaderShieldedEffectAgreement leftWire rightWire same,
    ⟨leftIndex, rightIndex, tag, mode, agreement⟩⟩

/-- Every NONE, SINGLE, or ANYONECANPAY transparent mode is invariant under
the original header-and-shielded source relation once its checked contexts and
exact transported ordinal satisfy `RawModeAgreement`. -/
theorem signature_eq_of_originalHeaderShieldedEffectAgreement_mode
    (hash : Zcash.Primitives.Blake2b256.Interpretation)
    {lc ln rc rn : Cursor} {left right : Zcash.Transaction.V6.View}
    {leftContext rightContext : Zcash.Transaction.SignatureDigest.V6.Context}
    {leftIndex rightIndex : Nat} {tag : Int}
    (leftWire : Zcash.Transaction.V6.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V6.ViewWireSpec rc right rn)
    (leftValid : Zcash.Transaction.SignatureDigest.V6.ContextValid left leftContext)
    (rightValid : Zcash.Transaction.SignatureDigest.V6.ContextValid right rightContext)
    (same : OriginalHeaderShieldedEffectAgreement left right)
    (mode : Zcash.Transaction.SignatureDigest.V6.NoneMode tag ∨
      Zcash.Transaction.SignatureDigest.V6.SingleMode tag ∨
        Zcash.Transaction.SignatureDigest.V6.AnyoneCanPay tag)
    (agreement : Zcash.Transaction.SignatureDigest.V6.RawModeAgreement left right
      leftContext rightContext leftIndex rightIndex tag) :
    Zcash.Transaction.SignatureDigest.V6.digest hash left leftContext =
      Zcash.Transaction.SignatureDigest.V6.digest hash right rightContext :=
  Zcash.Transaction.SignatureDigest.V6.ModeNoninterference.digest_eq hash leftValid rightValid
    (modeNoninterference_of_originalHeaderShieldedEffectAgreement leftWire rightWire
      same mode agreement)



/-- Selected-effect equality supplies the V6-specific root dependencies in a
mode witness, while `selection` retains the target, context, and ordinal
requirements that effects alone cannot determine. -/
theorem modeNoninterference_of_effectPayload {lc ln rc rn : Cursor}
    {left right : Zcash.Transaction.V6.View}
    {leftContext rightContext : Zcash.Transaction.SignatureDigest.V6.Context}
    (leftWire : Zcash.Transaction.V6.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V6.ViewWireSpec rc right rn)
    (same : effectPayload left = effectPayload right)
    (selection : ∃ leftIndex rightIndex tag,
      (Zcash.Transaction.SignatureDigest.V6.NoneMode tag ∨
        Zcash.Transaction.SignatureDigest.V6.SingleMode tag ∨
          Zcash.Transaction.SignatureDigest.V6.AnyoneCanPay tag) ∧
      Zcash.Transaction.SignatureDigest.V6.RawModeAgreement left right
        leftContext rightContext leftIndex rightIndex tag) :
    Zcash.Transaction.SignatureDigest.V6.ModeNoninterference left right
      leftContext rightContext :=
  ⟨signatureEffectAgreement_of_effectPayload leftWire rightWire same, selection⟩

/-- Mode-specific signing invariance from selected effects. `selection` carries
the common target/hash mode, resolved-output agreement, ordinary classification,
and ordinal transport required for NONE, SINGLE, or ANYONECANPAY. -/
theorem signature_eq_of_effectPayload_modes (hash : Zcash.Primitives.Blake2b256.Interpretation)
    {lc ln rc rn : Cursor} {left right : Zcash.Transaction.V6.View}
    {leftContext rightContext : Zcash.Transaction.SignatureDigest.V6.Context}
    (leftWire : Zcash.Transaction.V6.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V6.ViewWireSpec rc right rn)
    (leftValid : Zcash.Transaction.SignatureDigest.V6.ContextValid left leftContext)
    (rightValid : Zcash.Transaction.SignatureDigest.V6.ContextValid right rightContext)
    (same : effectPayload left = effectPayload right)
    (selection : ∃ leftIndex rightIndex tag,
      (Zcash.Transaction.SignatureDigest.V6.NoneMode tag ∨
        Zcash.Transaction.SignatureDigest.V6.SingleMode tag ∨
          Zcash.Transaction.SignatureDigest.V6.AnyoneCanPay tag) ∧
      Zcash.Transaction.SignatureDigest.V6.RawModeAgreement left right
        leftContext rightContext leftIndex rightIndex tag) :
    Zcash.Transaction.SignatureDigest.V6.digest hash left leftContext =
      Zcash.Transaction.SignatureDigest.V6.digest hash right rightContext :=
  Zcash.Transaction.SignatureDigest.V6.ModeNoninterference.digest_eq hash leftValid rightValid
    (modeNoninterference_of_effectPayload leftWire rightWire same selection)



/-- Byte replacements strictly outside the selected V6 interval preserve its
TxID. The frame names the same occurrence and interval explicitly. -/
theorem txid_locality {cursor next replacement : Cursor} {view : Zcash.Transaction.V6.View}
    (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) :
    Zcash.Transaction.Identity.V6.digest hash (view.replaceSource replacement) =
      Zcash.Transaction.Identity.V6.digest hash view := by
  have payloads := payloads_replace_source wire frame
  exact txid_eq_of_effectPayload hash (wire.replace_source frame) wire payloads.1

/-- The same exact-interval replacement preserves the authorizing-data
commitment, including all three authorization-side anchors. -/
theorem authorization_locality {cursor next replacement : Cursor} {view : Zcash.Transaction.V6.View}
    (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) :
    Zcash.Transaction.AuthorizationCommitment.V6.digest hash (view.replaceSource replacement) =
      Zcash.Transaction.AuthorizationCommitment.V6.digest hash view := by
  have payloads := payloads_replace_source wire frame
  have branch := (header_eq_of_effectPayload payloads.1).2.2.1
  exact authorization_eq_of_authorizationPayload hash branch
    (saplingSpendsEmpty_eq_of_effectPayload payloads.1) payloads.2

/-- Selected payloads reconstruct the materialized transaction for every V6
source, and canonical encoding recovers precisely that source interval. -/
theorem source_projection_complete {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next) :
    reconstruct (effectPayload view) (authorizationPayload view) = some view.materialize ∧
      reconstructEncoded (effectPayload view) (authorizationPayload view) =
        some (view.span.extract view.bytes) :=
  ⟨reconstruct_projected wire, reconstructEncoded_original wire⟩

end Zcash.Transaction.Digest.V6.Fields
