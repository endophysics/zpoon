module

import all Tests.Zip229Mutations
import Zcash.Transaction.Digest.V6.Properties

namespace Tests.Zip229Mutations

open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction

-- Connecting proofs belong to the unchanged control, not to an executable-only
-- mutant whose original proofs would fail before the independent literal runs.
example (view : V6.View) : inputEffects view = SignatureDigest.V6.inputEffects view := rfl
example (view : V6.View) : outputEffects view = SignatureDigest.V6.outputEffects view := rfl

private theorem noneModeSourceApplication (hash : Zcash.Primitives.Blake2b256.Interpretation)
    {lc ln rc rn : Cursor} {left right : V6.View}
    {leftContext rightContext : SignatureDigest.V6.Context}
    (leftWire : V6.ViewWireSpec lc left ln) (rightWire : V6.ViewWireSpec rc right rn)
    (leftValid : SignatureDigest.V6.ContextValid left leftContext)
    (rightValid : SignatureDigest.V6.ContextValid right rightContext)
    (same : Digest.V6.Fields.OriginalHeaderShieldedEffectAgreement left right)
    (agreement : SignatureDigest.V6.RawModeAgreement left right leftContext rightContext 1 1 0x02) :
    SignatureDigest.V6.digest hash left leftContext =
      SignatureDigest.V6.digest hash right rightContext :=
  Digest.V6.Fields.signature_eq_of_originalHeaderShieldedEffectAgreement_mode hash
    leftWire rightWire leftValid rightValid same (Or.inl (by decide)) agreement

private theorem singleModeSourceApplication (hash : Zcash.Primitives.Blake2b256.Interpretation)
    {lc ln rc rn : Cursor} {left right : V6.View}
    {leftContext rightContext : SignatureDigest.V6.Context}
    (leftWire : V6.ViewWireSpec lc left ln) (rightWire : V6.ViewWireSpec rc right rn)
    (leftValid : SignatureDigest.V6.ContextValid left leftContext)
    (rightValid : SignatureDigest.V6.ContextValid right rightContext)
    (same : Digest.V6.Fields.OriginalHeaderShieldedEffectAgreement left right)
    (agreement : SignatureDigest.V6.RawModeAgreement left right leftContext rightContext 1 1 0x03) :
    SignatureDigest.V6.digest hash left leftContext =
      SignatureDigest.V6.digest hash right rightContext :=
  Digest.V6.Fields.signature_eq_of_originalHeaderShieldedEffectAgreement_mode hash
    leftWire rightWire leftValid rightValid same (Or.inr (Or.inl (by decide))) agreement

private theorem anyoneCanPayModeSourceApplication (hash : Zcash.Primitives.Blake2b256.Interpretation)
    {lc ln rc rn : Cursor} {left right : V6.View}
    {leftContext rightContext : SignatureDigest.V6.Context}
    (leftWire : V6.ViewWireSpec lc left ln) (rightWire : V6.ViewWireSpec rc right rn)
    (leftValid : SignatureDigest.V6.ContextValid left leftContext)
    (rightValid : SignatureDigest.V6.ContextValid right rightContext)
    (same : Digest.V6.Fields.OriginalHeaderShieldedEffectAgreement left right)
    (agreement : SignatureDigest.V6.RawModeAgreement left right leftContext rightContext 1 2 0x81) :
    SignatureDigest.V6.digest hash left leftContext =
      SignatureDigest.V6.digest hash right rightContext :=
  Digest.V6.Fields.signature_eq_of_originalHeaderShieldedEffectAgreement_mode hash
    leftWire rightWire leftValid rightValid same (Or.inr (Or.inr (by decide))) agreement

end Tests.Zip229Mutations
