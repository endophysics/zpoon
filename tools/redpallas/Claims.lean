module

import Zcash.Validation.Historical.RedPallas

-- The signatures of these results are checked in an ordinary public import.
-- Private bodies and actual executable reachability are audited separately.
open Zcash.Primitives.RedPallas
#print Role.base
#print RoleBaseAgreement
#print Encoded
#print ValidAtBase
#print Valid
#print ProtocolValid
#print challengeSpec
#check @decodeInputs_iff
#check @Encoded.signature_bytes
#check @verify_scalar_eq_order
#check @challenge_of_decoded
#check @verify_iff
#check @verify_iff_protocolValid
#check @roleBaseAgreement_of_fixed

open Zcash.Validation.Historical Zcash.Validation.Historical.RedPallas
#print ActionAuthorization.Occurrence.Original
#print ActionAuthorization.SourcePlan
#print ActionAuthorization.TxView.CommonMessage
#print ActionAuthorization.Verification
#print ActionAuthorization.FiniteExtraction
#print Pallas.ExtractionPremises
#print Zcash.Primitives.Pallas.FixedBaseAgreement
#print Pallas.NativeCallMeaning
#print Pallas.VerifiedSdkCalls
#print algorithms
#print AggregateMeaning
#print Authorized
#print Installed
#print UtxoProvenance.MixedStepObservation
#print Zcash.Chain.Historical.AcceptedHistory
#check @verifyBundle
#check @CheckedBundle.spendAt
#check @CheckedBundle.binding
#check @verifyReadback_iff
#check @verified_iff
#check @finishM_of_steps
#check @validateExact_installed
#check @validateExactM_installed
#check @Installed.inventory
#check @Installed.localAuthorization
#check @Authorized.signatures
#check @Authorized.acceptedUse
#check @Installed.actionInstalledDeltas
