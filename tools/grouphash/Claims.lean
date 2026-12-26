module

import all Zcash.Primitives.Pallas.GroupHash.Map
import Zcash.Validation.Historical.GroupHash
import Zcash.Primitives.Pallas.GroupHash.Profile

open Zcash.Primitives.Pallas.GroupHash

#print Input.Frames
#print Input.Fits
#print Input.Registered
#check @frames
#check @fits_iff
#check @registered_iff
#print Admitted
#print Expands
#print Maps
#print Derives
#print hash
#print combine
#print specialize
#print Zcash.Primitives.Pallas.Generators.Ledger
#print Certificate.check
#print Certificate.Covers
#print Zcash.Primitives.RedPallas.ProtocolValid
#print Zcash.Primitives.Pallas.FixedBaseAgreement
#check @expands_iff
#check @digestToBase_val
#check @maps_iff
#check @mapToIso_finish_independent
#print combine_eq_map_add
#check @combine_eq_zero_iff
#check @hash_eq_some_iff
#check @exists_unique
#check @hash_eq_none_iff
#check @encoding
#check @kernelHash_eq
#check @Certificate.Verified.sound
#check @Certificate.chunks
#check @ledger
#check @fixed
#check @protocolBases
#check @fixedBaseAgreement
#check @roleBaseAgreement
#check @bindingKey_spec
#check @verify_iff

open Zcash.Validation.Historical
#print RedPallas.Installed
#print RedPallas.Authorized
#print RedPallas.AggregateMeaning
#print Pallas.ExtractionPremises
#check @RedPallas.Installed.protocolSignatures
#check @RedPallas.Installed.actionInstalledDeltasGroupHash
#check @Pallas.actionInstalledDeltasGroupHash
