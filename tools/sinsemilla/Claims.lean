import Zcash.Primitives.Sinsemilla.Path
import Zcash.Chain.Historical.SinsemillaProtocol
import Zcash.Pools.Orchard.Statement.Ironwood.Sinsemilla

open Zcash.Primitives.Sinsemilla
open Zcash.Pools.Orchard.Statement.Ironwood
open Zcash.Validation.Historical.MixedBlockValidation
open Zcash.Chain.Historical.Sinsemilla

set_option pp.fullNames true
set_option pp.proofs false
set_option pp.explicit true

#check @chunks_readback
#check @padding_zero
#check @steps_bound
#check @incomplete_failure
#check @incomplete_defined
#check @step_rule
#check @fold_append
#check @fold_nonidentity
#check @blind_bits
#check @blind_identity
#check @extract_identity
#check @hashToPoint_eq
#check @commit_eq
#check @shortCommit_eq
#check @SinsemillaTransport.fold_point
#check @SinsemillaTransport.fold_none_iff
#check @SinsemillaTransport.fold_some_iff
#check @ConcreteSinsemilla.hashToPoint_eq
#check @ConcreteSinsemilla.noteCommit_agreement
#check @ConcreteSinsemilla.commitIvk_agreement
#check @ConcreteSinsemilla.merkleCRH_agreement
#check @ConcreteSinsemilla.protocolAgreement
#check @canonical
#check @inclusion_walk
#check @initialRoot
#check @ofLedger
#check @protocol
#check @protocolHash
#check @protocolShortCommit
#check @protocolExchange
#check @preparedRun
#check @finishConcreteSinsemilla_source
#check @finishMConcreteSinsemilla_success
#print Zcash.Chain.Historical.Sinsemilla.Observed
#print Zcash.Chain.Historical.Sinsemilla.History
#check @Observed.installed
#check @Observed.nonTreeNativeMeanings
#check @History.protocolCut
#check @indexedLeafAtInstalledAnchor
#check @updateWitness
#print axioms SinsemillaTransport.fold_point
#print axioms ConcreteSinsemilla.noteCommit_agreement
#print axioms ConcreteSinsemilla.commitIvk_agreement
#print axioms ConcreteSinsemilla.merkleCRH_agreement
#print axioms ConcreteSinsemilla.protocolAgreement
#print axioms initialRoot
#print axioms protocol
#print axioms protocolExchange
#print axioms History.protocolCut
#print axioms indexedLeafAtInstalledAnchor
