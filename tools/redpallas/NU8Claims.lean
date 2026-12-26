import Zcash.Experimental.NU8.Acceptance.RedPallas
import Zcash.Runtime.NU8RedPallasProofs

set_option pp.proofs false
set_option pp.fullNames true
set_option pp.explicit true
open Zcash.Experimental.NU8.Acceptance.RedPallas

#print Operation
#print Operation.Valid
#print ModernSource
#print SiteMessage
#print ModernUses
#print Executed
#print primitives
#print remaining
#print meaning
#print Residual
#print Providers
#print Installed
#print Zcash.Experimental.NU8.Acceptance.MixedShielded.NativeMeaning
#print Zcash.Experimental.NU8.Acceptance.MixedShielded.Primitives.meaning
#print Zcash.Experimental.NU8.Acceptance.Transition
#print Zcash.Experimental.NU8.Selection.Provenance
#check @Operation.protocol_iff
#check @original_old_pool_inventory
#check @verified_pool
#check @Executed.at
#check @OrdinalInventory.unique
#check @ModernSource.absent
#check @Installed.authorization
#check @Residual.localBonsai
#check @Residual.checked
#check @checked_actions
#check @validate_installed
#check @validateM_installed
#check @switch_history
#check @publication

open Zcash.Runtime.NU8RedPallas
#print Zcash.Runtime.NU8ParallelIO.Execution
#check @observed_success
#check @validation
#check @installed
#check @accounted
#check @branch
#check @selection
