module

import Zcash.Experimental.NU8.Acceptance.RedJubjub
import Zcash.Runtime.NU8RedJubjubPublication

open Zcash.Experimental.NU8.Acceptance.RedJubjub

#check Inputs.cardinality
#check Inputs.spendAt
#check Inputs.outputAt
#check Inputs.bindingAt
#check CheckedInputs.spend
#check CheckedInputs.bindingValid
#check CheckedInputs.receiptCount
#check original_modern_inventory
#check original_old_inventory
#check modern_balance
#check replacement
#check Residual.checked
#check validate_installed
#check validateM_installed
#check switch_history
#check publication
#check Installed.inventory
#check Installed.recorded
#check checked_statements
#check conditional_balance
#check conditional_public_balance
#check CheckedInputs.protocolSignature
#check Inputs.protocolBinding
#check Zcash.Runtime.NU8RedJubjub.checked_success
#check Zcash.Runtime.NU8RedJubjub.collected
#check Zcash.Runtime.NU8RedJubjub.configured_answers
#check Zcash.Experimental.NU8.Acceptance.validateIO_steps
#check Zcash.Runtime.NU8RedJubjub.attempt_checked
#check Zcash.Runtime.NU8RedJubjub.Admitted.installed
#check Zcash.Runtime.NU8RedJubjub.retained_checked
#check Zcash.Runtime.NU8RedJubjub.publication_checked
#check unsupported_capability
#check rejected_metadata
#check rejected_inactive
#print axioms original_modern_inventory
#print axioms original_old_inventory
#print axioms modern_balance
#print axioms Residual.checked
#print axioms validate_installed
#print axioms validateM_installed
#print axioms switch_history
#print axioms publication
#print axioms checked_statements
#print axioms conditional_balance
#print axioms conditional_public_balance
#print axioms CheckedInputs.protocolSignature
#print axioms Inputs.protocolBinding
#print axioms Zcash.Runtime.NU8RedJubjub.checked_success
#print axioms Zcash.Runtime.NU8RedJubjub.collected
#print axioms Zcash.Runtime.NU8RedJubjub.configured_answers
#print axioms Zcash.Experimental.NU8.Acceptance.validateIO_steps
#print axioms Zcash.Runtime.NU8RedJubjub.attempt_checked
#print axioms Zcash.Runtime.NU8RedJubjub.Admitted.installed
#print axioms Zcash.Runtime.NU8RedJubjub.retained_checked
#print axioms Zcash.Runtime.NU8RedJubjub.publication_checked
#print axioms unsupported_capability
#print axioms rejected_metadata
#print axioms rejected_inactive
