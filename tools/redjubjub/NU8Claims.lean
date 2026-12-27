module

import Zcash.Experimental.NU8.Acceptance.RedJubjub
import Zcash.Runtime.NU8RedJubjubProofs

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
