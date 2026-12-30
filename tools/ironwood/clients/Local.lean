import Zcash.Validation.Historical.Ironwood.Local
import Zcash.Meta.IronwoodAudit

open Zcash.Primitives.Ironwood Zcash.Validation.Historical.Ironwood

-- A separate root keeps any diagnostic observations and retained receipts
-- out of the selected deployment's executable checker census.
run_cmd Zcash.Meta.IronwoodAudit.report #[
  ``postNu63, ``lagrangePrefix, ``proofLength_eq, ``Local.InDomain,
  ``Local.supported?, ``Local.check_iff, ``Local.check_unsupported_iff] #[``Local.check]
