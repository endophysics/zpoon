module

import Zcash.Validation.Historical.Pallas
import Zcash.Runtime.Historical.Pallas.Transport
meta import Zcash.Validation.Historical.Pallas
meta import Zcash.Runtime.Historical.Pallas.Transport

/-- JSONL preflight, then exact SDK report confirmation on the same original input. -/
public def main : IO Unit :=
  Zcash.Runtime.Historical.Pallas.Transport.serve fun raw era job span => Zcash.Validation.Historical.Pallas.preflight raw era job span
