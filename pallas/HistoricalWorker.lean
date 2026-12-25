module

import ZpoonPallas.Historical
import ZpoonPallas.Historical.Transport
meta import ZpoonPallas.Historical
meta import ZpoonPallas.Historical.Transport

/-- JSONL preflight, then exact SDK report confirmation on the same original input. -/
public def main : IO Unit :=
  ZpoonPallas.Historical.Transport.serve fun raw era job span => ZpoonPallas.Historical.preflight raw era job span
