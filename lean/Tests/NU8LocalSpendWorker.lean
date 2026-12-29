module

import Zcash.Runtime.NU8SpendBatch
meta import Zcash.Runtime.NU8SpendBatch

/-- JSONL actor for the opt-in owned SpendAuth comparison. -/
public def main : IO Unit := Zcash.Runtime.NU8SpendBatch.serve
