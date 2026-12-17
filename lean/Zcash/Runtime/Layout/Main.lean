module

import Zcash.Runtime.FileWorker
import Zcash.Transaction.Exec

/-- Native BZCQ/BZCR worker entry point. -/
public def main (args : List String) : IO Unit :=
  Zcash.Runtime.FileWorker.mainWith Zcash.Transaction.checkCoinbaseLayout args
