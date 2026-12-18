module

import Zcash.Runtime.Historical.BranchProbe
meta import Zcash.Runtime.Historical.BranchProbe

public def main : List String → IO UInt32 := Zcash.Runtime.Historical.BranchProbe.run
