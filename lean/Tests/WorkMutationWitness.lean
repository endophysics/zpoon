module

public meta import Zcash.Chain.Historical.PreferenceExec

@[expose] public section

namespace Zcash.Chain.Historical.Selection

-- Component inputs are exact mathematical totals and reception ordinals, not
-- claims that these pairs are accepted histories.
def witnessWork (p : Nat × Nat) := p.1
def witnessRank (p : Nat × Nat) := p.2

#guard choose witnessWork witnessRank [(10, 4), (9, 1)] == some (10, 4)
#guard choose witnessWork witnessRank [(8, 7), (8, 2)] == some (8, 2)
#guard choose witnessWork witnessRank [(8, 2), (8, 7)] == some (8, 2)
#guard choose witnessWork witnessRank [(2^256 + 3, 5), (2^256 - 1, 1)] == some (2^256 + 3, 5)

end Zcash.Chain.Historical.Selection
