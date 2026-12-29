module

import Zcash.Pools.Sprout.Statement.Ed25519.Encoding
meta import Zcash.Pools.Sprout.Statement.Ed25519.Encoding

open Zcash.Pools.Sprout.Statement.Ed25519

private def coordinates (raw : Nat) : Option (Nat × Nat) :=
  (decode raw).map fun q => (q.x.val, q.y.val)

-- RFC 8032 base point: 58 66 ... 66 on the wire (little endian).
private def baseWord : Nat :=
  0x6666666666666666666666666666666666666666666666666666666666666658

#guard coordinates baseWord == some
  (15112221349535400772501151409588531511454012693041857206046113283949847762202,
   46316835694926478169428394003475163141307993866256225615783033603165251855960)
#guard (decode baseWord).map encode == some baseWord

-- The Zcash Ed25519 decoding rules admit negative zero and unreduced y aliases.
#guard coordinates 1 == some (0, 1)
#guard coordinates (2 ^ 255 + 1) == some (0, 1)
#guard coordinates (2 ^ 255 + p + 1) == some (0, 1)
#guard (decode (2 ^ 255 + p + 1)).map encode == some 1
#guard coordinates (p - 1) == some (0, p - 1)
#guard coordinates (2 ^ 255 + p - 1) == some (0, p - 1)

-- At y = 0 the two roots of -1 give distinct order-four points.
#guard coordinates 0 == some (19681161376707505956807079304988542015446066515923890162744021073123829784752, 0)
#guard coordinates (2 ^ 255 + p) == some
  (38214883241950591754978413199355411911188925816896391856984770930832735035197, 0)

-- y = 2 gives a nonsquare by Euler's criterion, independent of the sign bit.
#guard (decode 2).isNone && (decode (2 ^ 255 + 2)).isNone

-- The largest word is in range: its unreduced low bits give y = 18.
#guard coordinates (2 ^ 256 - 1) == some
  (32940129398315404746814283683329411299423253327511792183769083687777788432325, 18)
-- Do not mask off bits above the 256-bit boundary.
#guard (decode (2 ^ 256)).isNone && (decode (2 ^ 256 + 1)).isNone
