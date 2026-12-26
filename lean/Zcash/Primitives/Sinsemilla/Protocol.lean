module

public import Zcash.Primitives.Sinsemilla.Derivation
public import Zcash.Primitives.Pallas.GroupHash.Ledger

public section

namespace Zcash.Primitives.Sinsemilla

/-- The selected Q, R and every indexed S are the byte-level Pallas
GroupHash calls. This statement has no table or provider premise. -/
theorem protocol : Realization Pallas.GroupHash.hash := ofLedger Pallas.GroupHash.ledger

/-- Both layers of optionality matter: the derivation succeeds even if the
incomplete addition returns mathematical bottom. -/
theorem protocolHash (d : Domain) (msg : BitVec n) (h : n ≤ maxBits) :
    (derivedPoint Pallas.GroupHash.hash d.label msg h).map
      (Option.map Zcash.Pools.Orchard.Statement.Point.extract) = (hash d.label msg).toOption := by
  rw [protocol.point, hashToPoint_eq _ _ h, hash_eq _ _ h]
  rfl

theorem protocolShortCommit (d : Commitment) (r : Zcash.Pools.Orchard.Statement.Scalar)
    (msg : BitVec n) (h : n ≤ maxBits) :
    (derivedCommit Pallas.GroupHash.hash d.label r msg h).map
      (Option.map Zcash.Pools.Orchard.Statement.Point.extract) = (shortCommit d.label r msg).toOption := by
  rw [protocol.commitment, commit_eq _ _ _ h, shortCommit_eq _ _ _ h]
  rfl

end Zcash.Primitives.Sinsemilla
