module

public import Zcash.Experimental.NU8.Acceptance.LateAction
public import Zcash.Runtime.NU8LateActionKey
import Zcash.Runtime.NU8SpendBatch

namespace Zcash.Experimental.NU8.Acceptance.LateActionCases

open Zcash.Encoding.Fields Zcash.Pools.Orchard.Statement Zcash.Transaction.V7.Shielded
open Zcash.Runtime Zcash.Runtime.NU8Capacity
open LocalActionCheck (InvalidFields variant0)

-- A framed old region with reserved flags stops before decoding any rows.
example {i tx prev msg pool c t verify owner j}
    (selected : LocalActionCheck.select j = .ok (some (.old i tx prev msg pool)))
    (region : tx.region pool = some c) (tail : c.tail = some t)
    (lengths : c.actions.length = t.actionSigs.length) (flags : ¬ t.flags.toNat < pool.rawFlagsBound) :
    LocalActionCheck.run verify owner j = .error .fields :=
  (InvalidFields.wire (.oldFlags region tail lengths flags)).individual selected

-- A successful V7 variant check is not a certificate for the effects header.
example {j : Authorization.Shielded.Job} {p verify owner} (bundle : j.bundle = .protocol p)
    (variants : (p.source.owner.key.typeId == p.pool.typeId && p.source.owner.key.variant == 0 &&
      p.actions.all (fun a => variant0 a.auth) && variant0 p.binding) = true)
    (flags : p.source.body.effects.flags = none) :
    LocalActionCheck.run verify owner (.modern j) = .error .fields := by
  have selected : LocalActionCheck.select (.modern j) = .ok (some (.v7 j)) := by
    simp [LocalActionCheck.select, bundle]
  exact (InvalidFields.wire (.v7MissingFlags bundle variants flags)).individual selected

example {j : Authorization.Shielded.Job} {p f verify owner} (bundle : j.bundle = .protocol p)
    (variants : (p.source.owner.key.typeId == p.pool.typeId && p.source.owner.key.variant == 0 &&
      p.actions.all (fun a => variant0 a.auth) && variant0 p.binding) = true)
    (atFlags : p.source.body.effects.flags = some f) (invalid : ¬ Protocol.FlagsShape p.pool f) :
    LocalActionCheck.runResidual verify owner (.modern j) = .error .fields := by
  have selected : LocalActionCheck.select (.modern j) = .ok (some (.v7 j)) := by
    simp [LocalActionCheck.select, bundle]
  exact (InvalidFields.wire (.v7Flags bundle variants atFlags invalid)).residual selected

example {j : Authorization.Shielded.Job} {p f verify owner} (bundle : j.bundle = .protocol p)
    (variants : (p.source.owner.key.typeId == p.pool.typeId && p.source.owner.key.variant == 0 &&
      p.actions.all (fun a => variant0 a.auth) && variant0 p.binding) = true)
    (atFlags : p.source.body.effects.flags = some f) (shape : Protocol.FlagsShape p.pool f)
    (short : (p.source.body.auth.anchor.extract p.source.owner.authCursor.bytes).size < 32) :
    LocalActionCheck.runResidual verify owner (.modern j) = .error .fields := by
  have selected : LocalActionCheck.select (.modern j) = .ok (some (.v7 j)) := by
    simp [LocalActionCheck.select, bundle]
  exact (InvalidFields.wire (.v7AnchorWidth bundle variants atFlags shape (Nat.ne_of_lt short))).residual selected

-- Width alone is insufficient: this exact 32-byte anchor is at the field modulus.
example {verify owner j site w}
    (selected : LocalActionCheck.select j = .ok (some site)) (original : site.wire = .ok w)
    (anchor : w.anchor.value = pallasQ) : LocalActionCheck.runResidual verify owner j = .error .fields :=
  (InvalidFields.anchor original (by rw [anchor]; exact Nat.lt_irrefl _)).residual selected

-- The sign-only commitment encoding in the second row has no point. The
-- failing branch is fields, not invalidProof or an operational error.
example {verify owner j site w a}
    (selected : LocalActionCheck.select j = .ok (some site)) (original : site.wire = .ok w)
    (row : w.actions[1]? = some a) (malformed : a.effect.cv = BitVec.ofNat 256 (2^255)) :
    LocalActionCheck.run verify owner j = .error .fields := by
  refine (InvalidFields.action original row ?_).individual selected
  rintro ⟨_,_,⟨cv,encoded⟩,_,_⟩
  exact Point.not_decodes_sign_only cv (malformed ▸ encoded)

-- A malformed key in a later row fails the separate owner preflight too,
-- without depending on the aggregate proof or on any signature bytes.
example {g : Parallel.SpendBatch.Group bp} {a}
    (row : g.bundle.actions[1]? = some a) (malformed : a.effect.rk = BitVec.ofNat 256 (2^255)) :
    g.members.all NU8SpendBatch.keyAdmitted = false :=
  (NU8BatchOwner.invalidOriginalKey_iff_preflight g).mpr ⟨1,_,row,fun ⟨p,encoded,_⟩ =>
    Point.not_decodes_sign_only p (malformed ▸ encoded)⟩

-- Identity is canonical as a point but not as a randomized SpendAuth key.
-- The selected owner refuses the second original action without issuing a draw.
example {live : World → Prop} {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {t : NU8BatchOwner.Token bp} {g : Parallel.SpendBatch.Group bp} {s a}
    (io : NU8BatchOwner.LocalOperations live lock t) (session : bp.owner.session = h.session)
    (opened : NU8BatchOwner.Idle lock t .strict s) (alive : live s) (small : g.members.length ≤ 16)
    (row : g.bundle.actions[1]? = some a) (identity : a.effect.rk = 0) :
    At (NU8BatchOwner.runChecked h t g) s (fun a z =>
      a = .error (.rejected (.actionKey g.occurrence .ironwood)) ∧ NU8BatchOwner.Retired lock z ∧
      NU8BatchOwner.ReachedCharges h t g s []) := by
  have invalid : g.InvalidOriginalKey 1 := ⟨_,row,fun ⟨p,encoded,nonidentity⟩ =>
    nonidentity ((Point.decodes_zero_iff p).mp (identity ▸ encoded))⟩
  exact (io.invalidOriginalKey session opened alive small invalid).weaken fun _ _ ⟨_,eq,retired,_,charges,_⟩ =>
    ⟨eq,retired,charges⟩

end Zcash.Experimental.NU8.Acceptance.LateActionCases
