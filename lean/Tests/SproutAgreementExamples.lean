module

import Zcash.Pools.Sprout.Statement.Agreement

namespace Zcash.Pools.Sprout.Statement

open Zcash.Primitives
open Zcash.Validation.Historical.JoinSplitPlan (ProofInput PublicInputs)

-- A trapdoor-only disagreement suffices: the collision is on the raw full
-- SHA-256 digest, not a truncated commitment or an unpadded block.
example (a : Note) (trapdoor : Zcash.Types.Hash32) (different : a.trapdoor ≠ trapdoor)
    (same : a.commitment = ({a with trapdoor} : Note).commitment) :
    let b : Note := {a with trapdoor}
    a.commitmentMessage ≠ b.commitmentMessage ∧
      (Sha256.hash a.commitmentMessage).val = (Sha256.hash b.commitmentMessage).val := by
  have collision := (Note.eq_or_commitment_collision same).resolve_left
    (fun equal => different (congrArg Note.trapdoor equal))
  exact ⟨collision.distinctMessages, collision.sameDigest⟩

-- Even exact equality of notes does not equate distinct candidate secrets.
-- With authority on both sides, the hypothetical case identifies distinct
-- encoded compression inputs at tag zero and their common address key.
example {p q : PublicInputs} {w v : Witness} (first : Holds p w) (second : Holds q v)
    (same : (w.old 0).note = (v.old 1).note) (different : (w.old 0).secret ≠ (v.old 1).secret) :
    prfHead addrDomain (w.old 0).secret ≠ prfHead addrDomain (v.old 1).secret ∧
      prfAddr (w.old 0).secret 0 = prfAddr (v.old 1).secret 0 := by
  have collision := (first.secret_eq_or_collision second 0 1
    (congrArg Note.addressKey same)).resolve_left different
  exact ⟨collision.distinctHeads, collision.sameAddress⟩

-- Pure statement assignments only: no verifier or extraction is claimed.
-- A PHGR creator and two Groth16 spend statements with distinct anchors may
-- be compared without identifying the three proof revisions or input trees.
example (creator left right : ProofInput) (u w v : Witness) :
    let cp := {creator with revision := .phgr}
    let lp := {left with revision := .groth16, inputs := {left.inputs with anchor := 1}}
    let rp := {right with revision := .groth16, inputs := {right.inputs with anchor := 2}}
    Holds cp.inputs u → Holds lp.inputs w → Holds rp.inputs v →
    (w.old 0).note.commitment = commitmentAt cp.inputs 1 →
    (v.old 1).note.commitment = commitmentAt cp.inputs 1 →
    ¬ SameCreatorCollision (w.old 0) (v.old 1) (u.new 1) →
    lp.inputs.nullifier0 = rp.inputs.nullifier1 := by
  intro cp lp rp created first second firstLeaf secondLeaf noCollision
  exact (first.nullifier_eq_or_opening_collision second created 0 1 1 firstLeaf secondLeaf).resolve_right
    noCollision

end Zcash.Pools.Sprout.Statement
