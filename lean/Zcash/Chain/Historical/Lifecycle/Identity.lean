module

public import Zcash.Chain.Historical.Witness.Proofs

@[expose] public section

namespace Zcash.Chain.Historical.Lifecycle

open Zcash.Types Zcash.Validation.Historical ShieldedHistory ShieldedEvents
open Zcash.Pools.Orchard.Statement
open ActionAuthorization (Pool)
open CheckedHistory (AcceptedOccurrence)

/-- The expanded recipient, both randomness components and the effective NoteCommit
trapdoor. The witness retains the original 255 bits; the operation uses their residue.
Neither an incoming viewing key nor a nullifier key is a field of an output. -/
structure Opening where
  base : NonidentityPoint
  transmission : NonidentityPoint
  value : UInt64
  rho : BaseField
  psi : BaseField
  randomness : Scalar
  deriving DecidableEq

def old (w : AuxiliaryInputs) : Opening :=
  ⟨w.oldBase, w.oldTransmission, w.oldValue, w.rhoOld, w.psiOld, w.rcmOld.toScalar⟩

def created (i : PublicInputs) (w : AuxiliaryInputs) : Opening :=
  ⟨w.newBase, w.newTransmission, w.newValue, i.nullifier, w.psiNew, w.rcmNew.toScalar⟩

def Opening.commit (note : Opening) (p : Primitives) : Option Point :=
  p.sinsemillaCommit "z.cash:Orchard-NoteCommit" note.randomness
    (noteCommitInput note.base.val note.transmission.val note.value note.rho note.psi)

/-- Failures are local to the two actual openings. In particular a difference in
points is distinct from a difference of openings giving the same point. -/
inductive OpeningFailure (p : Primitives) (i : PublicInputs) (creator spender : AuxiliaryInputs) : Prop where
  | oldException : spender.oldCommitment p = none → OpeningFailure p i creator spender
  | newException : (created i creator).commit p = none → OpeningFailure p i creator spender
  | differentPoint (point : Point) : (created i creator).commit p = some point →
      spender.oldCommitment p = some spender.cmOld → point.extract = spender.cmOld.extract →
      point ≠ spender.cmOld → OpeningFailure p i creator spender
  | differentOpening : (created i creator).commit p = some spender.cmOld →
      spender.oldCommitment p = some spender.cmOld → created i creator ≠ old spender →
      OpeningFailure p i creator spender

variable {g : GroupOps} {p : Primitives} {i j : PublicInputs} {a b : AuxiliaryInputs}

/-- Different historical revisions are allowed. Equality of x alone never
licenses the substitution of either a point or an opening. -/
theorem opening_or_failure {r t} (creator : ActionRelation g p r i a)
    (spender : ActionRelation g p t j b) (sameX : i.cmx = b.cmOld.extract) :
    (created i a = old b ∧ b.oldCommitment p = some b.cmOld ∧ b.rhoOld = i.nullifier) ∨
    OpeningFailure p i a b := by
  rcases spender.oldNoteCommitmentIntegrity with valid | escape
  · cases h : (created i a).commit p with
    | none => exact .inr (.newException h)
    | some point =>
      have eq := creator.newNoteCommitmentIntegrity
      change ((created i a).commit p).map Point.extract = some i.cmx ∨
        ((created i a).commit p).map Point.extract = none at eq
      simp only [h, Option.map_some, Option.some.injEq, reduceCtorEq, or_false] at eq
      by_cases pointEq : point = b.cmOld
      · subst point
        by_cases noteEq : created i a = old b
        · exact .inl ⟨noteEq, valid, congrArg Opening.rho noteEq.symm⟩
        · exact .inr (.differentOpening h valid noteEq)
      · exact .inr (.differentPoint point h valid (eq.trans sameX) pointEq)
  · exact .inr (.oldException escape)

/-- Exactly the arguments of the nullifier formula, including the full point. -/
structure Preimage where
  nk : BaseField
  rho : BaseField
  psi : BaseField
  cm : Point
  deriving DecidableEq

def preimage (w : AuxiliaryInputs) : Preimage := ⟨w.nk, w.rhoOld, w.psiOld, w.cmOld⟩

def Preimage.key (x : Preimage) (g : GroupOps) (p : Primitives) : Hash32 :=
  encodeBase (p.deriveNullifier g x.nk x.rho x.psi x.cm)

theorem same_nullifier {r t} (first : ActionRelation g p r i a) (second : ActionRelation g p t j b)
    (eq : preimage a = preimage b) : i.nullifier = j.nullifier := by
  rw [first.nullifierIntegrity, second.nullifierIntegrity]
  exact congrArg (fun x : Preimage => p.deriveNullifier g x.nk x.rho x.psi x.cm) eq

theorem same_preimage {r t} (first : ActionRelation g p r i a) (second : ActionRelation g p t j b)
    (defined : a.oldCommitment p ≠ none) (note : old a = old b) (authority : a.nk = b.nk) :
    preimage a = preimage b := by
  have commits : a.oldCommitment p = b.oldCommitment p := congrArg (fun n : Opening => n.commit p) note
  have cm := Option.some.inj (((first.oldNote_of_nonexceptional defined).symm.trans commits).trans
    (second.oldNote_of_nonexceptional (commits ▸ defined)))
  change Preimage.mk a.nk (old a).rho (old a).psi a.cmOld = preimage b
  rw [authority, cm, note]
  rfl

/-- Position in the accepted pool stream, not the old note's Merkle index. -/
structure UseAt (g : GroupOps) (p : Primitives) (pool : Pool) (xs : List AcceptedOccurrence)
    (index : Nat) (w : AuxiliaryInputs) : Prop where
  original : ∃ (event : Event) (revision : Zcash.Pools.Orchard.Historical.CircuitRevision) (inputs : PublicInputs),
    (events pool xs)[index]? = some event ∧
    decodeBase event.action.nullifier = some inputs.nullifier ∧ ActionRelation g p revision inputs w

variable {pool : Pool} {xs : List AcceptedOccurrence} {m n : Nat} {s : State}

theorem UseAt.key (use : UseAt g p pool xs m a) :
    ((events pool xs).map fun e => e.action.nullifier)[m]? = some ((preimage a).key g p) := by
  obtain ⟨event, _, inputs, found, nf, relation⟩ := use.original
  have raw : event.action.nullifier = encodeBase inputs.nullifier := by
    apply BitVec.eq_of_toNat_eq
    exact ((decodeBase_eq_some_iff _ _).mp nf).trans (encodeBase_value _).symm
  rw [List.getElem?_map, found, Option.map_some, raw, relation.nullifierIntegrity]
  rfl

theorem UseAt.extend (use : UseAt g p pool xs m a) (more : List AcceptedOccurrence) :
    UseAt g p pool (xs ++ more) m a := by
  obtain ⟨event, rev, inputs, found, nf, rel⟩ := use.original
  refine ⟨event, rev, inputs, ?_, nf, rel⟩
  rw [events, List.flatMap_append]
  change (events pool xs ++ events pool more)[m]? = some event
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]

/-- Two concrete accepted insertions in one pool and connected history cannot
have the same actual preimage, even within a single transaction. -/
theorem exclude_repeat (inventory : Inventory pool xs s) (first : UseAt g p pool xs m a)
    (second : UseAt g p pool xs n b) (same : preimage a = preimage b) : m = n := by
  have key := first.key
  rw [same] at key
  exact (inventory.unique.getElem?_inj (List.getElem?_eq_some_iff.mp key).1).mp (key.trans second.key.symm)

/-- Authority consistency is separate from the note opening. It is not a
consequence of the signature equation, a key sign convention or equal cmx. -/
theorem exclude_same_note (inventory : Inventory pool xs s) (first : UseAt g p pool xs m a)
    (second : UseAt g p pool xs n b) (defined : a.oldCommitment p ≠ none)
    (note : old a = old b) (authority : a.nk = b.nk) : m = n := by
  obtain ⟨_, _, _, _, _, ra⟩ := first.original
  obtain ⟨_, _, _, _, _, rb⟩ := second.original
  exact exclude_repeat inventory first second (same_preimage ra rb defined note authority)

/-- Persist through every actual forward extension, including an MMR reset. -/
theorem persisted {h : Branch.Interpreters} {base tip : Branch.Path} {edges : List Branch.Edge}
    (certified : Branch.Certified h base) (forward : Branch.Extension h base edges tip)
    {event : Event} (atBase : (events pool (Branch.occurrences base))[m]? = some event) :
    (events pool (Branch.occurrences tip))[m]? = some event ∧
    (poolState pool tip.state).nullifiers[event.action.nullifier]? = some event.action.nullifier ∧
    ∀ index (other : Event), (events pool (Branch.occurrences tip))[index]? = some other →
      other.action.nullifier = event.action.nullifier → index = m := by
  have here : (events pool (Branch.occurrences tip))[m]? = some event := by
    rw [Witness.Observer.extension_occurrences forward, events, List.flatMap_append]
    change (events pool (Branch.occurrences base) ++ events pool (edges.map Branch.occurrence))[m]? = some event
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atBase).1]
  have inventory := ((forward.history certified).inventories.2 pool)
  have present := (inventory.nullifiers.contains_iff event.action.nullifier).mpr
    (List.mem_map_of_mem (f := fun e => e.action.nullifier) (List.mem_of_getElem? here))
  obtain ⟨_, _, _, _, _, only⟩ := inventory.nullifier_origin present
  exact ⟨here, present, fun i e selected same => (only i e selected same).trans (only m event here rfl).symm⟩

end Zcash.Chain.Historical.Lifecycle
