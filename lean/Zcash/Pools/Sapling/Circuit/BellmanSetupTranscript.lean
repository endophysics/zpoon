module

public import Zcash.Pools.Sapling.Circuit.BellmanSetupUpdate
public import Zcash.Primitives.Blake2b512.Proofs

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.BellmanSetupTranscript

open R1CS BellmanSetupPairing BellmanSetupUpdate
open Zcash.Primitives Zcash.Primitives.Groth16
open EthLib.Cryptography.Bls (G1 G2)

structure Record where
  deltaAfter : G1
  s : G1
  sDelta : G1
  rDelta : G2
  transcript : ByteArray
  bytes : ByteArray
  deltaValid : G1.Valid deltaAfter ∧ deltaAfter.inSubgroup = true
  sValid : G1.Valid s ∧ s.inSubgroup = true
  sDeltaValid : G1.Valid sDelta ∧ sDelta.inSubgroup = true
  rDeltaValid : G2.Valid rDelta ∧ G2.inSubgroup rDelta = true

def frame (historyBytes : ByteArray) (r : Record) : ByteArray :=
  historyBytes ++ KeyWire.encodeG1 r.s ++ KeyWire.encodeG1 r.sDelta

def digest (bytes : ByteArray) : ByteArray := Blake2b512.unpersonalized bytes |>.val

theorem digest_eq_model (bytes : ByteArray) :
    digest bytes = (Blake2b512.Model.hash Blake2b512.zeroPersonalization bytes).val := by
  exact congrArg Subtype.val (Blake2b512.hash_eq_model _ _)

/-- Independent replay relation. The next prefix contains the entire previous
    original record, not its response digest, and the previous delta is the
    point at that record's actual index. -/
inductive Linked (challenge : ByteArray → Option G2) : ByteArray → G1 → List Record → G1 → Prop
  | nil : Linked challenge historyBytes prev [] prev
  | cons {r : Record} {historyBytes prev rs last rc} :
      r.transcript = (Blake2b512.Model.hash Blake2b512.zeroPersonalization (frame historyBytes r)).val →
      challenge r.transcript = some rc →
      Transition prev r.deltaAfter r.s r.sDelta rc r.rDelta →
      Linked challenge (historyBytes ++ r.bytes) r.deltaAfter rs last →
      Linked challenge historyBytes prev (r :: rs) last

inductive Error where
  | transcript (index : Nat)
  | transition (index : Nat)
  | challengeUnavailable (index : Nat)
  deriving Repr

structure Checked (challenge : ByteArray → Option G2) (historyBytes : ByteArray)
    (prev : G1) (rs : List Record) where
  last : G1
  lastFinite : ∃ δ : Fr, δ ≠ 0 ∧ Rep1 last δ
  linked : Linked challenge historyBytes prev rs last

/-- Checked finite cumulative delta. `hprev` is produced by each preceding
    update (and by the standard generator at the public entrypoint). -/
@[no_expose] def replay (challenge : ByteArray → Option G2)
    (admission : ∀ {h p}, challenge h = some p → G2.Valid p ∧ G2.inSubgroup p = true)
    (eval : Evaluator) (index : Nat) (historyBytes : ByteArray)
    (prev : G1) (hprev : ∃ δ : Fr, δ ≠ 0 ∧ Rep1 prev δ) (rs : List Record) :
    Except Error (Checked challenge historyBytes prev rs) :=
  match rs with
  | [] => .ok ⟨prev, hprev, .nil⟩
  | r :: rs => do
    if ht : r.transcript = digest (frame historyBytes r) then
      match hgen : challenge r.transcript with
      | none => throw (.challengeUnavailable index)
      | some rc =>
        if ok : checkTransition prev r.deltaAfter r.s r.sDelta rc r.rDelta eval = true then
          have facts : (∃ δ : Fr, δ ≠ 0 ∧ Rep1 r.deltaAfter δ) ∧
              Transition prev r.deltaAfter r.s r.sDelta rc r.rDelta := by
            obtain ⟨δ, dn, hd⟩ := hprev
            obtain ⟨ρ, rn, rnext, step⟩ := checkTransition_sound hd r.deltaValid r.sValid r.sDeltaValid
              (admission hgen) r.rDeltaValid ok
            exact ⟨⟨δ * ρ, mul_ne_zero dn rn, rnext⟩, step⟩
          let rest ← replay challenge admission eval (index + 1) (historyBytes ++ r.bytes) r.deltaAfter facts.1 rs
          return ⟨rest.last, rest.lastFinite,
            .cons (ht.trans (digest_eq_model _)) hgen facts.2 rest.linked⟩
        else throw (.transition index)
    else throw (.transcript index)

@[no_expose] def fromUnit (challenge : ByteArray → Option G2)
    (admission : ∀ {h p}, challenge h = some p → G2.Valid p ∧ G2.inSubgroup p = true)
    (csHash : ByteArray) (rs : List Record) (eval : Evaluator := .lean) :
    Except Error (Checked challenge csHash G1.generator rs) :=
  replay challenge admission eval 0 csHash G1.generator ⟨1, one_ne_zero, gen1⟩ rs

end Zcash.Pools.Sapling.Circuit.BellmanSetupTranscript
