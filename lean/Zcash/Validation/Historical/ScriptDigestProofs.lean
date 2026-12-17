module

public import Zcash.Validation.Historical.ScriptDigestExec
public import Zcash.Transaction.Digest.V5.StagedProofs
public import Zcash.Transaction.SignatureDigest.V5.RefinementProofs
public import Zcash.Transaction.SignatureDigest.V6.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.ScriptDigest

open Zcash.Primitives.Historical Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch (Request Reply Truthful)
open Zcash.Transaction.Digest.V5.Staged (runM run_success)
open Zcash.Pools.Transparent.Script

attribute [local simp] bind pure throw Except.bind Except.pure Except.map Except.mapError

/-- Different input/trace ordinal pairs cannot reuse a staged request identity. -/
theorem signingRequest_injective {input event input' event' : Nat}
    (same : 4 + (input + event) ^ 2 + input =
      4 + (input' + event') ^ 2 + input') :
    input = input' ∧ event = event' := by
  let s := input + event
  let t := input' + event'
  have si : input ≤ s := by dsimp [s]; omega
  have ti : input' ≤ t := by dsimp [t]; omega
  have sBound : s ^ 2 + input < (s + 1) ^ 2 := by
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] 
    omega
  have tBound : t ^ 2 + input' < (t + 1) ^ 2 := by
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have sums : s = t := by
    by_cases h : s < t
    · have le := Nat.pow_le_pow_left (show s + 1 ≤ t by omega) 2
      change 4 + s ^ 2 + input = 4 + t ^ 2 + input' at same
      omega
    · by_cases h' : t < s
      · have le := Nat.pow_le_pow_left (show t + 1 ≤ s by omega) 2
        change 4 + s ^ 2 + input = 4 + t ^ 2 + input' at same
        omega
      · omega
  change 4 + s ^ 2 + input = 4 + t ^ 2 + input' at same
  have inputs : input = input' := by rw [sums] at same; omega
  exact ⟨inputs, by dsimp [s, t] at sums; omega⟩

theorem messageM_sound (hash : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ req, Truthful hash req (exchange req)) (job txIndex : Nat)
    (tx : ActionAuthorization.TxView) (previous : List Output) (input ordinal : Nat)
    (trial : VM.Trial) (digest : Digest)
    (ok : messageM (m := Id) exchange job txIndex tx previous input ordinal trial = .ok digest) :
    message hash tx previous input trial = .ok digest := by
  cases built : signingTree tx previous input trial with
  | error e => simp [messageM, built] at ok
  | ok node =>
    cases staged : runM (m := Id) exchange (signingScope job txIndex input ordinal tx) node with
    | error e => simp [messageM, built, staged] at ok
    | ok d =>
      have same := run_success hash exchange truth (signingScope job txIndex input ordinal tx) node staged
      simp [messageM, built, staged, same] at ok
      change Except.ok (node.eval hash) = Except.ok digest at ok
      simpa [message, built] using Except.ok.inj ok

private theorem checkFromM_sound (hash : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ req, Truthful hash req (exchange req)) (job txIndex : Nat)
    (tx : ActionAuthorization.TxView) (previous : List Output) (input : Nat)
    (events : List VM.Event) : ∀ ordinal,
    checkFromM (m := Id) exchange job txIndex tx previous input ordinal events = .ok () →
      check hash tx previous input events = .ok () := by
  induction events with
  | nil => simp [checkFromM, check]
  | cons event rest ih =>
    intro ordinal passed
    cases event with
    | attempt candidate => exact ih (ordinal + 1) passed
    | hash site algorithm bytes output => exact ih (ordinal + 1) passed
    | verify trial digest result =>
      cases computed : messageM (m := Id) exchange job txIndex tx previous input ordinal trial with
      | error e => simp [checkFromM, computed] at passed
      | ok d =>
        cases compared : compare d digest with
        | error e => simp [checkFromM, computed, compared] at passed
        | ok u =>
          cases u
          have source := messageM_sound hash exchange truth job txIndex tx previous input ordinal trial d computed
          have tail := ih (ordinal + 1) (by simpa [checkFromM, computed, compared] using passed)
          simp [check, source, compared, tail]

theorem checkM_sound (hash : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ req, Truthful hash req (exchange req)) (job txIndex : Nat)
    (tx : ActionAuthorization.TxView) (previous : List Output) (input : Nat)
    (events : List VM.Event)
    (passed : checkM (m := Id) exchange job txIndex tx previous input events = .ok ()) :
    check hash tx previous input events = .ok () :=
  checkFromM_sound hash exchange truth job txIndex tx previous input events 0 passed

theorem check_member {hash tx previous input events trial digest result}
    (passed : check hash tx previous input events = .ok ())
    (member : VM.Event.verify trial digest result ∈ events) :
    ∃ d, message hash tx previous input trial = .ok d ∧ d.val = digest := by
  induction events with
  | nil => simp at member
  | cons event rest ih =>
    cases event with
    | attempt candidate =>
      have later : VM.Event.verify trial digest result ∈ rest := by
        rcases List.mem_cons.mp member with impossible | later
        · cases impossible
        · exact later
      exact ih passed later
    | hash site algorithm bytes output =>
      have later : VM.Event.verify trial digest result ∈ rest := by
        rcases List.mem_cons.mp member with impossible | later
        · cases impossible
        · exact later
      exact ih passed later
    | verify t bytes b =>
      cases computed : message hash tx previous input t with
      | error e => simp [check, computed] at passed
      | ok d =>
        cases compared : compare d bytes with
        | error e => simp [check, computed, compared] at passed
        | ok u =>
          cases u
          have tail : check hash tx previous input rest = .ok () := by simpa [check, computed, compared] using passed
          rcases List.mem_cons.mp member with same | later
          · cases same
            exact ⟨d, computed, by simpa [compare] using compared⟩
          · exact ih tail later

theorem message_spec {hash tx previous input trial d}
    (wire : tx.Wire) (computed : message hash tx previous input trial = .ok d) :
    DigestSpec hash tx previous input trial d.val := by
  have suffix : trial.candidate.operand = trial.der.push trial.tag := by
    by_cases h : trial.candidate.operand = trial.der.push trial.tag
    · exact h
    · cases tx <;> simp [message, signingTree, h] at computed
  cases tx with
  | v5 view =>
    cases built : Zcash.Transaction.SignatureDigest.V5.tree view (context previous input trial) with
    | error e => simp [message, signingTree, suffix, built] at computed
    | ok node =>
      have equal : node.eval hash = d := by simpa [message, signingTree, suffix, built] using computed
      subst d
      refine ⟨suffix, _, rfl, ?_⟩
      apply (Zcash.Transaction.SignatureDigest.V5.digest_independent_iff hash _ wire _).mp
      simp [Zcash.Transaction.SignatureDigest.V5.digest, built]
  | v6 view =>
    cases built : Zcash.Transaction.SignatureDigest.V6.tree view (context previous input trial) with
    | error e => simp [message, signingTree, suffix, built] at computed
    | ok node =>
      have equal : node.eval hash = d := by simpa [message, signingTree, suffix, built] using computed
      subst d
      refine ⟨suffix, _, rfl, ?_⟩
      apply (Zcash.Transaction.SignatureDigest.V6.digest_independent_iff hash _ wire _).mp
      simp [Zcash.Transaction.SignatureDigest.V6.digest, built]

theorem check_sound {hash tx previous input events trial digest result}
    (wire : tx.Wire) (passed : check hash tx previous input events = .ok ())
    (member : VM.Event.verify trial digest result ∈ events) :
    DigestSpec hash tx previous input trial digest := by
  obtain ⟨d, computed, same⟩ := check_member passed member
  rw [← same]
  exact message_spec wire computed

/-- On original views the independent ZIP relation suffices to build the
requested message. No predicate about a native signing callback is required. -/
theorem message_complete {hash tx previous input trial bytes}
    (wire : tx.Wire) (legal : DigestSpec hash tx previous input trial bytes) :
    ∃ d, message hash tx previous input trial = .ok d ∧ d.val = bytes := by
  obtain ⟨suffix, d, same, source⟩ := legal
  refine ⟨d, ?_, same⟩
  cases tx with
  | v5 view =>
    have built := (Zcash.Transaction.SignatureDigest.V5.digest_independent_iff hash
      (context previous input trial) wire ⟨d⟩).mpr source
    cases tree : Zcash.Transaction.SignatureDigest.V5.tree view (context previous input trial) <;>
      simp [Zcash.Transaction.SignatureDigest.V5.digest, tree] at built
    simpa [message, signingTree, suffix, tree] using built
  | v6 view =>
    have built := (Zcash.Transaction.SignatureDigest.V6.digest_independent_iff hash
      (context previous input trial) wire ⟨d⟩).mpr source
    cases tree : Zcash.Transaction.SignatureDigest.V6.tree view (context previous input trial) <;>
      simp [Zcash.Transaction.SignatureDigest.V6.digest, tree] at built
    simpa [message, signingTree, suffix, tree] using built

theorem check_complete {hash tx previous input events} (wire : tx.Wire)
    (legal : ∀ t d b, VM.Event.verify t d b ∈ events → DigestSpec hash tx previous input t d) :
    check hash tx previous input events = .ok () := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    have later := ih fun _ _ _ mem => legal _ _ _ (List.mem_cons_of_mem _ mem)
    cases event with
    | attempt _ | hash _ _ _ _ => exact later
    | verify t d b =>
      obtain ⟨computed, built, same⟩ := message_complete wire (legal t d b List.mem_cons_self)
      simp [check, built, compare, same, later]

/-- The old request predicate is instantiated by the exact indexed trace
itself. There is no separate Script-check hypothesis. -/
theorem faithful_v5 {hash view previous input events ordinal trial digest result}
    (wire : (ActionAuthorization.TxView.v5 view).Wire)
    (passed : check hash (.v5 view) previous input events = .ok ())
    (atEvent : events[ordinal]? = some (.verify trial digest result)) :
    V5SignatureDigest.FaithfulTransparentRequest (v5Occurrence events ordinal view input)
      view (v5Request input trial) := by
  have source := check_sound wire passed (List.mem_of_getElem? atEvent)
  exact ⟨rfl, source.1, rfl, rfl, trial, digest, result, atEvent, rfl, rfl⟩

theorem faithful_v6 {hash view previous input events ordinal trial digest result raw txIndex}
    (wire : (ActionAuthorization.TxView.v6 view).Wire)
    (passed : check hash (.v6 view) previous input events = .ok ())
    (atEvent : events[ordinal]? = some (.verify trial digest result)) :
    V6SignatureDigest.FaithfulTransparentRequest (v6Occurrence events ordinal raw txIndex input)
      raw txIndex (v6Request input ordinal trial) := by
  have source := check_sound wire passed (List.mem_of_getElem? atEvent)
  exact ⟨rfl, source.1, rfl, rfl, rfl, rfl, trial, digest, result, atEvent, rfl, rfl⟩

end Zcash.Validation.Historical.ScriptDigest
