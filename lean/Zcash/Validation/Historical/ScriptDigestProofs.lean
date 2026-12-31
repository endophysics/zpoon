module

public import Zcash.Validation.Historical.ScriptDigestExec
public import Zcash.Transaction.Digest.V5.StagedProofs
public import Zcash.Transaction.SignatureDigest.Sprout.WireBounds
public import Zcash.Transaction.SignatureDigest.Sprout.NoninterferenceProofs
public import Zcash.Transaction.SignatureDigest.ScriptZipProofs
public import Zcash.Transaction.SignatureDigest.V5.RefinementProofs
public import Zcash.Transaction.SignatureDigest.V6.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.ScriptDigest

open Zcash.Primitives.Historical Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch (Request Reply Truthful)
open Zcash.Transaction.Digest.V5.Staged (runM run_success runSelectedM_eq run_truthful within_required)
open Zcash.Pools.Transparent.Script
open Zcash.Transaction.SignatureDigest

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

theorem messageM_modern [Monad m] (exchange : List Request → m (List Reply))
    (job txIndex : Nat) (tx : TxView) (previous : List Output) (input ordinal : Nat)
    (trial : VM.Trial) {node} (built : plan tx previous input trial = .ok (.modern node)) :
    messageM exchange job txIndex tx previous input ordinal trial = (do
      let answer ← Zcash.Transaction.Digest.V5.Staged.runSelectedM exchange
        (signingScope job txIndex input ordinal tx) node
      pure ((answer.map Demand.ready).mapError Error.schedule)) := by
  simp only [messageM, built]

theorem messageM_modern_complete (hash : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ req, Truthful hash req (exchange req)) (job txIndex : Nat)
    (tx : TxView) (previous : List Output) (input ordinal : Nat) (trial : VM.Trial)
    {node} (built : plan tx previous input trial = .ok (.modern node)) :
    messageM (m := Id) exchange job txIndex tx previous input ordinal trial =
      .ok (.ready (node.eval hash)) := by
  have ran := run_truthful hash exchange truth (signingScope job txIndex input ordinal tx)
    node (within_required node)
  simp [messageM_modern (m := Id) exchange job txIndex tx previous input ordinal trial built,
    runSelectedM_eq, ran]

theorem messageM_sound (hash : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ req, Truthful hash req (exchange req)) (job txIndex : Nat)
    (tx : TxView) (previous : List Output) (input ordinal : Nat) (trial : VM.Trial) (d : Demand)
    (ok : messageM (m := Id) exchange job txIndex tx previous input ordinal trial = .ok d) :
    message hash tx previous input trial = .ok d := by
  cases built : plan tx previous input trial with
  | error e => simp [messageM, built] at ok
  | ok request =>
    cases request with
    | sprout bytes =>
      simp [messageM, built] at ok
      simpa [message, built] using (Except.ok.inj ok)
    | modern node =>
      have same := messageM_modern_complete hash exchange truth job txIndex tx previous input ordinal trial built
      rw [same] at ok
      simpa [message, built] using (Except.ok.inj ok)
    | zip v ctx =>
      cases staged : ScriptZip.digestM (m := Id) exchange job txIndex (signingRequest input ordinal) v ctx with
      | error e => simp [messageM, built, staged] at ok
      | ok digest =>
        have same := ScriptZip.digestM_sound hash exchange truth job txIndex _ v ctx digest staged
        simp [messageM, built, staged] at ok
        simpa [message, built, same] using (Except.ok.inj ok)

private theorem checkFromM_sound (hash : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ req, Truthful hash req (exchange req)) (job txIndex : Nat)
    (tx : TxView) (previous : List Output) (input : Nat) (events : List VM.Event) :
    ∀ ordinal signing,
    checkFromM (m := Id) exchange job txIndex tx previous input ordinal events signing = .ok () →
      check hash tx previous input events signing = .ok () := by
  induction events with
  | nil => intro ordinal signing; cases signing <;> simp [checkFromM, check]
  | cons event rest ih =>
    intro ordinal signing passed
    cases event with
    | attempt _ | hash _ _ _ _ => exact ih (ordinal + 1) signing passed
    | verify trial digest result =>
      cases computed : messageM (m := Id) exchange job txIndex tx previous input ordinal trial with
      | error e => simp [checkFromM, computed] at passed
      | ok d =>
        cases compared : consume trial digest signing d with
        | error e => simp [checkFromM, computed, compared] at passed
        | ok tail =>
          have source := messageM_sound hash exchange truth job txIndex tx previous input ordinal trial d computed
          have later := ih (ordinal + 1) tail (by simpa [checkFromM, computed, compared] using passed)
          simp [check, source, compared, later]

theorem checkM_sound (hash : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ req, Truthful hash req (exchange req)) (job txIndex : Nat)
    (tx : TxView) (previous : List Output) (input : Nat) (events signing : List VM.Event)
    (passed : checkM (m := Id) exchange job txIndex tx previous input events signing = .ok ()) :
    check hash tx previous input events signing = .ok () :=
  checkFromM_sound hash exchange truth job txIndex tx previous input events 0 signing passed

private theorem zip_wire {v b} (h : (TxView.zip v b).Wire) : v.Wire := by
  cases v <;> exact h

private theorem signingBounds {view input} {trial : VM.Trial} {coin} (wire : (TxView.sprout view).Wire)
    (size : trial.candidate.site.program.size ≤ 10000) :
    Sprout.Bounds view (target 0 input trial coin) :=
  Sprout.bounds_of_wire_script_limit wire size

/-- All four schedules refine field relations; only the primitive meanings
are parameters. In particular no ScriptContextFidelity is supplied. -/
theorem message_iff {hash p} {tx : TxView} {previous input trial bytes} (wire : tx.Wire) :
    (∃ d, message hash tx previous input trial = .ok d ∧ d.value p = bytes) ↔
      DigestSpec hash p tx previous input trial bytes := by
  by_cases suffix : trial.candidate.operand = trial.der.push trial.tag
  · cases tx with
    | sprout view =>
      cases coin : previous[input]? with
      | none => simp [message, plan, suffix, coin, DigestSpec]
      | some c =>
        constructor
        · rintro ⟨d, built, eq⟩
          by_cases bounds : trial.candidate.site.program.size ≤ 10000
          · cases pre : Sprout.preimage view (target 0 input trial c) with
            | error e => simp [message, plan, suffix, coin, bounds, pre] at built
            | ok raw =>
              have same : Demand.sha256d raw = d := by simpa [message, plan, suffix, coin, bounds, pre] using built
              subst d
              exact ⟨suffix, c, raw, coin, bounds, (Sprout.preimage_iff (signingBounds wire bounds)).mp pre, eq.symm⟩
          · simp [message, plan, suffix, coin, bounds] at built
        · rintro ⟨_, x, raw, atCoin, bounds, source, eq⟩
          have pre := (Sprout.preimage_iff (signingBounds (coin := x) (input := input) wire bounds)).mpr source
          exact ⟨.sha256d raw, by simp [message, plan, suffix, atCoin, bounds, pre], eq.symm⟩
    | zip view b =>
      cases coin : previous[input]? with
      | none => simp [message, plan, suffix, coin, DigestSpec]
      | some c =>
        constructor
        · rintro ⟨d, built, eq⟩
          cases computed : ScriptZip.digest hash view (target b input trial c) with
          | error e => simp [message, plan, suffix, coin, computed] at built
          | ok digest =>
            have same : Demand.ready digest = d := by simpa [message, plan, suffix, coin, computed] using built
            subst d
            exact ⟨suffix, c, digest, coin, eq, (ScriptZip.digest_iff _ _ _ (zip_wire wire) _).mp computed⟩
        · rintro ⟨_, x, d, atCoin, eq, source⟩
          have computed := (ScriptZip.digest_iff hash view (target b input trial x) (zip_wire wire) d).mpr source
          exact ⟨.ready d, by simp [message, plan, suffix, atCoin, computed], eq⟩
    | v5 view =>
      have iff := Zcash.Transaction.SignatureDigest.V5.digest_independent_iff hash
        (context previous input trial) wire
      simp only [DigestSpec, suffix, true_and]
      simp only [← iff]
      cases tree : V5.tree view (context previous input trial) <;>
        simp [V5.digest, message, plan, suffix, tree, Demand.value, Subtype.ext_iff]
      rename_i node
      rintro rfl
      exact (node.eval hash).property
    | v6 view =>
      have iff := Zcash.Transaction.SignatureDigest.V6.digest_independent_iff hash
        (context previous input trial) wire
      simp only [DigestSpec, suffix, true_and]
      simp only [← iff]
      cases tree : V6.tree view (context previous input trial) <;>
        simp [V6.digest, message, plan, suffix, tree, Demand.value, Subtype.ext_iff]
      rename_i node
      rintro rfl
      exact (node.eval hash).property
  · simp [message, plan, suffix, DigestSpec]

private theorem consumed {p : VM.Primitives} {t bytes signing d rest}
    (truth : ∀ e ∈ signing, VM.Meaning p e) (ok : consume t bytes signing d = .ok rest) :
    d.value p = bytes ∧ ∀ e ∈ rest, VM.Meaning p e := by
  cases d with
  | ready digest =>
    simp only [consume] at ok
    split at ok
    · cases ok
      exact ⟨by assumption, truth⟩
    · contradiction
  | sha256d preimage =>
    cases signing with
    | nil => contradiction
    | cons h tail =>
      simp only [consume] at ok
      split at ok
      · rename_i same
        cases ok
        have first := truth h List.mem_cons_self
        rw [same.1] at first
        exact ⟨Eq.symm first, fun e m => truth e (List.mem_cons_of_mem _ m)⟩
      · contradiction

theorem check_sound {hash p tx previous input events signing trial digest result}
    (wire : tx.Wire) (passed : check hash tx previous input events signing = .ok ())
    (truth : ∀ e ∈ signing, VM.Meaning p e)
    (member : VM.Event.verify trial digest result ∈ events) :
    DigestSpec hash p tx previous input trial digest := by
  induction events generalizing signing with
  | nil => simp at member
  | cons event rest ih =>
    cases event with
    | attempt _ | hash _ _ _ _ => exact ih passed truth (by simpa using member)
    | verify t bytes b =>
      cases computed : message hash tx previous input t with
      | error e => simp [check, computed] at passed
      | ok d =>
        cases compared : consume t bytes signing d with
        | error e => simp [check, computed, compared] at passed
        | ok tail =>
          obtain ⟨same, laterTruth⟩ := consumed truth compared
          rcases List.mem_cons.mp member with sameEvent | later
          · cases sameEvent; exact (message_iff wire).mp ⟨d, computed, same⟩
          · exact ih (by simpa [check, computed, compared] using passed) laterTruth later

/-- Source-valid demands construct the exact stream of signing hashes;
no pre-existing successful digest execution or transport is assumed. -/
theorem check_complete {hash p tx previous input events} (wire : tx.Wire)
    (legal : ∀ t d b, VM.Event.verify t d b ∈ events → DigestSpec hash p tx previous input t d) :
    ∃ signing, check hash tx previous input events signing = .ok () ∧
      ∀ e ∈ signing, VM.Meaning p e := by
  induction events with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons event rest ih =>
    obtain ⟨signing, later, truthful⟩ := ih fun _ _ _ mem => legal _ _ _ (List.mem_cons_of_mem _ mem)
    cases event with
    | attempt _ | hash _ _ _ _ => exact ⟨signing, later, truthful⟩
    | verify t d b =>
      obtain ⟨demand, built, same⟩ := (message_iff wire).mpr (legal t d b List.mem_cons_self)
      subst d
      cases demand with
      | ready digest => exact ⟨signing, by simp [check, built, consume, Demand.value, later], truthful⟩
      | sha256d bytes =>
        let h := p.hash .hash256 bytes
        refine ⟨.hash t.candidate.site .hash256 bytes h.val :: signing, ?_, ?_⟩
        · have width : h.val.size = 32 := h.property
          simp [check, built, consume, Demand.value, ← show h = p.hash .hash256 bytes from rfl, width, later]
        · intro e mem
          rcases List.mem_cons.mp mem with rfl | m
          · rfl
          · exact truthful e m

/-- The old request predicate is instantiated by the exact indexed trace
itself. There is no separate Script-check hypothesis. -/
theorem faithful_v5 (p : VM.Primitives) {hash view previous input events ordinal trial digest result}
    (wire : (TxView.v5 view).Wire)
    (passed : check hash (.v5 view) previous input events [] = .ok ())
    (atEvent : events[ordinal]? = some (.verify trial digest result)) :
    V5SignatureDigest.FaithfulTransparentRequest (v5Occurrence events ordinal view input)
      view (v5Request input trial) := by
  have source := check_sound (p := p) wire passed (by simp) (List.mem_of_getElem? atEvent)
  exact ⟨rfl, source.1, rfl, rfl, trial, digest, result, atEvent, rfl, rfl⟩

theorem faithful_v6 (p : VM.Primitives) {hash view previous input events ordinal trial digest result raw txIndex}
    (wire : (TxView.v6 view).Wire)
    (passed : check hash (.v6 view) previous input events [] = .ok ())
    (atEvent : events[ordinal]? = some (.verify trial digest result)) :
    V6SignatureDigest.FaithfulTransparentRequest (v6Occurrence events ordinal raw txIndex input)
      raw txIndex (v6Request input ordinal trial) := by
  have source := check_sound (p := p) wire passed (by simp) (List.mem_of_getElem? atEvent)
  exact ⟨rfl, source.1, rfl, rfl, rfl, rfl, trial, digest, result, atEvent, rfl, rfl⟩

end Zcash.Validation.Historical.ScriptDigest
