module

public import Zcash.Pools.Transparent.Script.VM.SigningExec

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

private theorem runs_done_iff : Runs (.done x) es r ↔ es = [] ∧ r = x := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .done

private theorem runs_attempt_iff : Runs (.attempt c p) es r ↔
    ∃ tail, es = .attempt c :: tail ∧ Runs p tail r := by
  constructor
  · intro h; cases h with | attempt h => exact ⟨_, rfl, h⟩
  · rintro ⟨_, rfl, h⟩; exact .attempt h

private theorem runs_verify_iff : Runs (.verify t k) es r ↔
    ∃ digest b tail, digest.size = 32 ∧ es = .verify t digest b :: tail ∧ Runs (k b) tail r := by
  constructor
  · intro h; cases h with | verify w h => exact ⟨_, _, _, w, rfl, h⟩
  · rintro ⟨_, _, _, w, rfl, h⟩; exact .verify w h

private theorem checked_runs (ctx : Context) (c : Candidate) (k : Except Failure Bool → Plan α)
    (events : List Event) (result : Except Failure α) :
    Runs (checkCandidate ctx c k) events result ↔
      ∃ first out rest, Checked ctx c first out ∧ Runs (k out) rest result ∧ events = first ++ rest := by
  simp only [checkCandidate, runs_attempt_iff]
  by_cases empty : c.operand.size = 0
  · simp only [empty, ite_true]
    constructor
    · rintro ⟨tail, rfl, run⟩
      exact ⟨[.attempt c], .ok false, tail, .empty empty, run, rfl⟩
    · rintro ⟨first, out, rest, check, run, rfl⟩
      cases check <;> simp_all
  · by_cases der : StrictDER c.operand
    · by_cases key : KeySyntax c.key
      · by_cases suffix : c.operand = (makeTrial c).der.push (makeTrial c).tag
        · by_cases tag : AllowedTag (makeTrial c).tag
          · by_cases single : isSingle (makeTrial c).tag ∧ ctx.outputCount ≤ ctx.inputIndex
            · simp only [ite_eq_right empty, ite_eq_right (not_not_intro der), ite_eq_right (not_not_intro key),
                ite_eq_right (not_not_intro suffix), ite_eq_right (not_not_intro tag), ite_eq_left single]
              constructor
              · rintro ⟨tail, rfl, run⟩
                exact ⟨[.attempt c], .error .single, tail,
                  .single empty der key suffix tag single.1 single.2, run, rfl⟩
              · rintro ⟨first, out, rest, check, run, rfl⟩
                cases check <;> simp_all <;> omega
            · simp only [ite_eq_right empty, ite_eq_right (not_not_intro der), ite_eq_right (not_not_intro key),
                ite_eq_right (not_not_intro suffix), ite_eq_right (not_not_intro tag), ite_eq_right single, runs_verify_iff]
              constructor
              · rintro ⟨tail, rfl, digest, b, rest, width, rfl, run⟩
                have available : ¬ isSingle (makeTrial c).tag ∨ ctx.inputIndex < ctx.outputCount := by
                  by_cases h : isSingle (makeTrial c).tag
                  · right
                    have hx : ¬ ctx.outputCount ≤ ctx.inputIndex := fun hh => single ⟨h, hh⟩
                    omega
                  · exact Or.inl h
                exact ⟨[.attempt c, .verify (makeTrial c) digest b], .ok b, rest,
                  .verify empty der key suffix tag available width, run, rfl⟩
              · rintro ⟨first, out, rest, check, run, rfl⟩
                cases check with
                | der _ bad => exact (bad der).elim
                | empty h => exact (empty h).elim
                | key _ _ bad => exact (bad key).elim
                | suffix _ _ _ bad => exact (bad suffix).elim
                | tag _ _ _ _ bad => exact (bad tag).elim
                | single _ _ _ _ _ hs hm => exact (single ⟨hs, hm⟩).elim
                | verify _ _ _ _ _ _ width =>
                  exact ⟨_, rfl, _, _, _, width, rfl, run⟩
          · simp only [ite_eq_right empty, ite_eq_right (not_not_intro der), ite_eq_right (not_not_intro key),
                ite_eq_right (not_not_intro suffix), ite_eq_left tag]
            constructor
            · rintro ⟨tail, rfl, run⟩
              exact ⟨[.attempt c], .error .hashType, tail, .tag empty der key suffix tag, run, rfl⟩
            · rintro ⟨first, out, rest, check, run, rfl⟩
              cases check <;> simp_all
        · simp only [ite_eq_right empty, ite_eq_right (not_not_intro der), ite_eq_right (not_not_intro key),
              ite_eq_left suffix]
          constructor
          · rintro ⟨tail, rfl, run⟩
            exact ⟨[.attempt c], .error .der, tail, .suffix empty der key suffix, run, rfl⟩
          · rintro ⟨first, out, rest, check, run, rfl⟩
            cases check <;> simp_all
      · simp only [empty, ite_false, not_false_eq_true, der, not_true_eq_false, key, ite_true]
        constructor
        · rintro ⟨tail, rfl, run⟩
          exact ⟨[.attempt c], .ok false, tail, .key empty der key, run, rfl⟩
        · rintro ⟨first, out, rest, check, run, rfl⟩
          cases check <;> simp_all
    · simp only [empty, ite_false, not_false_eq_true, der, ite_true]
      constructor
      · rintro ⟨tail, rfl, run⟩
        exact ⟨[.attempt c], .error .der, tail, .der empty der, run, rfl⟩
      · rintro ⟨first, out, rest, check, run, rfl⟩
        cases check <;> simp_all

private theorem layout_iff (site : Site) (ops : Nat) (stack : List ByteArray)
    (out : Except Failure SigningLayout) : signingLayout site ops stack = out ↔ Layout site ops stack out := by
  constructor
  · intro h
    by_cases single : site.opcode = 172 ∨ site.opcode = 173
    · cases stack with
      | nil =>
        simp [signingLayout, single] at h
        subst out
        exact .sigUnderflow (by simp) single
      | cons key rest =>
        cases rest with
        | nil =>
          simp [signingLayout, single] at h
          subst out
          exact .sigUnderflow (by simp) single
        | cons sig tail =>
          simp [signingLayout, single] at h
          subst out
          exact .sig single
    · have multi : site.opcode ≠ 172 ∧ site.opcode ≠ 173 := by simpa using single
      cases stack with
      | nil =>
        simp [signingLayout, single] at h
        subst out
        exact .missing multi
      | cons n rest =>
        by_cases width : n.size > 4
        · simp [signingLayout, single, width] at h
          subst out
          exact .keyWidth multi width
        · have narrow : n.size ≤ 4 := by omega
          by_cases range : number n < 0 ∨ 20 < number n
          · simp [signingLayout, single, width, range] at h
            subst out
            exact .keyRange multi narrow range
          · have valid : 0 ≤ number n ∧ number n ≤ 20 := by omega
            by_cases cost : ops + (number n).toNat > 201
            · simp [signingLayout, single, width, range, cost] at h
              subst out
              exact .cost multi narrow valid cost
            · have affordable : ops + (number n).toNat ≤ 201 := by omega
              cases found : rest[(number n).toNat]? with
              | none =>
                simp [signingLayout, single, width, range, cost, found] at h
                subst out
                exact .keysMissing multi narrow valid affordable (List.getElem?_eq_none_iff.mp found)
              | some m =>
                by_cases wide : m.size > 4
                · simp [signingLayout, single, width, range, cost, found, wide] at h
                  subst out
                  exact .sigWidth multi narrow valid affordable found wide
                · have small : m.size ≤ 4 := by omega
                  by_cases bad : number m < 0 ∨ ((number n).toNat : Int) < number m
                  · simp only [signingLayout, ite_eq_right single, ite_eq_right width, ite_eq_right range,
                      ite_eq_right cost, found, ite_eq_right wide, ite_eq_left bad] at h
                    subst out
                    exact .sigRange multi narrow valid affordable found small bad
                  · have good : 0 ≤ number m ∧ number m ≤ (number n).toNat := by omega
                    by_cases short : (rest.drop ((number n).toNat + 1)).length ≤ (number m).toNat
                    · simp only [signingLayout, ite_eq_right single, ite_eq_right width, ite_eq_right range,
                        ite_eq_right cost, found, ite_eq_right wide, ite_eq_right bad, ite_eq_left short] at h
                      subst out
                      exact .sigsMissing multi narrow valid affordable found small good short
                    · simp only [signingLayout, ite_eq_right single, ite_eq_right width, ite_eq_right range,
                        ite_eq_right cost, found, ite_eq_right wide, ite_eq_right bad, ite_eq_right short] at h
                      subst out
                      exact .ready multi narrow valid affordable found small good (by omega)
  · intro h
    cases h with
    | sigUnderflow small single =>
      cases stack with
      | nil => simp [signingLayout, single]
      | cons a xs =>
        cases xs with
        | nil => simp [signingLayout, single]
        | cons b ys => simp only [List.length_cons] at small; omega
    | sig single => simp only [signingLayout, ite_eq_left single]
    | missing multi => simp [signingLayout, multi.1, multi.2]
    | keyWidth multi wide => simp [signingLayout, multi.1, multi.2, wide]
    | keyRange multi width bad =>
      simp only [signingLayout, ite_eq_right (show ¬ (site.opcode = 172 ∨ site.opcode = 173) from by simpa using multi)]
      split <;> try omega
      simp only
    | cost multi width range high =>
      simp only [signingLayout, ite_eq_right (show ¬ (site.opcode = 172 ∨ site.opcode = 173) from by simpa using multi)]
      split <;> try omega
      split <;> try omega
      simp only
    | keysMissing multi width range cost short =>
      simp only [signingLayout, ite_eq_right (show ¬ (site.opcode = 172 ∨ site.opcode = 173) from by simpa using multi)]
      split <;> try omega
      split <;> try omega
      split <;> try omega
      simp only [List.getElem?_eq_none short]
    | sigWidth multi width range cost found wide =>
      simp only [signingLayout, ite_eq_right (show ¬ (site.opcode = 172 ∨ site.opcode = 173) from by simpa using multi)]
      split <;> try omega
      split <;> try omega
      split <;> try omega
      simp only [found, ite_eq_left wide]
    | sigRange multi width range cost found narrow bad =>
      simp only [signingLayout, ite_eq_right (show ¬ (site.opcode = 172 ∨ site.opcode = 173) from by simpa using multi)]
      split <;> try omega
      split <;> try omega
      split <;> try omega
      simp only [found]
      split <;> try omega
      simp only
    | sigsMissing multi width range cost found narrow valid short =>
      simp only [signingLayout, ite_eq_right (show ¬ (site.opcode = 172 ∨ site.opcode = 173) from by simpa using multi)]
      split <;> try omega
      split <;> try omega
      split <;> try omega
      simp only [found]
      split <;> try omega
      split <;> try omega
      simp only
    | ready multi width range cost found narrow valid enough =>
      simp only [signingLayout, ite_eq_right (show ¬ (site.opcode = 172 ∨ site.opcode = 173) from by simpa using multi)]
      split <;> try omega
      split <;> try omega
      split <;> try omega
      simp only [found]
      split <;> try omega
      split <;> try omega
      split <;> try omega
      rfl

theorem layout_unique (a : Layout site ops stack (.ok l))
    (b : Layout site ops stack (.ok other)) : l = other := by
  have eq := ((layout_iff site ops stack (.ok l)).2 a).symm.trans
    ((layout_iff site ops stack (.ok other)).2 b)
  exact Except.ok.inj eq

private theorem search_runs (ctx : Context) (site : Site) (keys : List ByteArray)
    (si ki : Nat) (sigs : List ByteArray) (k : Except Failure Bool → Plan α)
    (events : List Event) (result : Except Failure α) :
    Runs (searchCandidates ctx site si ki sigs keys k) events result ↔
      ∃ first out rest, Search ctx site si ki sigs keys first out ∧
        Runs (k out) rest result ∧ events = first ++ rest := by
  induction keys generalizing si ki sigs events with
  | nil =>
    cases sigs with
    | nil =>
      simp only [searchCandidates]
      constructor
      · intro run; exact ⟨[], .ok true, events, .complete, run, rfl⟩
      · rintro ⟨first, out, rest, search, run, rfl⟩
        cases search with
        | complete => simpa using run
        | short nonempty _ => exact (nonempty rfl).elim
    | cons sig more =>
      simp only [searchCandidates, List.length_nil, List.length_cons, Nat.zero_lt_succ, ite_true]
      constructor
      · intro run
        exact ⟨[], .ok false, events, .short (by simp) (by simp), run, rfl⟩
      · rintro ⟨first, out, rest, search, run, rfl⟩
        cases search with
        | short => simpa using run
  | cons key keys ih =>
    cases sigs with
    | nil =>
      simp only [searchCandidates]
      constructor
      · intro run; exact ⟨[], .ok true, events, .complete, run, rfl⟩
      · rintro ⟨first, out, rest, search, run, rfl⟩
        cases search with
        | complete => simpa using run
        | short nonempty _ => exact (nonempty rfl).elim
    | cons sig more =>
      by_cases short : (key :: keys).length < (sig :: more).length
      · simp only [searchCandidates, short, ite_true]
        constructor
        · intro run
          exact ⟨[], .ok false, events, .short (by simp) short, run, rfl⟩
        · rintro ⟨first, out, rest, search, run, rfl⟩
          cases search with
          | short => simpa using run
          | fail enough _ => omega
          | step enough _ _ => omega
      · have enough : (sig :: more).length ≤ (key :: keys).length := by omega
        simp only [searchCandidates, short, ite_false, checked_runs]
        constructor
        · rintro ⟨first, out, after, check, run, rfl⟩
          cases out with
          | error err =>
            exact ⟨first, .error err, after, .fail enough check, run, rfl⟩
          | ok b =>
            simp only at run
            obtain ⟨second, answer, rest, search, final, eq⟩ := (ih _ _ _ after).1 run
            subst after
            exact ⟨first ++ second, answer, rest, .step enough check search, final, by simp [List.append_assoc]⟩
        · rintro ⟨first, out, rest, search, run, rfl⟩
          cases search with
          | short _ h => omega
          | fail _ check =>
            exact ⟨_, .error _, rest, check, run, rfl⟩
          | step _ check next =>
            rename_i first b second _
            refine ⟨first, .ok b, second ++ rest, check, ?_, by simp [List.append_assoc]⟩
            exact (ih _ _ _ _).2 ⟨second, out, rest, next, run, rfl⟩

theorem signing_iff (ctx : Context) (site : Site) (ops : Nat) (stack : List ByteArray)
    (events : List Event) (result : Except Failure (Nat × List ByteArray)) :
    Runs (signing ctx site ops stack) events result ↔ Signing ctx site ops stack events result := by
  unfold signing
  cases h : signingLayout site ops stack with
  | error e =>
    simp only [runs_done_iff]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact .bad ((layout_iff ..).1 h)
    · intro rel
      cases rel with
      | bad layout =>
        have eq := (layout_iff ..).2 layout
        rw [h] at eq
        cases eq
        exact ⟨rfl, rfl⟩
      | policy layout _ _ | failed layout _ _ | done layout _ _ =>
        have eq := (layout_iff ..).2 layout
        rw [h] at eq
        contradiction
  | ok l =>
    by_cases policy : ctx.requireAll = false ∨ OperandPolicy l
    · have good : ¬ (ctx.requireAll = true ∧ ¬ OperandPolicy l) := by
        rcases policy with off | valid <;> simp_all
      simp only [ite_eq_right good]
      rw [search_runs]
      constructor
      · rintro ⟨first, out, rest, search, run, eq⟩
        cases out with
        | error e =>
          simp only [runs_done_iff] at run
          rcases run with ⟨rfl, rfl⟩
          simp only [List.append_nil] at eq
          subst events
          exact Signing.failed ((layout_iff ..).1 h) policy search
        | ok b =>
          simp only [runs_done_iff] at run
          rcases run with ⟨rfl, rfl⟩
          simp only [List.append_nil] at eq
          subst events
          exact Signing.done ((layout_iff ..).1 h) policy search
      · intro rel
        cases rel with
        | bad layout =>
          have eq := (layout_iff ..).2 layout
          rw [h] at eq
          contradiction
        | policy layout required bad =>
          have eq := (layout_iff ..).2 layout
          rw [h] at eq
          cases eq
          exact (good ⟨required, bad⟩).elim
        | failed layout _ search =>
          have eq := (layout_iff ..).2 layout
          rw [h] at eq
          cases eq
          exact ⟨_, .error _, [], search, .done, by simp⟩
        | done layout _ search =>
          have eq := (layout_iff ..).2 layout
          rw [h] at eq
          cases eq
          exact ⟨_, .ok _, [], search, .done, by simp⟩
    · have bad : ctx.requireAll = true ∧ ¬ OperandPolicy l := by
        cases hc : ctx.requireAll <;> simp_all
      simp only [ite_eq_left bad, runs_done_iff]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact .policy ((layout_iff ..).1 h) bad.1 bad.2
      · intro rel
        cases rel with
        | bad layout =>
          have eq := (layout_iff ..).2 layout
          rw [h] at eq
          contradiction
        | policy layout _ _ => exact ⟨rfl, rfl⟩
        | failed layout valid _ | done layout valid _ =>
          have eq := (layout_iff ..).2 layout
          rw [h] at eq
          cases eq
          exact (policy valid).elim

/-- A successful signature opcode has checked the entire decoded inventory,
including operands the key search never reaches. -/
theorem signing_success_operands
    (run : Signing ctx site ops stack events (.ok result))
    (required : ctx.requireAll = true) :
    ∃ l, Layout site ops stack (.ok l) ∧ OperandPolicy l := by
  generalize eq : (Except.ok result : Except Failure (Nat × List ByteArray)) = out at run
  cases run with
  | bad => cases eq
  | policy => cases eq
  | failed => cases eq
  | done layout policy _ =>
    exact ⟨_, layout, policy.resolve_left (by simp [required])⟩

/-- Every actual verification comes from the admitted key and DER operand. -/
theorem search_verify_origin
    (run : Search ctx site si ki sigs keys events result)
    (member : Event.verify trial digest b ∈ events) :
    ∃ c, trial = makeTrial c ∧ c.operand ∈ sigs ∧
      StrictDER c.operand ∧ KeySyntax c.key ∧
      c.operand = trial.der.push trial.tag := by
  induction run with
  | complete => simp at member
  | short => simp at member
  | fail enough check =>
    cases check <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at member <;>
      cases member
  | step enough check next ih =>
    simp only [List.mem_append] at member
    rcases member with first | rest
    · cases check <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at first
      case empty => cases first
      case key => cases first
      case verify nonempty der key suffix tag available width =>
        rcases first with impossible | found
        · cases impossible
        · cases found
          exact ⟨_, rfl, by simp, der, key, suffix⟩
    · obtain ⟨c, eq, belongs, der, key, suffix⟩ := ih rest
      refine ⟨c, eq, ?_, der, key, suffix⟩
      split at belongs
      · exact List.mem_cons_of_mem _ belongs
      · exact belongs

theorem signing_verify_origin
    (run : Signing ctx site ops stack events result)
    (required : ctx.requireAll = true)
    (member : Event.verify trial digest b ∈ events) :
    ∃ c, trial = makeTrial c ∧ StrictDER c.operand ∧ KeySyntax c.key ∧
      c.operand = trial.der.push trial.tag ∧ trial.tag = 1 := by
  cases run with
  | bad => simp at member
  | policy => simp at member
  | failed layout policy search | done layout policy search =>
    have valid := policy.resolve_left (by simp [required])
    obtain ⟨c, eq, belongs, der, key, suffix⟩ := search_verify_origin search member
    have nonempty : c.operand.size ≠ 0 := by
      unfold StrictDER at der
      omega
    have tag := (valid c.operand belongs).resolve_left nonempty
    refine ⟨c, eq, der, key, suffix, ?_⟩
    simpa [eq, makeTrial] using tag

end Zcash.Pools.Transparent.Script.VM
