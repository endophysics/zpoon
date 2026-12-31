module

public import Zcash.Transaction.Digest.V7.Staged
public import Zcash.Primitives.Blake2b256.Proofs

@[expose] public section

namespace Zcash.Transaction.Digest.V7
open Zcash.Primitives.Blake2b256

@[simp] theorem Message.eval_size (hash : Interpretation) (message : Message) :
    (message.eval hash).size = message.size := by
  induction message with
  | bytes b => rfl
  | cat a b ha hb => simp [Message.eval, Message.size, ha, hb]
  | hash role person body ih => simp [Message.eval, Message.size, (hash person (body.eval hash)).property]

@[simp] theorem Staged.pureMessage_value (hash : Interpretation) (scope : Scope) (message : Message) :
    (pureMessage hash scope message).1 = message.eval hash := by
  induction message with
  | bytes b => rfl
  | cat a b ha hb => simp [pureMessage, Message.eval, ← ha, ← hb]
  | hash role person body ih => simp [pureMessage, Message.eval, ← ih]

@[simp] theorem Staged.pureRoot_value (hash : Interpretation) (scope : Scope) (root : Root) :
    (pureRoot hash scope root).1 = root.eval hash := by
  have h := pureMessage_value hash scope root.body
  cases hbody : pureMessage hash scope root.body with
  | mk input trace =>
    simp only [hbody] at h
    simp [pureRoot, Root.eval, hbody, h]

theorem Staged.roleIndex_injective : Function.Injective roleIndex := by
  intro a b h
  cases a <;> cases b <;> simp_all [roleIndex]

@[simp] theorem Staged.request_version (scope role person input signing) :
    (request scope role person input signing).version = some 7 := rfl

private theorem checked_rows (hash : Interpretation) (rows : List (Role × Batch.Request)) :
    (rows.zip ((rows.map Prod.snd).map fun req => hash req.personalization req.input)).map
      (fun ((role, req), digest) => (⟨role, req, digest⟩ : Observation)) =
    rows.map (fun (role, req) => (⟨role, req, hash req.personalization req.input⟩ : Observation)) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    cases row with
    | mk role req =>
      simp only [List.map_cons, List.zip_cons_cons]
      exact congrArg (List.cons _) ih

/-- The provider premise gives primitive meanings, not merely echoed requests. -/
theorem Staged.checked_eq_direct (hash : Interpretation) (exchange : Exchange)
    (truth : ∀ requests, ∃ replies, exchange requests = .ok replies ∧ Batch.Truthful hash requests replies) :
    checked exchange = direct hash := by
  funext rows
  obtain ⟨replies, got, truthful⟩ := truth (rows.map Prod.snd)
  simp only [checked, direct, got, Except.mapError, bind, Except.bind]
  rw [Batch.check_truthful truthful]
  change Except.ok _ = Except.ok _
  apply congrArg Except.ok
  simpa only [List.map_map, Function.comp_def] using checked_rows hash rows

/-- A successful untrusted batch retains the original ordered requests and
width-checked outputs. No primitive truthfulness is assumed. -/
theorem Staged.checked_association (exchange : Exchange) (rows : List (Role × Batch.Request))
    (observations : List Observation) (success : checked exchange rows = .ok observations) :
    ∃ replies digests,
      exchange (rows.map Prod.snd) = .ok replies ∧
      Batch.Checked (rows.map Prod.snd) replies digests ∧
      observations = (rows.zip digests).map (fun ((role, req), digest) => ⟨role, req, digest⟩) := by
  cases hx : exchange (rows.map Prod.snd) with
  | error e => simp [checked, hx, Except.mapError, bind, Except.bind] at success
  | ok replies =>
    cases hc : Batch.check (rows.map Prod.snd) replies with
    | error e => simp [checked, hx, hc, Except.mapError, bind, Except.bind] at success
    | ok digests =>
      refine ⟨replies, digests, rfl, (Batch.check_iff _ _ _).mp hc, ?_⟩
      simpa [checked, hx, hc, Except.mapError, bind, Except.bind, pure, Except.pure] using success.symm

/-- Primitive meaning of every reply that the exchange actually returns.
This imposes no availability requirement on any batch. -/
def Staged.TruthfulOnSuccess (hash : Interpretation) (exchange : Exchange) : Prop :=
  ∀ requests replies, exchange requests = .ok replies → Batch.Truthful hash requests replies

theorem Staged.checked_success_direct (hash : Interpretation) (exchange : Exchange)
    (truth : TruthfulOnSuccess hash exchange) (rows : List (Role × Batch.Request))
    (observations : List Observation) (success : checked exchange rows = .ok observations) :
    direct hash rows = .ok observations := by
  obtain ⟨replies, _, got, _, _⟩ := checked_association exchange rows observations success
  have check := Batch.check_truthful (truth _ _ got)
  have eq : checked exchange rows = direct hash rows := by
    simp only [checked, direct, got, Except.mapError, bind, Except.bind, check]
    change Except.ok _ = Except.ok _
    apply congrArg Except.ok
    simpa only [List.map_map, Function.comp_def] using checked_rows hash rows
  rw [← eq]
  exact success

private theorem Staged.executeMessage_success (h k : Handler)
    (refines : ∀ rows obs, h rows = .ok obs → k rows = .ok obs)
    (scope : Scope) (message : Message) (result)
    (success : executeMessage h scope message = .ok result) :
    executeMessage k scope message = .ok result := by
  induction message generalizing result with
  | bytes b => simpa [executeMessage] using success
  | cat a b ia ib =>
    cases ha : executeMessage h scope a with
    | error e => simp [executeMessage, ha, bind, Except.bind] at success
    | ok av =>
      cases hb : executeMessage h scope b with
      | error e => simp [executeMessage, ha, hb, bind, Except.bind] at success
      | ok bv =>
        have ka := ia av ha
        have kb := ib bv hb
        cases av
        cases bv
        simpa [executeMessage, ha, hb, ka, kb, bind, Except.bind, pure, Except.pure] using success
  | hash role person body ih =>
    cases hb : executeMessage h scope body with
    | error e => simp [executeMessage, hb, bind, Except.bind] at success
    | ok bv =>
      have kb := ih bv hb
      cases bv with
      | mk input trace =>
        cases hr : h [(role, request scope role person input)] with
        | error e => simp [executeMessage, hb, hr, bind, Except.bind] at success
        | ok rows =>
          have kr := refines _ _ hr
          simpa [executeMessage, hb, hr, kb, kr, bind, Except.bind] using success

private theorem Staged.executeRoot_success (h k : Handler)
    (refines : ∀ rows obs, h rows = .ok obs → k rows = .ok obs)
    (scope : Scope) (root : Root) (result)
    (success : executeRoot h scope root = .ok result) :
    executeRoot k scope root = .ok result := by
  cases hb : executeMessage h scope root.body with
  | error e => simp [executeRoot, hb, bind, Except.bind] at success
  | ok bv =>
    have kb := executeMessage_success h k refines scope root.body bv hb
    cases bv with
    | mk input trace =>
      cases hr : h [(root.role, request scope root.role root.person input)] with
      | error e => simp [executeRoot, hb, hr, bind, Except.bind] at success
      | ok rows =>
        have kr := refines _ _ hr
        simpa [executeRoot, hb, hr, kb, kr, bind, Except.bind] using success

private theorem Staged.execute_success (h k : Handler)
    (refines : ∀ rows obs, h rows = .ok obs → k rows = .ok obs)
    (scope : Scope) (plan : Plan) (result)
    (success : execute h scope plan = .ok result) :
    execute k scope plan = .ok result := by
  cases ht : executeRoot h scope plan.txid with
  | error e => simp [execute, ht, bind, Except.bind] at success
  | ok tx =>
    have kt := executeRoot_success h k refines scope plan.txid tx ht
    cases ha : executeRoot h scope plan.auth with
    | error e => simp [execute, ht, ha, bind, Except.bind] at success
    | ok au =>
      have ka := executeRoot_success h k refines scope plan.auth au ha
      cases tx
      cases au
      cases hs : plan.signing with
      | none => simpa [execute, ht, ha, kt, ka, hs, bind, Except.bind, pure, Except.pure] using success
      | some signing =>
        cases hm : executeRoot h scope signing.amounts with
        | error e => simp [execute, ht, ha, hs, hm, bind, Except.bind] at success
        | ok am =>
          have km := executeRoot_success h k refines scope signing.amounts am hm
          cases hc : executeRoot h scope signing.scripts with
          | error e => simp [execute, ht, ha, hs, hm, hc, bind, Except.bind] at success
          | ok sc =>
            have kc := executeRoot_success h k refines scope signing.scripts sc hc
            cases hp : executeRoot h scope signing.pqSpent with
            | error e => simp [execute, ht, ha, hs, hm, hc, hp, bind, Except.bind] at success
            | ok pq =>
              have kp := executeRoot_success h k refines scope signing.pqSpent pq hp
              cases am
              cases sc
              cases pq
              simp only [execute, ht, ha, hs, hm, hc, hp, bind, Except.bind] at success
              simp only [execute, kt, ka, hs, km, kc, kp, bind, Except.bind]
              split at success
              next e he => simp at success
              next rows he =>
                have kr := refines _ _ he
                simp [kr, pure, Except.pure] at *
                exact success

/-- Provider failure remains distinct from malformed replies. -/
theorem Staged.checked_transport (exchange : Exchange) (rows : List (Role × Batch.Request))
    (failed : exchange (rows.map Prod.snd) = .error ()) :
    checked exchange rows = .error .transport := by
  simp [checked, failed, Except.mapError, bind, Except.bind]

theorem Staged.checked_bad_reply (exchange : Exchange) (rows : List (Role × Batch.Request))
    (replies : List Batch.Reply) (error : Batch.Error)
    (received : exchange (rows.map Prod.snd) = .ok replies)
    (rejected : Batch.check (rows.map Prod.snd) replies = .error error) :
    checked exchange rows = .error (.batch error) := by
  simp [checked, received, rejected, Except.mapError, bind, Except.bind]

@[simp] theorem Staged.executeMessage_direct (hash : Interpretation) (scope : Scope) (message : Message) :
    executeMessage (direct hash) scope message = .ok (pureMessage hash scope message) := by
  induction message with
  | bytes b => rfl
  | cat a b ha hb =>
    cases ea : pureMessage hash scope a
    cases eb : pureMessage hash scope b
    simp [executeMessage, pureMessage, ha, hb, ea, eb, bind, Except.bind, pure, Except.pure]
  | hash role person body ih =>
    cases eb : pureMessage hash scope body
    simp [executeMessage, pureMessage, ih, eb, direct, bind, Except.bind, pure, Except.pure, request]

@[simp] theorem Staged.executeRoot_direct (hash : Interpretation) (scope : Scope) (root : Root) :
    executeRoot (direct hash) scope root = .ok (pureRoot hash scope root) := by
  cases eb : pureMessage hash scope root.body
  simp [executeRoot, pureRoot, executeMessage_direct, eb, direct, bind, Except.bind, pure, Except.pure, request]

@[simp] theorem Staged.execute_direct (hash : Interpretation) (scope : Scope) (plan : Plan) :
    execute (direct hash) scope plan = .ok (purePlan hash scope plan) := by
  cases htx : pureRoot hash scope plan.txid
  cases hau : pureRoot hash scope plan.auth
  cases hs : plan.signing with
  | none =>
    simp [execute, purePlan, executeRoot_direct, htx, hau, hs, bind, Except.bind, pure, Except.pure]
  | some signing =>
    cases ham : pureRoot hash scope signing.amounts
    cases hsc : pureRoot hash scope signing.scripts
    cases hpq : pureRoot hash scope signing.pqSpent
    simp [execute, purePlan, executeRoot_direct, htx, hau, hs, ham, hsc, hpq,
      direct, request, bind, Except.bind, pure, Except.pure, List.map_map]

/-- Successful dependency-ordered checked execution with any truthful exchange. -/
theorem runPlan_truthful (hash : Interpretation) (exchange : Staged.Exchange)
    (truth : ∀ requests, ∃ replies, exchange requests = .ok replies ∧ Batch.Truthful hash requests replies)
    (scope : Scope) (plan : Plan) (limit : Nat) (within : Fits plan limit) :
    runPlan exchange scope plan limit = .ok (purePlan hash scope plan) := by
  simp [runPlan, within, Staged.checked_eq_direct hash exchange truth]

/-- Successful execution needs only primitive truth of successful replies;
availability of unrelated or required batches is not assumed. -/
theorem runPlan_success_sound (hash : Interpretation) (exchange : Staged.Exchange)
    (truth : Staged.TruthfulOnSuccess hash exchange) (scope : Scope) (plan : Plan)
    (limit : Nat) (result : Result) (success : runPlan exchange scope plan limit = .ok result) :
    Fits plan limit ∧ result = purePlan hash scope plan := by
  by_cases within : Fits plan limit
  · have executed : Staged.execute (Staged.checked exchange) scope plan = .ok result := by
      simpa [runPlan, within] using success
    have direct := Staged.execute_success (Staged.checked exchange) (Staged.direct hash)
      (Staged.checked_success_direct hash exchange truth) scope plan result executed
    rw [Staged.execute_direct] at direct
    exact ⟨within, (Except.ok.inj direct).symm⟩
  · simp [runPlan, within] at success

/-- The landed concrete provider is connected to the BLAKE byte model. -/
theorem concretePlan_model (scope : Scope) (plan : Plan) (limit : Nat) (within : Fits plan limit) :
    concretePlan scope plan limit = .ok (purePlan Model.hash scope plan) := by
  apply runPlan_truthful Model.hash concreteExchange
  intro requests
  refine ⟨Batch.ideal Zcash.Primitives.Blake2b256.hash requests, rfl, ?_⟩
  exact ideal_hash_truthful requests
  exact within

@[simp] theorem purePlan_txid (hash : Interpretation) (scope : Scope) (plan : Plan) :
    (purePlan hash scope plan).txid = plan.txid.eval hash := by
  simp [purePlan]
  cases Staged.pureRoot hash scope plan.txid
  cases Staged.pureRoot hash scope plan.auth
  cases plan.signing <;> simp_all

@[simp] theorem purePlan_auth (hash : Interpretation) (scope : Scope) (plan : Plan) :
    (purePlan hash scope plan).auth = plan.auth.eval hash := by
  simp [purePlan]
  cases Staged.pureRoot hash scope plan.txid
  cases Staged.pureRoot hash scope plan.auth
  cases plan.signing <;> simp_all

theorem purePlan_signatures (hash : Interpretation) (scope : Scope) (plan : Plan) :
    (purePlan hash scope plan).signatures =
      match plan.signing with
      | none => []
      | some signing =>
        signing.suffixes.map fun suffix =>
          hash signing.person (Staged.signatureInput (plan.txid.eval hash)
            (signing.amounts.eval hash) (signing.scripts.eval hash)
            (signing.pqSpent.eval hash) suffix) := by
  have ht := Staged.pureRoot_value hash scope plan.txid
  have ha := Staged.pureRoot_value hash scope plan.auth
  cases htx : Staged.pureRoot hash scope plan.txid
  cases hau : Staged.pureRoot hash scope plan.auth
  cases hs : plan.signing with
  | none => simp [purePlan, htx, hau, hs]
  | some signing =>
    have hm := Staged.pureRoot_value hash scope signing.amounts
    have hc := Staged.pureRoot_value hash scope signing.scripts
    have hp := Staged.pureRoot_value hash scope signing.pqSpent
    cases ham : Staged.pureRoot hash scope signing.amounts
    cases hsc : Staged.pureRoot hash scope signing.scripts
    cases hpq : Staged.pureRoot hash scope signing.pqSpent
    simp_all [purePlan, List.map_map]

/-- Every checked input size is obtained structurally; hashing is not performed
during the budget preflight. -/
def Message.Bounded (bound : Nat) : Message → Prop
  | .bytes _ => True
  | .cat a b => a.Bounded bound ∧ b.Bounded bound
  | .hash _ _ body => body.Bounded bound ∧ body.size ≤ bound

theorem Message.fits_iff (bound : Nat) (message : Message) :
    message.fits bound = true ↔ message.Bounded bound := by
  induction message with
  | bytes b => simp [fits, Bounded]
  | cat a b ha hb => simp [fits, Bounded, ha, hb]
  | hash role person body ih => simp [fits, Bounded, ih]

theorem Root.fits_iff (bound : Nat) (root : Root) :
    root.fits bound = true ↔ root.body.Bounded bound ∧ root.body.size ≤ bound := by
  simp [Root.fits, Message.fits_iff]

theorem fits_iff (plan : Plan) (limit : Nat) :
    Fits plan limit ↔
      let bound := limit
      (plan.txid.body.Bounded bound ∧ plan.txid.body.size ≤ bound) ∧
      (plan.auth.body.Bounded bound ∧ plan.auth.body.size ≤ bound) ∧
      match plan.signing with
      | none => True
      | some s =>
        (s.amounts.body.Bounded bound ∧ s.amounts.body.size ≤ bound) ∧
        (s.scripts.body.Bounded bound ∧ s.scripts.body.size ≤ bound) ∧
        (s.pqSpent.body.Bounded bound ∧ s.pqSpent.body.size ≤ bound) ∧
        ∀ suffix ∈ s.suffixes, 129 + suffix.bytes.size ≤ bound := by
  cases hs : plan.signing <;>
    simp [Fits, fits, hs, Root.fits_iff, List.all_eq_true, and_assoc]

theorem Message.bounded_of_required (m : Message) (limit : Nat) (room : m.required ≤ limit) :
    m.Bounded limit := by
  induction m with
  | bytes => trivial
  | cat a b ha hb =>
    obtain ⟨l,r⟩ := Nat.max_le.mp room
    exact ⟨ha l,hb r⟩
  | hash _ _ b ih =>
    obtain ⟨l,r⟩ := Nat.max_le.mp room
    exact ⟨ih r,l⟩

private theorem root_of_required (r : Root) (limit : Nat) (room : r.required ≤ limit) :
    r.body.Bounded limit ∧ r.body.size ≤ limit :=
  ⟨r.body.bounded_of_required _ (Nat.max_le.mp room).2, (Nat.max_le.mp room).1⟩

private theorem suffix_le_required {xs : List Suffix} {x : Suffix} (mem : x ∈ xs) :
    129 + x.bytes.size ≤ suffixRequired xs := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    rw [suffixRequired]
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Nat.le_max_left .. 
    · exact Nat.le_trans (ih rest) (Nat.le_max_right ..)

theorem Plan.fits_of_required (p : Plan) (limit : Nat) (room : p.required ≤ limit) :
    Fits p limit := by
  rw [fits_iff]
  simp only [Plan.required, Nat.max_le] at room
  refine ⟨root_of_required _ _ room.1.1, root_of_required _ _ room.1.2, ?_⟩
  have cap := room.2
  cases hs : p.signing with
  | none => trivial
  | some s =>
    simp only [hs, Option.elim, SignPlan.required, Nat.max_le] at cap
    exact ⟨root_of_required _ _ cap.1.1, root_of_required _ _ cap.1.2,
      root_of_required _ _ cap.2.1, fun _ mem => Nat.le_trans (suffix_le_required mem) cap.2.2⟩

theorem Staged.signatureInput_eq (txid amounts scripts pqSpent : Digest) (suffix : Suffix) :
    Staged.signatureInput txid amounts scripts pqSpent suffix =
      ByteArray.mk #[0] ++ txid.val ++ amounts.val ++ scripts.val ++ pqSpent.val ++ suffix.bytes := by
  simp only [signatureInput, ByteArray.fastAppend_eq]
  rfl

@[simp] theorem signatureInput_size (txid amounts scripts pqSpent : Digest) (suffix : Suffix) :
    (Staged.signatureInput txid amounts scripts pqSpent suffix).size = 129 + suffix.bytes.size := by
  rw [Staged.signatureInput_eq]
  simp [txid.property, amounts.property, scripts.property, pqSpent.property]
  rfl

/-- Each primitive request emitted by a bounded message uses an input within
the structural preflight bound, independently of the hash interpretation. -/
theorem Staged.pureMessage_trace_within (hash : Interpretation) (scope : Scope)
    (message : Message) (bound : Nat) (bounded : message.Bounded bound) :
    ∀ row ∈ (pureMessage hash scope message).2, row.request.input.size ≤ bound := by
  induction message with
  | bytes b => simp [pureMessage]
  | cat a b ha hb =>
    have bounds : a.Bounded bound ∧ b.Bounded bound := bounded
    have left := ha bounds.1
    have right := hb bounds.2
    cases ea : pureMessage hash scope a
    cases eb : pureMessage hash scope b
    simp only [ea] at left
    simp only [eb] at right
    simp only [pureMessage, ea, eb, List.mem_append]
    intro row member
    rcases member with member | member
    · exact left row member
    · exact right row member
  | hash role person body ih =>
    have bounds : body.Bounded bound ∧ body.size ≤ bound := bounded
    have child := ih bounds.1
    have value := pureMessage_value hash scope body
    cases eb : pureMessage hash scope body with
    | mk input trace =>
      simp only [eb] at value
      simp only [eb] at child
      have size : input.size ≤ bound := by rw [value, Message.eval_size]; exact bounds.2
      simp only [pureMessage, eb, List.mem_append, List.mem_singleton]
      intro row member
      rcases member with member | rfl
      · exact child row member
      · exact size

theorem Staged.pureRoot_trace_within (hash : Interpretation) (scope : Scope)
    (root : Root) (bound : Nat)
    (bounded : root.body.Bounded bound ∧ root.body.size ≤ bound) :
    ∀ row ∈ (pureRoot hash scope root).2, row.request.input.size ≤ bound := by
  have child := pureMessage_trace_within hash scope root.body bound bounded.1
  have value := pureMessage_value hash scope root.body
  cases eb : pureMessage hash scope root.body with
  | mk input trace =>
    simp only [eb] at value
    simp only [eb] at child
    have size : input.size ≤ bound := by rw [value, Message.eval_size]; exact bounded.2
    simp only [pureRoot, eb, List.mem_append, List.mem_singleton]
    intro row member
    rcases member with member | rfl
    · exact child row member
    · exact size

theorem purePlan_trace_within (hash : Interpretation) (scope : Scope) (plan : Plan)
    (limit : Nat) (within : Fits plan limit) :
    ∀ row ∈ (purePlan hash scope plan).trace,
      row.request.input.size ≤ limit := by
  have bounds := (fits_iff plan limit).mp within
  have tx := Staged.pureRoot_trace_within hash scope plan.txid _ bounds.1
  have auth := Staged.pureRoot_trace_within hash scope plan.auth _ bounds.2.1
  cases htx : Staged.pureRoot hash scope plan.txid
  cases hau : Staged.pureRoot hash scope plan.auth
  cases hs : plan.signing with
  | none =>
    simp only [hs] at bounds
    simp only [htx] at tx
    simp only [hau] at auth
    simp only [purePlan, htx, hau, hs, List.mem_append]
    intro row member
    rcases member with member | member
    · exact tx row member
    · exact auth row member
  | some signing =>
    simp only [hs] at bounds
    have amounts := Staged.pureRoot_trace_within hash scope signing.amounts _ bounds.2.2.1
    have scripts := Staged.pureRoot_trace_within hash scope signing.scripts _ bounds.2.2.2.1
    have pq := Staged.pureRoot_trace_within hash scope signing.pqSpent _ bounds.2.2.2.2.1
    have suffixes := bounds.2.2.2.2.2
    cases ham : Staged.pureRoot hash scope signing.amounts
    cases hsc : Staged.pureRoot hash scope signing.scripts
    cases hpq : Staged.pureRoot hash scope signing.pqSpent
    simp only [htx] at tx
    simp only [hau] at auth
    simp only [ham] at amounts
    simp only [hsc] at scripts
    simp only [hpq] at pq
    simp only [purePlan, htx, hau, hs, ham, hsc, hpq, List.mem_append, List.mem_map]
    intro row member
    rcases member with ((((txmem | authmem) | amem) | smem) | pmem) | ⟨suffix, member, rfl⟩
    · exact tx row txmem
    · exact auth row authmem
    · exact amounts row amem
    · exact scripts row smem
    · exact pq row pmem
    · simpa [Staged.request] using suffixes suffix member

/-- On truthful exchange the checked trace also obeys the preflight bound. -/
theorem runPlan_truthful_trace_within (hash : Interpretation) (exchange : Staged.Exchange)
    (truth : ∀ requests, ∃ replies, exchange requests = .ok replies ∧ Batch.Truthful hash requests replies)
    (scope : Scope) (plan : Plan) (limit : Nat) (within : Fits plan limit) :
    ∃ result, runPlan exchange scope plan limit = .ok result ∧
      ∀ row ∈ result.trace, row.request.input.size ≤ limit :=
  ⟨purePlan hash scope plan, runPlan_truthful hash exchange truth scope plan limit within,
    purePlan_trace_within hash scope plan limit within⟩

theorem runPlan_over_budget (exchange : Staged.Exchange) (scope : Scope) (plan : Plan) (limit : Nat)
    (notFits : ¬ Fits plan limit) : runPlan exchange scope plan limit = .error .budget := by
  simp [runPlan, notFits]

end Zcash.Transaction.Digest.V7
