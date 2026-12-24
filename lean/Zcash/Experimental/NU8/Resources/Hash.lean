module

public import Zcash.Transaction.Digest.V7.StagedProofs
public import Zcash.Transaction.Digest.V7.Build
public import Zcash.Experimental.NU8.Coins.SigningExec
public import Zcash.Experimental.NU8.Block.Staged

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.Hash

open Zcash.Transaction.Digest.V7 Zcash.Primitives.Blake2b256

/-- The ordered input lengths of the hash calls in a message. This is computed
from the constructed field plan, independently of any provider or trace. -/
def messageLengths : Message → List Nat
  | .bytes _ => []
  | .cat a b => messageLengths a ++ messageLengths b
  | .hash _ _ body => messageLengths body ++ [body.size]

def rootLengths (root : Root) : List Nat :=
  messageLengths root.body ++ [root.body.size]

/-- The signature preimage contains one tag byte, four 32-byte digests and
its site-specific suffix. No cross-site digest caching is assumed. -/
def signingLengths (signing : SignPlan) : List Nat :=
  rootLengths signing.amounts ++ rootLengths signing.scripts ++
    rootLengths signing.pqSpent ++ signing.suffixes.map (fun s => 129 + s.bytes.size)

def planLengths (plan : Plan) : List Nat :=
  rootLengths plan.txid ++ rootLengths plan.auth ++
    (match plan.signing with | none => [] | some signing => signingLengths signing)

/-- Every nested digest is consumed once by its parent; each signing request
also consumes the four root digests. Root outputs are not themselves edges. -/
def messageEdges : Message → Nat
  | .bytes _ => 0
  | .cat a b => messageEdges a + messageEdges b
  | .hash _ _ body => messageEdges body + 1

def rootEdges (root : Root) : Nat := messageEdges root.body

def planEdges (plan : Plan) : Nat :=
  rootEdges plan.txid + rootEdges plan.auth +
    (match plan.signing with
     | none => 0
     | some s => rootEdges s.amounts + rootEdges s.scripts + rootEdges s.pqSpent +
         4 * s.suffixes.length)

/-- Local unkeyed BLAKE2b-256 performs this many compressions, including a
final compression for an empty message. This is the actual `finalState`
schedule, rather than a fixed cost per digest. -/
def blakeBlocks (n : Nat) : Nat := (n - 1) / 128 + 1

def calls (lengths : List Nat) : Nat := lengths.length
def bytes (lengths : List Nat) : Nat := lengths.sum
def blocks (lengths : List Nat) : Nat := (lengths.map blakeBlocks).sum

/-- An executable operation budget, selected from the source-derived plan.
It is an accounting envelope, not a control consumed by the existing route. -/
structure Budget where
  invocations : Nat
  messageBytes : Nat
  compressions : Nat
  edges : Nat

def budget (plan : Plan) : Budget :=
  ⟨calls (planLengths plan), bytes (planLengths plan),
    blocks (planLengths plan), planEdges plan⟩

def fieldBudget (fields : Fields) (work : Option (Coins × List Signing)) : Budget :=
  budget (Build.plan fields work)

@[simp] theorem message_call_edges (message : Message) :
    (messageLengths message).length = messageEdges message := by
  induction message with
  | bytes b => rfl
  | cat a b ha hb => simp [messageLengths, messageEdges, ha, hb]
  | hash role person body ih => simp [messageLengths, messageEdges, ih]

@[simp] theorem root_call_edges (root : Root) :
    (rootLengths root).length = rootEdges root + 1 := by
  simp [rootLengths, rootEdges]

/-- SHA-256 padding includes the mandatory one bit and eight-byte length.
The second invocation of double SHA consumes the checked 32-byte digest. -/
def shaBlocks (n : Nat) : Nat := (n + 72) / 64
def doubleShaLengths (n : Nat) : List Nat := [n, 32]

@[simp] theorem doubleSha_calls (n : Nat) : calls (doubleShaLengths n) = 2 := rfl
@[simp] theorem doubleSha_bytes (n : Nat) : bytes (doubleShaLengths n) = n + 32 := by
  simp [bytes, doubleShaLengths]
@[simp] theorem doubleSha_blocks (n : Nat) :
    ((doubleShaLengths n).map shaBlocks).sum = shaBlocks n + 1 := by
  simp [doubleShaLengths, shaBlocks]

/-- The second SHA request is constructed from the width-checked first digest. -/
@[simp] theorem shaSecond_size (job index : Nat) (domain : Zcash.Primitives.Sha256.Batch.Domain)
    (digest : Zcash.Primitives.Sha256.Digest) :
    (Zcash.Primitives.Sha256.Batch.planSecondAt job domain index digest).input.size = 32 := by
  exact digest.property

/-- The schedule records the exact input length of every operation observed by
the owner's direct interpreter, in execution order. -/
@[simp] theorem pureMessage_lengths (hash : Interpretation) (scope : Scope) (message : Message) :
    ((Staged.pureMessage hash scope message).2.map (fun o => o.request.input.size)) =
      messageLengths message := by
  induction message with
  | bytes b => rfl
  | cat a b ha hb =>
    simp [Staged.pureMessage, messageLengths, List.map_append, ha, hb]
  | hash role person body ih =>
    simp [Staged.pureMessage, messageLengths, List.map_append, ih,
      Staged.pureMessage_value, Staged.request]

@[simp] theorem pureRoot_lengths (hash : Interpretation) (scope : Scope) (root : Root) :
    ((Staged.pureRoot hash scope root).2.map (fun o => o.request.input.size)) =
      rootLengths root := by
  simp [Staged.pureRoot, rootLengths, List.map_append, Staged.pureMessage_value, Staged.request]

@[simp] theorem signatureInput_size (txid amounts scripts pq : Digest) (suffix : Suffix) :
    (Staged.signatureInput txid amounts scripts pq suffix).size = 129 + suffix.bytes.size := by
  have one : (ByteArray.mk #[0]).size = 1 := by decide
  simp [Staged.signatureInput, txid.property, amounts.property, scripts.property, pq.property, one]

theorem purePlan_lengths (hash : Interpretation) (scope : Scope) (plan : Plan) :
    (purePlan hash scope plan).trace.map (fun o => o.request.input.size) = planLengths plan := by
  cases ht : Staged.pureRoot hash scope plan.txid with
  | mk txid txTrace =>
    cases ha : Staged.pureRoot hash scope plan.auth with
    | mk auth authTrace =>
      have htx := pureRoot_lengths hash scope plan.txid
      have hau := pureRoot_lengths hash scope plan.auth
      simp only [ht] at htx
      simp only [ha] at hau
      cases hs : plan.signing with
      | none => simp [purePlan, planLengths, ht, ha, hs, List.map_append, htx, hau]
      | some signing =>
        cases hm : Staged.pureRoot hash scope signing.amounts with
        | mk amounts amountsTrace =>
          cases hc : Staged.pureRoot hash scope signing.scripts with
          | mk scripts scriptsTrace =>
            cases hp : Staged.pureRoot hash scope signing.pqSpent with
            | mk pq pqTrace =>
              have ham := pureRoot_lengths hash scope signing.amounts
              have hsc := pureRoot_lengths hash scope signing.scripts
              have hpq := pureRoot_lengths hash scope signing.pqSpent
              simp only [hm] at ham
              simp only [hc] at hsc
              simp only [hp] at hpq
              simp [purePlan, planLengths, signingLengths, ht, ha, hs, hm, hc, hp,
                List.map_append, List.map_map, Staged.request, htx, hau, ham, hsc, hpq,
                List.append_assoc]

/-- Any successful checked run with truthful replies has exactly the source
plan's schedule. Availability is not assumed. Failure prefixes need separate
observation at the exchange boundary: the production error drops the trace. -/
theorem runPlan_success_lengths (hash : Interpretation) (exchange : Staged.Exchange)
    (truth : Staged.TruthfulOnSuccess hash exchange) (scope : Scope) (plan : Plan)
    (limit : Nat) (result : Result) (success : runPlan exchange scope plan limit = .ok result) :
    result.trace.map (fun o => o.request.input.size) = planLengths plan := by
  obtain ⟨_, rfl⟩ := runPlan_success_sound hash exchange truth scope plan limit result success
  exact purePlan_lengths hash scope plan

/-- Cached signing extends exactly the already present root trace; spent-vector
roots are each evaluated once, while every selected suffix gets its own call. -/
theorem signCached_lengths (scope : Scope) (roots : Result) (signing : SignPlan) :
    ((Zcash.Experimental.NU8.Coins.signCached scope roots signing).trace.map
      (fun o => o.request.input.size)) =
      roots.trace.map (fun o => o.request.input.size) ++ signingLengths signing := by
  cases hm : Staged.pureRoot Zcash.Primitives.Blake2b256.hash scope signing.amounts with
  | mk amounts amountsTrace =>
    cases hc : Staged.pureRoot Zcash.Primitives.Blake2b256.hash scope signing.scripts with
    | mk scripts scriptsTrace =>
      cases hp : Staged.pureRoot Zcash.Primitives.Blake2b256.hash scope signing.pqSpent with
      | mk pq pqTrace =>
        have ham := pureRoot_lengths Zcash.Primitives.Blake2b256.hash scope signing.amounts
        have hsc := pureRoot_lengths Zcash.Primitives.Blake2b256.hash scope signing.scripts
        have hpq := pureRoot_lengths Zcash.Primitives.Blake2b256.hash scope signing.pqSpent
        simp only [hm] at ham
        simp only [hc] at hsc
        simp only [hp] at hpq
        simp [Zcash.Experimental.NU8.Coins.signCached, signingLengths, hm, hc, hp,
          List.map_append, List.map_map, Function.comp_def, Staged.request, ham, hsc, hpq,
          List.append_assoc]

/-- Instantiation for the real field constructor, including selected signing
sites and the spent vectors supplied by the owning resolution route. -/
theorem builtPlan_success_lengths (hash : Interpretation) (exchange : Staged.Exchange)
    (truth : Staged.TruthfulOnSuccess hash exchange) (scope : Scope) (fields : Fields)
    (work : Option (Coins × List Signing)) (limit : Nat) (result : Result)
    (success : runPlan exchange scope (Build.plan fields work) limit = .ok result) :
    result.trace.map (fun o => o.request.input.size) = planLengths (Build.plan fields work) :=
  runPlan_success_lengths hash exchange truth scope _ limit result success

/-- The locally executed BLAKE route has the same source-derived schedule.
The existing input-budget premise is distinct from this operation accounting. -/
theorem concretePlan_lengths (scope : Scope) (plan : Plan) (limit : Nat)
    (within : Fits plan limit) :
    ∃ result, concretePlan scope plan limit = .ok result ∧
      result.trace.map (fun o => o.request.input.size) = planLengths plan := by
  refine ⟨purePlan Zcash.Primitives.Blake2b256.Model.hash scope plan, ?_, ?_⟩
  · exact concretePlan_model scope plan limit within
  · exact purePlan_lengths _ scope plan

/-- Fixed boundary probes account for both empty finalization and a block
boundary. SHA probes distinguish a one-block digest input from padding spill. -/
theorem block_boundaries :
    blakeBlocks 0 = 1 ∧ blakeBlocks 128 = 1 ∧ blakeBlocks 129 = 2 ∧
    shaBlocks 55 = 1 ∧ shaBlocks 56 = 2 ∧ shaBlocks 32 = 1 := by decide

/-- Any observed initial segment has no more calls, bytes, or local BLAKE
compression calls than the independent complete schedule. -/
theorem prefix_bounds (pre suffix : List Nat) :
    calls pre ≤ calls (pre ++ suffix) ∧
    bytes pre ≤ bytes (pre ++ suffix) ∧
    blocks pre ≤ blocks (pre ++ suffix) := by
  simp [calls, bytes, blocks, List.length_append, List.sum_append, List.map_append]

/-- Prefix bounds for any exchange observation established to be a prefix;
this hypothesis is an association obligation, not a claim that the current
error result retains the exchange trace. -/
theorem prefix_budget (plan : Plan) (seen rest : List Nat)
    (associated : seen ++ rest = planLengths plan) :
    calls seen ≤ (budget plan).invocations ∧
    bytes seen ≤ (budget plan).messageBytes ∧
    blocks seen ≤ (budget plan).compressions := by
  have h := prefix_bounds seen rest
  simpa [budget, associated] using h

namespace Attempts

/-- A journal records requests when they are sent, including the request that
receives an error or an invalid reply. It does not record provider internals. -/
structure Logged (α : Type) where
  result : Except Staged.Error α
  lengths : List Nat

def pure (x : α) : Logged α := ⟨.ok x, []⟩

def bind (x : Logged α) (next : α → Logged β) : Logged β :=
  match x.result with
  | .error e => ⟨.error e, x.lengths⟩
  | .ok value =>
    let y := next value
    ⟨y.result, x.lengths ++ y.lengths⟩

def call (handle : Staged.Handler) (rows : List (Role × Batch.Request)) :
    Logged (List Observation) :=
  ⟨handle rows, rows.map (fun row => row.2.input.size)⟩

/-- The wrapper calls the original handler, and merely logs its arguments.
All message construction, request construction, hashing and reply checking
are the owner's original functions. -/
def message (handle : Staged.Handler) (scope : Scope) : Message → Logged (ByteArray × List Observation)
  | .bytes b => pure (b, [])
  | .cat a b =>
    bind (message handle scope a) fun (av, atr) =>
    bind (message handle scope b) fun (bv, bt) =>
      pure (av ++ bv, atr ++ bt)
  | .hash role person body =>
    bind (message handle scope body) fun (input, trace) =>
    bind (call handle [(role, Staged.request scope role person input)]) fun rows =>
      match rows with
      | [row] => pure (row.digest.val, trace ++ [row])
      | _ => ⟨.error (.batch .wrongCardinality), []⟩

def root (handle : Staged.Handler) (scope : Scope) (r : Root) : Logged (Digest × List Observation) :=
  bind (message handle scope r.body) fun (input, trace) =>
  bind (call handle [(r.role, Staged.request scope r.role r.person input)]) fun rows =>
    match rows with
    | [row] => pure (row.digest, trace ++ [row])
    | _ => ⟨.error (.batch .wrongCardinality), []⟩

@[simp] theorem message_erasure (handle : Staged.Handler) (scope : Scope) (m : Message) :
    (message handle scope m).result = Staged.executeMessage handle scope m := by
  induction m with
  | bytes b => rfl
  | cat a b ha hb =>
    cases h : (message handle scope a).result with
    | error e => simp [Staged.executeMessage, message, bind, h, ← ha, Bind.bind, Except.bind]
    | ok av =>
      cases av with
      | mk av atr =>
        cases h' : (message handle scope b).result with
        | error e => simp [Staged.executeMessage, message, bind, h, h', ← ha, ← hb, Bind.bind, Except.bind]
        | ok bv =>
          cases bv
          simp [Staged.executeMessage, message, bind, pure, h, h', ← ha, ← hb, Bind.bind, Except.bind]
          rfl
  | hash role person body ih =>
    cases h : (message handle scope body).result with
    | error e => simp [Staged.executeMessage, message, bind, h, ← ih, Bind.bind, Except.bind]
    | ok bv =>
      cases bv with
      | mk input trace =>
        cases hr : handle [(role, Staged.request scope role person input)] with
        | error e => simp [Staged.executeMessage, message, bind, call, h, hr, ← ih, Bind.bind, Except.bind]
        | ok rows =>
          cases rows with
          | nil => simp [Staged.executeMessage, message, bind, call, h, hr, ← ih, Bind.bind, Except.bind]; rfl
          | cons row rest =>
            cases rest <;> simp [Staged.executeMessage, message, bind, call, pure, h, hr, ← ih, Bind.bind, Except.bind] <;> rfl

@[simp] theorem root_erasure (handle : Staged.Handler) (scope : Scope) (r : Root) :
    (root handle scope r).result = Staged.executeRoot handle scope r := by
  cases h : (message handle scope r.body).result with
  | error e => simp [Staged.executeRoot, root, bind, h, ← message_erasure, Bind.bind, Except.bind]
  | ok bv =>
    cases bv with
    | mk input trace =>
      cases hr : handle [(r.role, Staged.request scope r.role r.person input)] with
      | error e => simp [Staged.executeRoot, root, bind, call, h, hr, ← message_erasure, Bind.bind, Except.bind]
      | ok rows =>
        cases rows with
        | nil => simp [Staged.executeRoot, root, bind, call, h, hr, ← message_erasure, Bind.bind, Except.bind]; rfl
        | cons row rest =>
          cases rest <;> simp [Staged.executeRoot, root, bind, call, pure, h, hr, ← message_erasure, Bind.bind, Except.bind] <;> rfl

/-- A successful computation exhausts its schedule; a failure stops at a
prefix. The predicate applies equally to invalid replies and transport errors. -/
def Valid (schedule : List Nat) (w : Logged α) (P : α → Prop) : Prop :=
  (∃ rest, w.lengths ++ rest = schedule) ∧
  ∀ value, w.result = .ok value → w.lengths = schedule ∧ P value

theorem valid_pure (value : α) (P : α → Prop) (h : P value) :
    Valid [] (pure value) P := by
  constructor
  · exact ⟨[], rfl⟩
  · intro v hv
    simp [pure] at hv
    subst v
    exact ⟨rfl, h⟩

theorem valid_bind (a b : List Nat) (x : Logged α) (f : α → Logged β)
    (P : α → Prop) (Q : β → Prop) (hx : Valid a x P)
    (hf : ∀ value, P value → Valid b (f value) Q) :
    Valid (a ++ b) (bind x f) Q := by
  cases h : x.result with
  | error e =>
    obtain ⟨rest, hr⟩ := hx.1
    constructor
    · refine ⟨rest ++ b, ?_⟩
      simp only [bind, h, ← List.append_assoc, hr]
    · intro value hv
      simp [bind, h] at hv
  | ok value =>
    obtain ⟨ha, hp⟩ := hx.2 value h
    obtain ⟨hy, hsuccess⟩ := hf value hp
    obtain ⟨rest, hr⟩ := hy
    constructor
    · refine ⟨rest, ?_⟩
      simpa only [bind, h, ha, List.append_assoc] using congrArg (fun t => a ++ t) hr
    · intro out hout
      have hyok : (f value).result = .ok out := by
        simpa [bind, h] using hout
      obtain ⟨hl, hq⟩ := hsuccess out hyok
      exact ⟨by simp [bind, h, ha, hl], hq⟩

theorem valid_call (handle : Staged.Handler) (rows : List (Role × Batch.Request)) :
    Valid (rows.map (fun row => row.2.input.size)) (call handle rows) (fun _ => True) := by
  constructor
  · exact ⟨[], by simp [call]⟩
  · intro v hv
    exact ⟨rfl, trivial⟩

/-- All attempted calls in a message, including the failing call, form an
initial segment of its field-derived schedule. On success the segment is
complete and the returned byte count is fixed. -/
theorem message_valid (handle : Staged.Handler) (scope : Scope) (m : Message) :
    Valid (messageLengths m) (message handle scope m)
      (fun result => result.1.size = m.size) := by
  induction m with
  | bytes b =>
    simpa [message, messageLengths, Message.size] using
      valid_pure (b, ([] : List Observation)) (fun v => v.1.size = b.size) rfl
  | cat a b ha hb =>
    simp only [message, messageLengths, Message.size]
    apply valid_bind _ _ _ _ (fun v => v.1.size = a.size)
    · exact ha
    · intro av hav
      rw [← List.append_nil (messageLengths b)]
      apply valid_bind _ _ _ _ (fun v : ByteArray × List Observation => v.1.size = b.size)
      · exact hb
      · intro bv hbv
        apply valid_pure
        simp [hav, hbv]
  | hash role person body ih =>
    simp only [message, messageLengths, Message.size]
    apply valid_bind _ _ _ _ (fun v => v.1.size = body.size)
    · exact ih
    · intro bv hbv
      rcases bv with ⟨input, trace⟩
      have hc := valid_call handle [(role, Staged.request scope role person input)]
      simp only [List.map_cons, List.map_nil, Staged.request] at hc
      rw [hbv] at hc
      change Valid ([body.size] ++ []) _ _
      apply valid_bind _ _ _ _ (fun _ => True)
      · exact hc
      · intro rows _
        cases rows with
        | nil =>
          constructor
          · exact ⟨[], rfl⟩
          · intro v hv; cases hv
        | cons row rest =>
          cases rest with
          | nil =>
            apply valid_pure
            exact row.digest.property
          | cons x xs =>
            constructor
            · exact ⟨[], rfl⟩
            · intro v hv; cases hv

theorem root_valid (handle : Staged.Handler) (scope : Scope) (r : Root) :
    Valid (rootLengths r) (root handle scope r) (fun _ => True) := by
  unfold rootLengths root
  apply valid_bind _ _ _ _ (fun v => v.1.size = r.body.size)
  · exact message_valid handle scope r.body
  · intro bv hbv
    rcases bv with ⟨input, trace⟩
    have hc := valid_call handle [(r.role, Staged.request scope r.role r.person input)]
    simp only [List.map_cons, List.map_nil, Staged.request] at hc
    rw [hbv] at hc
    change Valid ([r.body.size] ++ []) _ _
    apply valid_bind _ _ _ _ (fun _ => True)
    · exact hc
    · intro rows _
      cases rows with
      | nil =>
        constructor
        · exact ⟨[], rfl⟩
        · intro v hv; cases hv
      | cons row rest =>
        cases rest with
        | nil => exact valid_pure _ _ trivial
        | cons x xs =>
          constructor
          · exact ⟨[], rfl⟩
          · intro v hv; cases hv

@[simp] theorem bind_result (x : Logged α) (next : α → Logged β) :
    (bind x next).result = (x.result >>= fun value => (next value).result) := by
  cases h : x.result <;> simp [bind, h, Bind.bind, Except.bind]

@[simp] theorem pure_result (x : α) : (pure x).result = .ok x := rfl
@[simp] theorem call_result (handle : Staged.Handler) (rows : List (Role × Batch.Request)) :
    (call handle rows).result = handle rows := rfl

/-- Instrument the owner's control flow. Every operation itself, including
the signing batch and its order, is delegated to the owner. -/
def execute (handle : Staged.Handler) (scope : Scope) (plan : Plan) : Logged Result :=
  bind (root handle scope plan.txid) fun (txid, txTrace) =>
  bind (root handle scope plan.auth) fun (auth, authTrace) =>
  match plan.signing with
  | none => pure ⟨txid, auth, [], txTrace ++ authTrace⟩
  | some signing =>
    bind (root handle scope signing.amounts) fun (amounts, amountsTrace) =>
    bind (root handle scope signing.scripts) fun (scripts, scriptsTrace) =>
    bind (root handle scope signing.pqSpent) fun (pq, pqTrace) =>
    let rows := signing.suffixes.map fun suffix =>
      (Role.signature, Staged.request scope .signature signing.person
        (Staged.signatureInput txid amounts scripts pq suffix) (some suffix.request))
    bind (call handle rows) fun observations =>
      pure ⟨txid, auth, observations.map Observation.digest,
        txTrace ++ authTrace ++ amountsTrace ++ scriptsTrace ++ pqTrace ++ observations⟩

theorem execute_erasure (handle : Staged.Handler) (scope : Scope) (plan : Plan) :
    (execute handle scope plan).result = Staged.execute handle scope plan := by
  cases hs : plan.signing with
  | none =>
    simp only [execute, Staged.execute, hs, bind_result, root_erasure, pure_result]
    rfl
  | some signing =>
    simp only [execute, Staged.execute, hs, bind_result, root_erasure, call_result, pure_result]
    rfl

theorem execute_valid (handle : Staged.Handler) (scope : Scope) (plan : Plan) :
    Valid (planLengths plan) (execute handle scope plan) (fun _ => True) := by
  simp only [execute, planLengths, List.append_assoc]
  apply valid_bind _ _ _ _ (fun _ => True)
  · exact root_valid handle scope plan.txid
  · intro tx _
    apply valid_bind _ _ _ _ (fun _ => True)
    · exact root_valid handle scope plan.auth
    · intro au _
      rcases tx with ⟨txid, txTrace⟩
      rcases au with ⟨auth, authTrace⟩
      cases hs : plan.signing with
      | none => exact valid_pure _ _ trivial
      | some signing =>
        simp only [signingLengths, List.append_assoc]
        apply valid_bind _ _ _ _ (fun _ => True)
        · exact root_valid handle scope signing.amounts
        · intro am _
          apply valid_bind _ _ _ _ (fun _ => True)
          · exact root_valid handle scope signing.scripts
          · intro sc _
            apply valid_bind _ _ _ _ (fun _ => True)
            · exact root_valid handle scope signing.pqSpent
            · intro pq _
              rcases am with ⟨amounts, amountsTrace⟩
              rcases sc with ⟨scripts, scriptsTrace⟩
              rcases pq with ⟨pq, pqTrace⟩
              rw [← List.append_nil (signing.suffixes.map (fun s => 129 + s.bytes.size))]
              apply valid_bind _ _ _ _ (fun _ => True)
              · simpa [List.map_map, Function.comp_def, Staged.request] using
                  valid_call handle (signing.suffixes.map fun suffix =>
                    (Role.signature, Staged.request scope .signature signing.person
                      (Staged.signatureInput txid amounts scripts pq suffix) (some suffix.request)))
              · intro observations _
                exact valid_pure _ _ trivial

/-- Include the owner's preflight: budget refusal sends no requests. -/
def run (exchange : Staged.Exchange) (scope : Scope) (plan : Plan) (limit : Nat) : Logged Result :=
  if Fits plan limit then execute (Staged.checked exchange) scope plan
  else ⟨.error .budget, []⟩

theorem run_erasure (exchange : Staged.Exchange) (scope : Scope) (plan : Plan) (limit : Nat) :
    (run exchange scope plan limit).result = runPlan exchange scope plan limit := by
  by_cases h : Fits plan limit
  · simp [run, runPlan, h, execute_erasure]
  · simp [run, runPlan, h]

/-- Every checked run, even a transport failure, bad reply, or budget refusal,
has an actual attempted-request prefix of the independent plan schedule. -/
theorem run_prefix (exchange : Staged.Exchange) (scope : Scope) (plan : Plan) (limit : Nat) :
    ∃ rest, (run exchange scope plan limit).lengths ++ rest = planLengths plan := by
  by_cases h : Fits plan limit
  · simpa [run, h] using (execute_valid (Staged.checked exchange) scope plan).1
  · exact ⟨planLengths plan, by simp [run, h]⟩

theorem run_budget (exchange : Staged.Exchange) (scope : Scope) (plan : Plan) (limit : Nat) :
    calls (run exchange scope plan limit).lengths ≤ (budget plan).invocations ∧
    bytes (run exchange scope plan limit).lengths ≤ (budget plan).messageBytes ∧
    blocks (run exchange scope plan limit).lengths ≤ (budget plan).compressions := by
  obtain ⟨rest, h⟩ := run_prefix exchange scope plan limit
  exact prefix_budget plan _ rest h

end Attempts

end Zcash.Experimental.NU8.Resources.Hash
