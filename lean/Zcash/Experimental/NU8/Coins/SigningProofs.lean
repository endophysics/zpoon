module
import all Init.Data.String.Defs

public import Zcash.Experimental.NU8.Coins.SigningExec
public import Zcash.Experimental.NU8.Coins.InventorySpec
public import Zcash.Experimental.NU8.Coins.FrameProofs
public import Zcash.Transaction.Digest.V7.Proofs
public import Zcash.Primitives.Blake2b256.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Coins

open Zcash.Transaction.Digest.V7 Zcash.Primitives.Blake2b256 Zcash.Encoding.Fields

/-- The suffix result interpreted under the mathematical hash, retaining the
source's cached roots and trace. -/
def cachedMeaning (scope : Scope) (roots : Result) (plan : SignPlan) : Result := Id.run do
  let (amounts, amountsTrace) := Staged.pureRoot Model.hash scope plan.amounts
  let (scripts, scriptsTrace) := Staged.pureRoot Model.hash scope plan.scripts
  let (pq, pqTrace) := Staged.pureRoot Model.hash scope plan.pqSpent
  let observations := plan.suffixes.map fun suffix =>
    let input := Staged.signatureInput roots.txid amounts scripts pq suffix
    let req := Staged.request scope .signature plan.person input (some suffix.request)
    ⟨Role.signature, req, Model.hash plan.person input⟩
  return ⟨roots.txid, roots.auth, observations.map Observation.digest,
    roots.trace ++ amountsTrace ++ scriptsTrace ++ pqTrace ++ observations⟩

theorem signCached_model (scope roots plan) :
    signCached scope roots plan = cachedMeaning scope roots plan := by
  have hashEq : Zcash.Primitives.Blake2b256.hash = Model.hash := by
    funext p b
    exact Zcash.Primitives.Blake2b256.hash_eq_model p b
  simp [signCached, cachedMeaning, hashEq]

/-- Independent eligibility and model messages; original-byte provenance is
provided separately by Original, not presumed for arbitrary Frame values. -/
def Signed (p : Parameters) (r : Resolved) (s : Option Computed) : Prop :=
  match r.frame.body with
  | .old _ => s = none
  | .modern view roots =>
    Agrees (signingQuery p r).branch view.envelope.header.branch ∧
    ∃ rows, Zcash.Transaction.Digest.V7.Eligible view r.frame.request.ordinal (signingCoins r) r.frame.request.selection rows ∧
      Fits (Build.plan (fields view) (some (signingCoins r, rows))) p.budget ∧
      s = some ⟨signingQuery p r, view, some (signingCoins r, rows),
        cachedMeaning (signingQuery p r).scope roots (Build.sign (signingCoins r) rows)⟩

/-- Sharing the preimages preserves the full result, including errors and traces,
for arbitrary input, not only for a valid or well-associated frame. -/
theorem sign_unshared (p : Parameters) (r : Resolved) :
    sign p r = (do
      match r.frame.body with
      | .old _ => return none
      | .modern view roots =>
        let q := signingQuery p r
        if Agrees q.branch view.envelope.header.branch then
          let rows ← (select view q.scope.occurrence (signingCoins r) r.frame.request.selection).mapError signingError
          let work : Work := some (signingCoins r, rows)
          if Fits (Build.plan (fields view) work) q.budget then
            return some ⟨q, view, work, signCached q.scope roots (Build.sign (signingCoins r) rows)⟩
          else throw "budget"
        else throw "branch") := rfl

theorem sign_iff (p : Parameters) (r : Resolved) (s : Option Computed) :
    sign p r = .ok s ↔ Signed p r s := by
  cases h : r.frame.body with
  | old b => simp [sign_unshared, Signed, h, pure, Except.pure, eq_comm]
  | modern v roots =>
    by_cases hb : Agrees (some p.epoch) v.envelope.header.branch
    · cases hs : select v r.frame.request.ordinal (signingCoins r) r.frame.request.selection with
      | error e =>
        simp [sign_unshared, Signed, h, signingQuery, hb, hs, ← select_iff, bind, Except.bind, Except.mapError]
      | ok rows =>
        by_cases hf : Fits (Build.plan (fields v) (some (signingCoins r, rows))) p.budget
        · simp [sign_unshared, Signed, h, signingQuery, hb, hs, hf, ← select_iff,
            bind, Except.bind, pure, Except.pure, Except.mapError, signCached_model, eq_comm]
        · simp [sign_unshared, Signed, h, signingQuery, hb, hs, hf, ← select_iff, bind, Except.bind, Except.mapError]
    · simp [sign_unshared, Signed, h, signingQuery, hb]

theorem signing_fidelity (r : Resolved) :
    Fidelity (signingCoins r) (legacySpent r.spent) (pqSpent r.spent) := ⟨rfl, rfl⟩

/-- Alignment independently yields the two ordered outpoint projections and
the representability conditions consumed by the digest construction. -/
theorem Aligned.signing_projections {inputs spent} (a : Aligned inputs spent) :
    (legacySpent spent).map (·.outpoint) =
      inputs.filterMap (fun i => if i.kind = .legacy then some i.point else none) ∧
    (pqSpent spent).map (·.outpoint) =
      inputs.filterMap (fun i => if i.kind = .pq then some i.point else none) ∧
    (∀ c ∈ legacySpent spent, I64InRange c.output.value ∧
      c.output.scriptPubKey.size ≤ maxCompactSize64) ∧
    (∀ c ∈ pqSpent spent, I64InRange c.output.value) := by
  induction a with
  | nil => simp [legacySpent, pqSpent]
  | @cons i c is cs m rest ih =>
    obtain ⟨hl, hp, hlegacy, hpq⟩ := ih
    have point : c.point = i.point := m.1
    have value : I64InRange c.payload.value := m.2.2.1
    cases payload : c.payload with
    | legacy o =>
      have kind : i.kind = .legacy := by
        simpa [payload, Payload.kind] using m.2.1.symm
      have size : o.scriptPubKey.size ≤ maxCompactSize64 := by
        simpa [payload] using m.2.2.2
      have amount : I64InRange o.value := by simpa [payload, Payload.value] using value
      simp [legacySpent, pqSpent] at hl hp hlegacy hpq
      simp [legacySpent, pqSpent, payload, kind, point, hl, hp, amount, size]
      exact ⟨hlegacy, hpq⟩
    | pq o =>
      have kind : i.kind = .pq := by
        simpa [payload, Payload.kind] using m.2.1.symm
      have amount : I64InRange o.value := by simpa [payload, Payload.value] using value
      simp [legacySpent, pqSpent] at hl hp hlegacy hpq
      simp [legacySpent, pqSpent, payload, kind, point, hl, hp, amount]
      exact ⟨hlegacy, hpq⟩

private theorem filterMap_none {α β} (xs : List α) :
    xs.filterMap (fun _ => (none : Option β)) = [] := by
  induction xs <;> simp_all

/-- Successful resolution alone supplies digest coin alignment; signing
success is not needed to establish outpoints, order or representability. -/
theorem aligned_coinsMatch {r : Resolved} {v roots}
    (aligned : Aligned r.frame.inputs r.spent)
    (body : r.frame.body = .modern v roots) :
    CoinsMatch v r.frame.request.ordinal (signingCoins r) := by
  obtain ⟨legacy, pq, legacyRange, pqRange⟩ := aligned.signing_projections
  refine ⟨rfl, ?_, ?_, legacyRange, pqRange⟩
  · cases h : v.transparent with
    | none => simpa [signingCoins, Frame.inputs, body, modernInputs, inputLists, h] using legacy
    | some t => simpa [signingCoins, Frame.inputs, body, modernInputs, inputLists, h,
        Function.comp_def, filterMap_none] using legacy
  · cases h : v.transparent with
    | none => simpa [signingCoins, Frame.inputs, body, modernInputs, inputLists, h] using pq
    | some t => simpa [signingCoins, Frame.inputs, body, modernInputs, inputLists, h,
        Function.comp_def, filterMap_none] using pq

/-- The projections partition the entire vector: no payload is discarded or
counted in both kinds, even before alignment to the original input lists. -/
theorem spent_partition_length (spent : List Coin) :
    (legacySpent spent).length + (pqSpent spent).length = spent.length := by
  induction spent with
  | nil => rfl
  | cons c cs ih =>
    cases h : c.payload <;> simp [legacySpent, pqSpent, h] at ih ⊢ <;> omega

/-- Adding the signing children to the original root computation is exactly
the existing complete plan, including every trace observation. -/
theorem cachedMeaning_plan (scope : Scope) (f : Fields) (coins : Zcash.Transaction.Digest.V7.Coins)
    (rows : List Signing) :
    cachedMeaning scope (purePlan Model.hash scope (Build.plan f none)) (Build.sign coins rows) =
      purePlan Model.hash scope (Build.plan f (some (coins, rows))) := by
  simp [cachedMeaning, purePlan, Build.plan]

/-- Actual source composition: one original occurrence, one cached identity,
and the same resolved vector feed the full existing signing computation. -/
theorem signed_original {p x r out v roots}
    (original : Original p x r.frame)
    (aligned : Aligned r.frame.inputs r.spent)
    (body : r.frame.body = .modern v roots)
    (success : sign p r = .ok (some out)) :
    out.view = v ∧ out.query.scope.occurrence = x.ordinal ∧
    r.frame.txid = digestPoint out.result.txid ∧
    Computation Model.hash (signingQuery p r) out ∧
    CoinsMatch out.view x.ordinal (signingCoins r) ∧
    Fidelity (signingCoins r) (legacySpent r.spent) (pqSpent r.spent) ∧
    ∃ rows, Zcash.Transaction.Digest.V7.Eligible out.view x.ordinal (signingCoins r) r.frame.request.selection rows ∧
      out.result.signatures = rows.map (fun s => Model.hash
        (Zcash.Transaction.Digest.V5.domain "ZcashSigHash_v7_")
        (Meaning.preimage Model.hash out.result.txid (signingCoins r) s)) := by
  have request := original.request
  obtain ⟨originalOut, originalCalc, originalView, originalResult, identity⟩ := original.modern body
  have hs := (sign_iff p r (some out)).1 success
  simp only [Signed, body] at hs
  obtain ⟨branch, rows, eligible, fits, outEq⟩ := hs
  have rootWork : originalOut.work = none := by
    simpa [rootsQuery, Requested] using originalCalc.ready.requested
  have originalPlan : roots = purePlan Model.hash (signingQuery p r).scope
      (Build.plan (fields v) none) := by
    rw [← originalResult, originalCalc.observed, ← Build.to_source]
    simp [rootsQuery, signingQuery, request, originalView, rootWork]
  have resultEq : cachedMeaning (signingQuery p r).scope roots (Build.sign (signingCoins r) rows) =
      purePlan Model.hash (signingQuery p r).scope
        (Meaning.plan (fields v) (some (signingCoins r, rows))) := by
    rw [originalPlan, cachedMeaning_plan, Build.to_source]
  have source : Source (signingQuery p r).cursor v := by
    simpa [signingQuery, rootsQuery, request, originalView] using originalCalc.ready.original
  have capacity : Allowed (signingQuery p r).budget v := by
    simpa [signingQuery, rootsQuery, request, originalView] using originalCalc.ready.capacity
  have ready : Ready (signingQuery p r) v (some (signingCoins r, rows)) := by
    refine ⟨source, capacity, branch, ?_, ?_⟩
    · exact ⟨rows, eligible, rfl⟩
    · simpa [Build.to_source, signingQuery] using fits
  have computed := ready.constructs (Provider.localHash)
  rw [← resultEq, ← Option.some.inj outEq] at computed
  have computation : Computation Model.hash (signingQuery p r) out :=
    (concrete_iff _ _).1 computed
  have resolved := computation.resolved (coins := signingCoins r)
    (selection := r.frame.request.selection) (legacy := legacySpent r.spent)
    (pq := pqSpent r.spent) rfl (signing_fidelity r)
  have viewEq : out.view = v := by rw [Option.some.inj outEq]
  have txidEq : out.result.txid = originalOut.result.txid :=
    computation.messages.same_txid originalCalc.messages (by rw [viewEq, originalView])
  refine ⟨viewEq, ?_, ?_, computation, ?_, signing_fidelity r, ?_⟩
  · simpa [signingQuery, request] using
      congrArg (fun q : Query => q.scope.occurrence) computation.query
  · rw [identity, txidEq]
  · simpa [viewEq, request] using aligned_coinsMatch aligned body
  · simpa [signingQuery, signingCoins, request] using resolved

end Zcash.Experimental.NU8.Coins
