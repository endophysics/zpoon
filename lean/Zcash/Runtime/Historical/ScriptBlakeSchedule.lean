module

import all Init.System.ST
import all Zcash.Transaction.Digest.V5.StagedProofs
public import Zcash.Runtime.Historical.ScriptBackendSchema
public import Zcash.Validation.Historical.ScriptDigestProofs

@[expose] public section

namespace Zcash.Runtime.Historical.ScriptBlakeSchedule

open Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch (Request Reply)
open Zcash.Transaction.Digest.V5 (Node)
open Zcash.Transaction.Digest.V5.Staged
open Zcash.Transaction.SignatureDigest
open Zcash.Validation.Historical
open ScriptBackend (BlakeFits)

/-- The non-input fields in every request constructed from this scope. The
preimage bound is separate: it holds on each compiled frontier. -/
def ScopeFits (s : Scope) : Prop :=
  s.job < 2 ^ 64 ∧ s.occurrence < 2 ^ 64 ∧ s.index < 2 ^ 64 ∧
  s.signingRequest.all (· < 2 ^ 64) ∧ s.version.all (fun v => v == 3 || v == 4 || v == 6)

private theorem layer_coordinates (scope : Scope) :
    ∀ w : Work, ∀ r ∈ (w.layer scope).requests,
      ∃ stage person, r = scope.request stage person r.input
  | .done .. => by simp [Work.layer, Layer.pure]
  | .hash stage person leading children suffix => by
    intro r member
    rw [Work.layer] at member
    split at member
    · simp only [Layer.map, Layer.ask, List.mem_singleton] at member
      subst r
      exact ⟨stage, person, rfl⟩
    · exact children_coordinates scope children r member
where
  children_coordinates (scope : Scope) :
      ∀ ws : List Work, ∀ r ∈ (Work.layerChildren scope ws).requests,
        ∃ stage person, r = scope.request stage person r.input
    | [] => by simp [Work.layerChildren, Layer.pure]
    | head :: tail => by
      intro r member
      simp only [Work.layerChildren, Layer.cons, List.mem_append] at member
      exact member.elim (layer_coordinates scope head r) (children_coordinates scope tail r)

/-- The actual next request batch has legal coordinates and full input
storage, before the exchange can be invoked. -/
theorem layer_fits (hash : Interpretation) {scope : Scope} (coordinates : ScopeFits scope)
    {w : Work} {limit : Nat} (width : w.Fits limit) (storage : limit < 2 ^ 64) :
    ∀ r ∈ (w.layer scope).requests, BlakeFits r := by
  obtain ⟨_, _, _, _, _, fitted⟩ := layer_correct hash scope limit w
  intro r member
  have size := (fitted width).1 r.input (List.mem_map_of_mem member)
  obtain ⟨stage, person, request⟩ := layer_coordinates scope w r member
  rw [request]
  exact ⟨Nat.lt_of_le_of_lt size storage, coordinates⟩

/-- A legal batch may advance the service world but must return the original
ordered personalized replies. In particular, this contract does not supply
success for malformed or unrepresentable requests. -/
def ExchangeReady (answer : List Request → List Reply) {ε σ : Type}
    (exchange : List Request → EST ε σ (List Reply)) (idle : ST.Internal.Void σ → Prop) : Prop :=
  ∀ requests, (∀ r ∈ requests, BlakeFits r) → ∀ w, idle w →
    ∃ t, exchange requests w = .ok (answer requests) t ∧ idle t

private theorem run_work {ε σ : Type} (hash : Interpretation) (answer : List Request → List Reply)
    (truth : ∀ requests, Batch.Truthful hash requests (answer requests))
    (exchange : List Request → EST ε σ (List Reply)) {idle : ST.Internal.Void σ → Prop}
    (provider : ExchangeReady answer exchange idle) {scope : Scope} (coordinates : ScopeFits scope)
    {limit : Nat} (storage : limit < 2 ^ 64) (fuel : Nat) (work : Work)
    (enough : work.weight ≤ fuel) (fits : work.Fits limit) {w} (ready : idle w) :
    ∃ t, runWorkM exchange scope limit fuel work w = .ok (.ok (work.eval hash)) t ∧ idle t := by
  induction fuel generalizing work w with
  | zero =>
    cases work with
    | done stage value => exact ⟨w, rfl, ready⟩
    | hash stage person leading children suffix => simp [Work.weight] at enough
  | succ fuel ih =>
    cases work with
    | done stage value => exact ⟨w, rfl, ready⟩
    | hash stage person leading children suffix =>
      let work := Work.hash stage person leading children suffix
      obtain ⟨remaining, fill, value, weight, progress, fitted⟩ := layer_correct hash scope limit work
      obtain ⟨messages, nextFits⟩ := fitted fits
      have notEmpty : 0 < (work.layer scope).requests.length := progress (by
        simp only [work, Work.weight]; omega)
      change work.weight ≤ fuel + 1 at enough
      have fewer : remaining.weight ≤ fuel := by omega
      have planned := Batch.planWithin_ok (work.layer scope).requests messages
      have checked := Batch.check_truthful (truth (work.layer scope).requests)
      have consumed := fill []
      simp only [List.append_nil] at consumed
      have legal := layer_fits hash coordinates fits storage
      cases req : (work.layer scope).requests with
      | nil => simp [req] at notEmpty
      | cons head tail =>
        rw [req] at legal checked consumed
        obtain ⟨middle, delivered, nextReady⟩ := provider (head :: tail) legal w ready
        obtain ⟨t, finished, stillReady⟩ := ih remaining fewer nextFits nextReady
        refine ⟨t, ?_, stillReady⟩
        change runWorkM exchange scope limit (fuel + 1) work w = .ok (.ok (work.eval hash)) t
        unfold runWorkM
        dsimp only
        rw [planned, req]
        simp only [bind, EST.bind, delivered, checked]
        rw [show (work.layer scope).fill ((head :: tail).map (fun r : Request =>
          hash r.personalization r.input)) = some (remaining, []) from consumed]
        simpa only [value] using finished

/-- Run the selected dependency schedule with its computed (not caller
chosen) logical limit, using only capacity for each reached native batch. -/
theorem run_selected {ε σ : Type} (hash : Interpretation) (answer : List Request → List Reply)
    (truth : ∀ requests, Batch.Truthful hash requests (answer requests))
    (exchange : List Request → EST ε σ (List Reply)) {idle : ST.Internal.Void σ → Prop}
    (provider : ExchangeReady answer exchange idle) {scope : Scope} (coordinates : ScopeFits scope)
    {node : Node} (storage : required node < 2 ^ 64) {w} (ready : idle w) :
    ∃ t, runSelectedM exchange scope node w = .ok (.ok (node.eval hash)) t ∧ idle t := by
  obtain ⟨t, completed, stillReady⟩ := run_work hash answer truth exchange provider coordinates storage
    (compile node).weight (compile node) (Nat.le_refl _) (within_required node) ready
  exact ⟨t, by simpa only [runSelectedM, required, compile_eval] using completed, stillReady⟩

/-- ZIP 143/243 first selects the active components, then one final message
whose digest slots have fixed width regardless of the primitive values. -/
def ZipWidths (p : Plan) : Prop :=
  (∀ row ∈ p.componentMessages, row.2.2.size < 2 ^ 64) ∧
  ∀ digests bytes, p.finalMessage digests = some bytes → bytes.size < 2 ^ 64

theorem zip_components {job occurrence signing} {view : ScriptZip.View} {ctx : Context} {planned : Plan}
    (jobBound : job < 2 ^ 64) (occurrenceBound : occurrence < 2 ^ 64)
    (signingBound : signing < 2 ^ 64) (indexBound : ctx.targetIndex < 2 ^ 64)
    (width : ZipWidths planned) :
    ∀ r ∈ ScriptZip.componentRequests job occurrence signing view ctx planned, BlakeFits r := by
  intro r member
  obtain ⟨base, baseMem, rfl⟩ := List.mem_map.mp member
  obtain ⟨row, found, rfl⟩ := List.mem_map.mp baseMem
  refine ⟨width.1 row found, jobBound, occurrenceBound, indexBound, decide_eq_true signingBound, ?_⟩
  cases view <;> rfl

theorem zip_final {job occurrence signing} {view : ScriptZip.View} {ctx : Context} {planned : Plan}
    (jobBound : job < 2 ^ 64) (occurrenceBound : occurrence < 2 ^ 64)
    (signingBound : signing < 2 ^ 64) (indexBound : ctx.targetIndex < 2 ^ 64)
    (width : ZipWidths planned) {digests bytes} (built : planned.finalMessage digests = some bytes) :
    BlakeFits (ScriptZip.finalRequest job occurrence signing view ctx planned bytes) := by
  refine ⟨width.2 digests bytes built, jobBound, occurrenceBound, indexBound, decide_eq_true signingBound, ?_⟩
  cases view <;> rfl

/-- The actual two ZIP-143/243 exchanges run with legal requests and give
exactly the result of the same scheduler evaluated with the ideal provider. -/
theorem run_zip {ε σ : Type} (answer : List Request → List Reply)
    (exchange : List Request → EST ε σ (List Reply)) {idle : ST.Internal.Void σ → Prop}
    (provider : ExchangeReady answer exchange idle) {job occurrence signing} {view : ScriptZip.View}
    {ctx : Context} {planned : Plan} (jobBound : job < 2 ^ 64) (occurrenceBound : occurrence < 2 ^ 64)
    (signingBound : signing < 2 ^ 64) (indexBound : ctx.targetIndex < 2 ^ 64)
    (width : ZipWidths planned) {w} (ready : idle w) :
    ∃ t, ScriptZip.runPlanM exchange job occurrence signing view ctx planned w =
      .ok (ScriptZip.runPlanM (m := Id) answer job occurrence signing view ctx planned) t ∧ idle t := by
  let rs := ScriptZip.componentRequests job occurrence signing view ctx planned
  have components : ∃ t, Staged.exchangeNonemptyM exchange rs w =
      .ok (Staged.exchangeNonemptyM (m := Id) answer rs) t ∧ idle t := by
    cases req : rs with
    | nil => exact ⟨w, by simp only [Staged.exchangeNonemptyM]; rfl, ready⟩
    | cons h t =>
      have legal : ∀ r ∈ rs, BlakeFits r :=
        zip_components jobBound occurrenceBound signingBound indexBound width
      obtain ⟨u, sent, resting⟩ := provider rs legal w ready
      refine ⟨u, ?_, resting⟩
      simpa only [req, Staged.exchangeNonemptyM, List.isEmpty_cons, Bool.false_eq_true, ite_false] using sent
  obtain ⟨middle, received, nextReady⟩ := components
  have sentComponents : Staged.exchangeNonemptyM exchange
      (ScriptZip.componentRequests job occurrence signing view ctx planned) w =
        .ok (Staged.exchangeNonemptyM (m := Id) answer
          (ScriptZip.componentRequests job occurrence signing view ctx planned)) middle := received
  unfold ScriptZip.runPlanM
  simp only [bind, EST.bind, sentComponents, pure]
  generalize equation : Batch.check (ScriptZip.componentRequests job occurrence signing view ctx planned)
    (Staged.exchangeNonemptyM (m := Id) answer
      (ScriptZip.componentRequests job occurrence signing view ctx planned)) = checked
  cases checked with
  | error e => exact ⟨middle, rfl, nextReady⟩
  | ok ds =>
    dsimp only
    cases built : planned.finalMessage ds with
    | none => exact ⟨middle, rfl, nextReady⟩
    | some bytes =>
      let requests := [ScriptZip.finalRequest job occurrence signing view ctx planned bytes]
      have legal : ∀ r ∈ requests, BlakeFits r := by
        intro r mem
        have same : r = ScriptZip.finalRequest job occurrence signing view ctx planned bytes :=
          List.mem_singleton.mp mem
        subst r
        exact zip_final jobBound occurrenceBound signingBound indexBound width built
      obtain ⟨t, sent, stillReady⟩ := provider requests legal middle nextReady
      refine ⟨t, ?_, stillReady⟩
      have delivery : exchange [ScriptZip.finalRequest job occurrence signing view ctx planned bytes] middle =
          .ok (answer [ScriptZip.finalRequest job occurrence signing view ctx planned bytes]) t := sent
      simp only [EST.bind, delivery]
      cases Batch.check requests (answer requests) with
      | error => rfl
      | ok ds => cases ds with
        | nil => rfl
        | cons d ds => cases ds <;> rfl

end Zcash.Runtime.Historical.ScriptBlakeSchedule
