module

public import Zcash.Transaction.Digest.V5.Staged
public import Zcash.Primitives.Blake2b256.Batch.Proofs

@[expose] public section

namespace Zcash.Transaction.Digest.V5.Staged

open Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch (Request Reply)

private def answer (interpret : Interpretation) (request : Request) : RawDigest :=
  interpret request.personalization request.input

private def Layer.Fills (interpret : Interpretation) (layer : Layer α) (result : α) : Prop :=
  ∀ rest, layer.fill (layer.requests.map (answer interpret) ++ rest) = some (result, rest)

private theorem Layer.fills_map (f : α → β) {interpret : Interpretation} {layer : Layer α} {value : α}
    (filled : layer.Fills interpret value) : (layer.map f).Fills interpret (f value) := by
  intro rest
  simp only [Layer.map, filled rest, Option.map_some]

private theorem Layer.fills_cons {interpret : Interpretation} {head : Layer α} {tail : Layer (List α)}
    {value : α} {values : List α} (first : head.Fills interpret value)
    (following : tail.Fills interpret values) :
    (head.cons tail).Fills interpret (value :: values) := by
  intro rest
  simp only [Layer.cons, List.map_append, List.append_assoc,
    first (tail.requests.map (answer interpret) ++ rest), following rest, bind, Option.bind]
  rfl

mutual
  def Work.eval (interpret : Interpretation) (work : Work) : RawDigest :=
    match work with
    | .done _ digest => digest
    | .hash _ person leading children suffix =>
      interpret person (message leading (Work.evalChildren interpret children) suffix)
  termination_by structural work

  def Work.evalChildren (interpret : Interpretation) (works : List Work) : List RawDigest :=
    match works with
    | [] => []
    | head :: tail => head.eval interpret :: Work.evalChildren interpret tail
  termination_by structural works
end


private theorem concatDigest_size (leading : ByteArray) (ds : List RawDigest) :
    (ds.foldl (fun out d => out ++ d.val) leading).size = leading.size + 32 * ds.length := by
  induction ds generalizing leading with
  | nil => simp
  | cons digest ds ih =>
    simp only [List.foldl_cons, ih, ByteArray.size_append, digest.property, List.length_cons]
    omega

theorem message_size (leading : ByteArray) (ds : List RawDigest) (suffix : ByteArray) :
    (message leading ds suffix).size = leading.size + 32 * ds.length + suffix.size := by
  simp only [message, ByteArray.size_append, concatDigest_size]

mutual
  theorem compile_eval (interpret : Interpretation) (node : Node) :
      (compile node).eval interpret = node.eval interpret := by
    cases node with
    | hash stage person leading children suffix =>
      simp only [compile, Work.eval, Node.eval, compileChildren_eval interpret children]
  termination_by structural node

  theorem compileChildren_eval (interpret : Interpretation) (nodes : List Node) :
      Work.evalChildren interpret (compileChildren nodes) = Node.evalChildren interpret nodes := by
    cases nodes with
    | nil => rfl
    | cons head tail =>
      simp only [compileChildren, Work.evalChildren, Node.evalChildren,
        compile_eval interpret head, compileChildren_eval interpret tail]
  termination_by structural nodes
end

private theorem completed_values (interpret : Interpretation) (works : List Work) {values : List RawDigest}
    (found : completed works = some values) :
    Work.evalChildren interpret works = values ∧ values.length = works.length ∧ Work.weightChildren works = 0 := by
  induction works generalizing values with
  | nil => simpa [completed, Work.evalChildren, Work.weightChildren] using found
  | cons head tail ih =>
    cases head with
    | hash stage person leading children suffix => simp [completed] at found
    | done stage digest =>
      cases rest : completed tail with
      | none => simp [completed, rest] at found
      | some ds =>
        have same : digest :: ds = values := by simpa [completed, rest] using found
        obtain ⟨answers, length, weight⟩ := ih (by first | exact rest | rfl)
        subst values
        simp [Work.evalChildren, Work.eval, answers, length, Work.weightChildren, Work.weight, weight]

private theorem completed_pending (works : List Work) (found : completed works = none) :
    0 < Work.weightChildren works := by
  induction works with
  | nil => simp [completed] at found
  | cons head tail ih =>
    cases head with
    | done stage digest =>
      cases rest : completed tail with
      | none => simpa [Work.weightChildren, Work.weight] using ih (by first | exact rest | rfl)
      | some ds => simp [completed, rest] at found
    | hash stage person leading children suffix =>
      simp only [Work.weightChildren, Work.weight]
      omega

private theorem fit_append {left right : List Request} {limit : Nat}
    (a : Batch.WithinLimit (left.map Request.input) limit)
    (b : Batch.WithinLimit (right.map Request.input) limit) :
    Batch.WithinLimit ((left ++ right).map Request.input) limit := by
  intro input member
  simp only [List.map_append, List.mem_append] at member
  exact member.elim (a input) (b input)

mutual
  private theorem layer_correct (interpret : Interpretation) (scope : Scope) (limit : Nat) (work : Work) :
      let layer := work.layer scope
      ∃ remaining, layer.Fills interpret remaining ∧
        remaining.eval interpret = work.eval interpret ∧
        remaining.weight + layer.requests.length = work.weight ∧
        (0 < work.weight → 0 < layer.requests.length) ∧
        (work.Fits limit → Batch.WithinLimit (layer.requests.map Request.input) limit ∧ remaining.Fits limit) := by
    cases work with
    | done stage value =>
      refine ⟨.done stage value, ?_, rfl, ?_, ?_, ?_⟩
      · intro rest
        rfl
      · rfl
      · simp [Work.weight]
      · simp [Work.layer, Layer.pure, Batch.WithinLimit, Work.Fits]
    | hash stage person leading children suffix =>
      cases found : completed children with
      | some values =>
        obtain ⟨evaluated, arity, zero⟩ := completed_values interpret children found
        let input := message leading values suffix
        let request := scope.request stage person input
        let remaining := Work.done stage (answer interpret request)
        refine ⟨remaining, ?_, ?_, ?_, ?_, ?_⟩
        · intro rest
          simp [Work.layer, found, Layer.map, Layer.ask, remaining, request, input]
        · simp [remaining, answer, request, Scope.request, input, Work.eval, evaluated]
        · simp [remaining, Work.weight, Work.layer, found, Layer.map, Layer.ask, zero]
        · simp [Work.layer, found, Layer.map, Layer.ask]
        · intro fit
          have size : input.size = leading.size + 32 * children.length + suffix.size := by
            rw [message_size leading values suffix, arity]
          have bound : input.size ≤ limit := by
            rw [size]
            exact fit.1
          simp [Work.layer, found, Layer.map, Layer.ask, remaining, Work.Fits, Batch.WithinLimit,
            Scope.request, input] at bound ⊢
          exact bound
      | none =>
        obtain ⟨remaining, sameLength, fill, value, weight, progress, fitted⟩ :=
          layerChildren_correct interpret scope limit children
        refine ⟨.hash stage person leading remaining suffix, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [Work.layer, found] using
            Layer.fills_map (fun next => Work.hash stage person leading next suffix) fill
        · simp only [Work.eval, value]
        · simp only [Work.layer, found, Layer.map, Work.weight]
          omega
        · intro _
          simpa only [Work.layer, found, Layer.map] using progress (completed_pending children found)
        · intro fit
          obtain ⟨messages, fields⟩ := fitted fit.2
          exact ⟨by simpa only [Work.layer, found, Layer.map] using messages,
            ⟨by rw [sameLength]; exact fit.1, fields⟩⟩
  termination_by structural work

  private theorem layerChildren_correct (interpret : Interpretation) (scope : Scope) (limit : Nat)
      (works : List Work) :
      let layer := Work.layerChildren scope works
      ∃ remaining, remaining.length = works.length ∧ layer.Fills interpret remaining ∧
        Work.evalChildren interpret remaining = Work.evalChildren interpret works ∧
        Work.weightChildren remaining + layer.requests.length = Work.weightChildren works ∧
        (0 < Work.weightChildren works → 0 < layer.requests.length) ∧
        (Work.FitsChildren limit works →
          Batch.WithinLimit (layer.requests.map Request.input) limit ∧ Work.FitsChildren limit remaining) := by
    cases works with
    | nil =>
      refine ⟨[], rfl, ?_, rfl, rfl, ?_, ?_⟩
      · intro rest
        rfl
      · simp [Work.weightChildren]
      · simp [Work.layerChildren, Layer.pure, Work.FitsChildren, Batch.WithinLimit]
    | cons head tail =>
      obtain ⟨nextHead, headFill, headValue, headWeight, headProgress, headFit⟩ :=
        layer_correct interpret scope limit head
      obtain ⟨nextTail, tailLength, tailFill, tailValue, tailWeight, tailProgress, tailFit⟩ :=
        layerChildren_correct interpret scope limit tail
      refine ⟨nextHead :: nextTail, by simp only [List.length_cons, tailLength], ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [Work.layerChildren] using Layer.fills_cons headFill tailFill
      · simp only [Work.evalChildren, headValue, tailValue]
      · simp only [Work.layerChildren, Layer.cons, List.length_append, Work.weightChildren]
        omega
      · intro positive
        simp only [Work.layerChildren, Layer.cons, List.length_append, Work.weightChildren] at positive ⊢
        by_cases nonzero : 0 < head.weight
        · have := headProgress nonzero
          omega
        · have := tailProgress (by omega)
          omega
      · intro fit
        obtain ⟨headRequests, headBound⟩ := headFit fit.1
        obtain ⟨tailRequests, tailBound⟩ := tailFit fit.2
        exact ⟨by simpa only [Work.layerChildren, Layer.cons] using fit_append headRequests tailRequests,
          ⟨headBound, tailBound⟩⟩
  termination_by structural works
end

private theorem runWork_truthful (interpret : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ batch, Batch.Truthful interpret batch (exchange batch)) (scope : Scope) (limit fuel : Nat)
    (work : Work) (enough : work.weight ≤ fuel) (fits : work.Fits limit) :
    runWorkM (m := Id) exchange scope limit fuel work = .ok (work.eval interpret) := by
  induction fuel generalizing work with
  | zero =>
    cases work with
    | done stage value => rfl
    | hash stage person leading children suffix => simp [Work.weight] at enough
  | succ fuel ih =>
    cases work with
    | done stage value => rfl
    | hash stage person leading children suffix =>
      let work := Work.hash stage person leading children suffix
      obtain ⟨remaining, fill, value, weight, progress, fit⟩ := layer_correct interpret scope limit work
      obtain ⟨messages, nextFits⟩ := fit fits
      have active : 0 < (work.layer scope).requests.length := progress (by
        simp only [work, Work.weight]
        omega)
      change work.weight ≤ fuel + 1 at enough
      have fewer : remaining.weight ≤ fuel := by omega
      have planned := Batch.planWithin_ok (work.layer scope).requests messages
      have checked := Batch.check_truthful (truth (work.layer scope).requests)
      have consumed := fill []
      simp only [List.append_nil] at consumed
      have step := ih remaining fewer nextFits
      cases req : (work.layer scope).requests with
      | nil => simp [req] at active
      | cons head tail =>
        change runWorkM (m := Id) exchange scope limit (fuel + 1) work = .ok (work.eval interpret)
        unfold runWorkM
        dsimp only
        rw [planned, req]
        simp only
        change (match Batch.check (head :: tail) (exchange (head :: tail)) with
          | .error error => (Except.error (.batch error) : Except Error RawDigest)
          | .ok digests => match (work.layer scope).fill digests with
            | some (next, []) => runWorkM (m := Id) exchange scope limit fuel next
            | _ => .error .schedule) = .ok (work.eval interpret)
        rw [req] at checked consumed
        rw [checked]
        change (match (work.layer scope).fill ((head :: tail).map (answer interpret)) with
          | some (next, []) => runWorkM (m := Id) exchange scope limit fuel next
          | _ => .error .schedule) = .ok (work.eval interpret)
        rw [consumed]
        change runWorkM (m := Id) exchange scope limit fuel remaining = .ok (work.eval interpret)
        rw [step, value]

mutual
  theorem Work.fits_of_required (w : Work) (limit : Nat) (room : w.required ≤ limit) :
      w.Fits limit := by
    match w with
    | .done .. => trivial
    | .hash _ _ a cs b =>
      have bounds := Nat.max_le.mp room
      exact ⟨bounds.1, children_fit_of_required cs limit bounds.2⟩
  termination_by structural w

  theorem children_fit_of_required (ws : List Work) (limit : Nat)
      (room : Work.childrenRequired ws ≤ limit) : Work.FitsChildren limit ws := by
    match ws with
    | [] => trivial
    | x :: xs =>
      have bounds := Nat.max_le.mp room
      exact ⟨x.fits_of_required limit bounds.1, children_fit_of_required xs limit bounds.2⟩
  termination_by structural ws
end

theorem within_required (n : Node) : WithinLimit n (required n) :=
  (compile n).fits_of_required _ (Nat.le_refl _)

/-- Every checked dependency layer is interpreted by the same truthful
primitive. Bounds depend only on preimage sizes; digest values are not trusted
merely because a reply echoes the correct association. -/
theorem run_truthful (interpret : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ batch, Batch.Truthful interpret batch (exchange batch)) (scope : Scope) (node : Node)
    {limit : Nat} (fits : WithinLimit node limit) :
    runM (m := Id) exchange scope node limit = .ok (node.eval interpret) := by
  unfold runM
  rw [runWork_truthful interpret exchange truth scope limit _ _ (Nat.le_refl _) fits, compile_eval]

/-- Refusal at a size limit does not give a digest. Conversely a successful
staged evaluation needs no a priori bound in its soundness theorem. -/
theorem run_success (interpret : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ batch, Batch.Truthful interpret batch (exchange batch)) (scope : Scope) (node : Node)
    {limit : Nat} {digest : RawDigest} (ok : runM (m := Id) exchange scope node limit = .ok digest) :
    digest = node.eval interpret := by
  have loop (fuel : Nat) (work : Work)
      (success : runWorkM (m := Id) exchange scope limit fuel work = .ok digest) :
      digest = work.eval interpret := by
    induction fuel generalizing work with
    | zero =>
      cases work with
      | done _ d => exact (Except.ok.inj success).symm
      | hash _ _ _ _ _ => cases success
    | succ fuel ih =>
      cases work with
      | done _ d => exact (Except.ok.inj success).symm
      | hash stage person leading children suffix =>
        let w := Work.hash stage person leading children suffix
        obtain ⟨remaining, fill, value, _⟩ := layer_correct interpret scope limit w
        have checked := Batch.check_truthful (truth (w.layer scope).requests)
        have consumed := fill []
        simp only [List.append_nil] at consumed
        change runWorkM (m := Id) exchange scope limit (fuel + 1) w = .ok digest at success
        unfold runWorkM at success
        dsimp only at success
        by_cases fits : (w.layer scope).requests.all
            (fun request => decide (request.input.size ≤ limit)) = true
        · simp only [Batch.planWithin, fits, ite_true] at success
          cases req : (w.layer scope).requests with
          | nil => simp [req] at success
          | cons head tail =>
            rw [req] at success checked consumed
            simp only at success
            change (match Batch.check (head :: tail) (exchange (head :: tail)) with
              | .error error => (Except.error (.batch error) : Except Error RawDigest)
              | .ok digests => match (w.layer scope).fill digests with
                | some (next, []) => runWorkM (m := Id) exchange scope limit fuel next
                | _ => .error .schedule) = .ok digest at success
            rw [checked] at success
            change (match (w.layer scope).fill ((head :: tail).map (answer interpret)) with
              | some (next, []) => runWorkM (m := Id) exchange scope limit fuel next
              | _ => .error .schedule) = .ok digest at success
            rw [consumed] at success
            exact (ih remaining success).trans value
        · simp [Batch.planWithin, fits] at success
  exact (loop _ (compile node) ok).trans (compile_eval interpret node)

theorem run_ideal (interpret : Interpretation) (scope : Scope) (node : Node)
    {limit : Nat} (fits : WithinLimit node limit) :
    runM (m := Id) (Batch.ideal interpret) scope node limit = .ok (node.eval interpret) :=
  run_truthful interpret _ (Batch.ideal_truthful interpret) scope node fits

end Zcash.Transaction.Digest.V5.Staged
