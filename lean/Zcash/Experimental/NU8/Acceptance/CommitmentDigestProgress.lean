module

public import Zcash.Experimental.NU8.Block.Staged
public import Zcash.Transaction.Digest.V5.StagedProofs
public import Zcash.Transaction.Digest.V7.StagedProofs
public import Zcash.Primitives.Sha256.Batch.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.CommitmentDigestProgress

open Zcash.Primitives
open Zcash.Transaction.Digest.V5.Staged

private theorem id_pure (value : α) : (pure value : Id α) = value := rfl
private theorem id_bind (value : α) (next : α → Id β) : value >>= next = next value := rfl

theorem sha_single (sha : Sha256.Interpretation) (job : Nat) (stage : Sha256.Batch.Stage)
    (index : Nat) (input : ByteArray) (bound : input.size ≤ Sha256.Batch.maxInputBytes) :
    Sha256.Batch.runSingleDigestM (m := Id)
      (Block.Staged.shaChannel job (Sha256.Batch.ideal sha)) job stage index input = .ok (sha input) := by
  have checked (r : Sha256.Batch.Request) :
      Sha256.Batch.check [r] (Sha256.Batch.ideal sha [r]) = .ok [sha r.input] := by
    simpa using Sha256.Batch.check_truthful (Sha256.Batch.ideal_truthful sha [r])
  simp [Sha256.Batch.runSingleDigestM, bound, Block.Staged.shaChannel,
    Sha256.Batch.planAt, Sha256.Batch.request, checked, id_bind, id_pure]

theorem sha_double (sha : Sha256.Interpretation) (job : Nat) (domain : Sha256.Batch.Domain)
    (index : Nat) (input : ByteArray) (bound : input.size ≤ Sha256.Batch.maxInputBytes) :
    Sha256.Batch.runDoubleAtM (m := Id)
      (Block.Staged.shaChannel job (Sha256.Batch.ideal sha)) job domain index input =
      .ok ((sha (sha input).val).toHash32) := by
  have checked (r : Sha256.Batch.Request) :
      Sha256.Batch.check [r] (Sha256.Batch.ideal sha [r]) = .ok [sha r.input] := by
    simpa using Sha256.Batch.check_truthful (Sha256.Batch.ideal_truthful sha [r])
  simp [Sha256.Batch.runDoubleAtM, bound, Block.Staged.shaChannel,
    Sha256.Batch.planAt, Sha256.Batch.planSecondAt, Sha256.Batch.request,
    checked, Sha256.Batch.finishOne, id_bind, id_pure]

mutual
  theorem layer_job (scope : Scope) (work : Work) :
      (work.layer scope).requests.all (fun r => r.job == scope.job) = true := by
    cases work with
    | done => simp [Work.layer, Layer.pure]
    | hash stage person leading children suffix =>
      cases h : completed children with
      | none => simpa [Work.layer, h, Layer.map] using children_job scope children
      | some ds => simp [Work.layer, h, Layer.map, Layer.ask, Scope.request]
  termination_by structural work

  theorem children_job (scope : Scope) (works : List Work) :
      (Work.layerChildren scope works).requests.all (fun r => r.job == scope.job) = true := by
    cases works with
    | nil => simp [Work.layerChildren, Layer.pure]
    | cons head tail => simp [Work.layerChildren, Layer.cons, layer_job scope head, children_job scope tail]
  termination_by structural works
end

theorem runWork_channel (scope : Scope) (limit fuel : Nat) (work : Work) :
    runWorkM (m := Id) (Block.Staged.blakeChannel scope.job Block.Staged.localBlake)
      scope limit fuel work =
    runWorkM (m := Id) (Blake2b256.Batch.ideal Blake2b256.Model.hash)
      scope limit fuel work := by
  induction fuel generalizing work with
  | zero => cases work <;> rfl
  | succ fuel ih =>
    cases work with
    | done => rfl
    | hash stage person leading children suffix =>
      let work := Work.hash stage person leading children suffix
      have jobs := layer_job scope work
      simp only [runWorkM]
      split
      · rfl
      · rfl
      · rename_i head tail planned
        have req : (work.layer scope).requests = head :: tail := by
          unfold Blake2b256.Batch.planWithin at planned
          dsimp only at planned
          split at planned <;> simp_all [work]
        have allowed : (head :: tail).all (fun r => r.job == scope.job) = true := by
          simpa [req] using jobs
        have same : Block.Staged.blakeChannel scope.job Block.Staged.localBlake (head :: tail) =
            Blake2b256.Batch.ideal Blake2b256.Model.hash (head :: tail) := by
          simp [Block.Staged.blakeChannel, allowed, Block.Staged.localBlake,
            Blake2b256.Batch.ideal, Blake2b256.hash_eq_model]
        rw [same]
        simp only [id_bind, id_pure]
        split <;> try rfl
        split <;> try rfl
        exact ih _

theorem v5_channel (scope : Scope) (node : Zcash.Transaction.Digest.V5.Node)
    (fits : WithinLimit node) :
    runM (m := Id) (Block.Staged.blakeChannel scope.job Block.Staged.localBlake) scope node =
      .ok (node.eval Blake2b256.Model.hash) := by
  rw [runM, runWork_channel]
  exact run_truthful Blake2b256.Model.hash _ (Blake2b256.Batch.ideal_truthful _) scope node fits

namespace V7
open Zcash.Transaction.Digest.V7

private theorem checked_one (scope : Zcash.Transaction.Digest.V7.Scope) (role : Role)
    (person : Blake2b256.Personalization) (input : ByteArray) :
    Staged.checked (Block.Staged.deliver
        (Block.Staged.blakeChannel scope.job Block.Staged.localBlake))
      [(role, Staged.request scope role person input)] =
    Staged.direct Blake2b256.Model.hash [(role, Staged.request scope role person input)] := by
  let req := Staged.request scope role person input
  have exchange : Block.Staged.blakeChannel scope.job Block.Staged.localBlake [req] =
      Blake2b256.Batch.ideal Blake2b256.Model.hash [req] := by
    simp [Block.Staged.blakeChannel, Block.Staged.localBlake, Blake2b256.Batch.ideal,
      Blake2b256.hash_eq_model, req, Staged.request]
  simp [Staged.checked, Block.Staged.deliver, exchange, Blake2b256.Batch.check_ideal,
    Staged.direct, req, Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem message (scope : Zcash.Transaction.Digest.V7.Scope) (m : Message) :
    Staged.executeMessage (Staged.checked (Block.Staged.deliver
      (Block.Staged.blakeChannel scope.job Block.Staged.localBlake))) scope m =
    .ok (Staged.pureMessage Blake2b256.Model.hash scope m) := by
  induction m with
  | bytes b => rfl
  | cat a b ha hb =>
    cases ea : Staged.pureMessage Blake2b256.Model.hash scope a
    cases eb : Staged.pureMessage Blake2b256.Model.hash scope b
    simp [Staged.executeMessage, Staged.pureMessage, ha, hb, ea, eb, bind, Except.bind, pure, Except.pure]
  | hash role person body ih =>
    cases eb : Staged.pureMessage Blake2b256.Model.hash scope body
    simp [Staged.executeMessage, Staged.pureMessage, ih, eb, checked_one, Staged.direct,
      bind, Except.bind, pure, Except.pure]
    simp [Staged.request]

private theorem root (scope : Zcash.Transaction.Digest.V7.Scope) (r : Root) :
    Staged.executeRoot (Staged.checked (Block.Staged.deliver
      (Block.Staged.blakeChannel scope.job Block.Staged.localBlake))) scope r =
    .ok (Staged.pureRoot Blake2b256.Model.hash scope r) := by
  cases eb : Staged.pureMessage Blake2b256.Model.hash scope r.body
  simp [Staged.executeRoot, Staged.pureRoot, message, eb, checked_one, Staged.direct,
    bind, Except.bind, pure, Except.pure]
  simp [Staged.request]

theorem channel (scope : Zcash.Transaction.Digest.V7.Scope) (plan : Plan) (budget : Nat)
    (fits : Fits plan budget) (roots : plan.signing = none) :
    runPlan (Block.Staged.deliver (Block.Staged.blakeChannel scope.job Block.Staged.localBlake))
      scope plan budget = .ok (purePlan Blake2b256.Model.hash scope plan) := by
  cases htx : Staged.pureRoot Blake2b256.Model.hash scope plan.txid
  cases hau : Staged.pureRoot Blake2b256.Model.hash scope plan.auth
  simp [runPlan, fits, Staged.execute, purePlan, root, htx, hau, roots,
    bind, Except.bind, pure, Except.pure]

end V7

end Zcash.Experimental.NU8.Acceptance.CommitmentDigestProgress
