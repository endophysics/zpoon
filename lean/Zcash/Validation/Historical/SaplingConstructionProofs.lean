module

public import Zcash.Validation.Historical.SaplingAuthorizationExec
public import Zcash.Transaction.SignatureDigest.V5.RefinementProofs
public import Zcash.Transaction.SignatureDigest.V6.Proofs
public import Zcash.Pools.Sapling.Statement.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingAuthorization

open Zcash.Types Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Blake2b256 (Interpretation)
open Zcash.Transaction.Digest.V5 (Node)

attribute [local simp] bind pure Except.bind Except.pure Except.map Except.mapError


/-- The first four elements of an explicit verifier row supply exactly the
coordinates checked by the source-bound point decoder. -/
theorem readPoint_exact {g : GroupOps} {raw : Hash32} {p : Point}
    (represented : Represented g raw p) :
    readPoint g raw p.u.val p.v.val = .ok ⟨p, represented⟩ := by
  cases p with
  | mk u v repr =>
    have encoding : repr = raw := represented.encoding
    subst repr
    simp [readPoint, u.isLt, v.isLt, represented.valid, represented.external]

theorem spend_exact {g : GroupOps} {anchor : Option Hash32} {s : WireV5.Spend.View}
    {i : SpendInputs} (source : SpendSource g anchor s i) :
    spend g anchor s (i.instanceValues.map Fin.val) = .ok ⟨i, source⟩ := by
  have key := readPoint_exact source.rk
  have value := readPoint_exact source.cv
  cases i with
  | mk a cv nf rk =>
    have shared : anchor.bind decodeBase = some a := source.shared
    have nullifier : nf = s.nullifier := source.nullifier
    simp [spend, SpendInputs.instanceValues, key, value, nullifier]
    split <;> simp_all

theorem output_exact {g : GroupOps} {o : WireV5.Output.View} {i : OutputInputs}
    (source : OutputSource g o i) :
    output g o (i.instanceValues.map Fin.val) = .ok ⟨i, source⟩ := by
  have value := readPoint_exact source.cv
  have ephemeral := readPoint_exact source.ephemeral
  cases i with
  | mk cv cmu epk =>
    have decoded : decodeBase o.cmu = some cmu := source.cmu
    simp [output, OutputInputs.instanceValues, value, ephemeral]
    split <;> simp_all

theorem assemble_exact {α β : Type} {R : α → β → Prop}
    (read : (x : α) → List Nat → Except Error {y : β // R x y})
    (hint : β → List Nat)
    (exactRead : ∀ x y (h : R x y), read x (hint y) = .ok ⟨y, h⟩)
    {xs : List α} {ys : List β} (rows : Rows R xs ys) :
    assemble read xs (ys.map hint) = .ok ⟨ys, rows⟩ := by
  induction rows with
  | nil => rfl
  | @cons x y xs ys row rows ih =>
    simp [assemble, exactRead x y row, ih]

/-- The original, ordered explicit verifier rows reconstruct the very same
fields, including their derived binding key. -/
theorem buildFields_exact {g : GroupOps} {source : Occurrence} {fields : Fields}
    (derived : SourceFields g source fields) :
    buildFields g source (fields.spends.map fun i => i.instanceValues.map Fin.val)
      (fields.outputs.map fun i => i.instanceValues.map Fin.val) = .ok ⟨fields, derived⟩ := by
  cases fields with
  | mk ss os key =>
    have spending := assemble_exact (spend g (source.component.anchor.map Prod.fst))
      (fun i => i.instanceValues.map Fin.val) (fun _ _ h => spend_exact h) derived.spends
    have outputting := assemble_exact (output g)
      (fun i => i.instanceValues.map Fin.val) (fun _ _ h => output_exact h) derived.outputs
    simp [buildFields, spending, outputting]
    simpa [GroupOps.bindingKey] using derived.binding.symm

/-- In particular, those rows reconstruct the exact plan once its source's
signing tree has been built; no receipt-supplied key or digest is substituted. -/
theorem buildPlan_exact {g : GroupOps} {hash : Interpretation} {source : Occurrence}
    {fields : Fields} {tree : Node} (derived : SourceFields g source fields)
    (treeBuilt : signingTree source = .ok tree) :
    buildPlan g hash source (fields.spends.map fun i => i.instanceValues.map Fin.val)
      (fields.outputs.map fun i => i.instanceValues.map Fin.val) =
        .ok ⟨fields, tree.eval hash⟩ := by
  have fieldsBuilt := buildFields_exact derived
  simp [buildPlan, fieldsBuilt, treeBuilt]

private theorem rows_of_domain {α β : Type} {R : α → β → Prop} (xs : List α)
    (domain : ∀ x ∈ xs, ∃ y, R x y) : ∃ ys, Rows R xs ys := by
  induction xs with
  | nil => exact ⟨[], .nil⟩
  | cons x xs ih =>
    obtain ⟨y, head⟩ := domain x (by simp)
    obtain ⟨ys, tail⟩ := ih (fun z hz => domain z (by simp [hz]))
    exact ⟨y :: ys, .cons head tail⟩

private theorem signingTree_sound {hash : Interpretation} {source : Occurrence} {tree : Node}
    (wire : source.transaction.Wire) (built : signingTree source = .ok tree) :
    source.transaction.CommonMessage hash source.job.previousOutputs (tree.eval hash) := by
  cases tx : source.transaction with
  | v5 view =>
    have treeBuilt : Zcash.Transaction.SignatureDigest.V5.tree view
        (V5SignatureDigest.shieldedContext source.job.previousOutputs) = .ok tree := by
      cases h : Zcash.Transaction.SignatureDigest.V5.tree view
          (V5SignatureDigest.shieldedContext source.job.previousOutputs) with
      | error e => simp [signingTree, tx, h] at built
      | ok n =>
        have eq : n = tree := by simpa [signingTree, tx, h] using built
        rw [eq]
    have digestBuilt : Zcash.Transaction.SignatureDigest.V5.digest hash view
        (V5SignatureDigest.shieldedContext source.job.previousOutputs) = .ok ⟨tree.eval hash⟩ := by
      simp [Zcash.Transaction.SignatureDigest.V5.digest, treeBuilt]
    have w : Zcash.Transaction.V5.ViewWireSpec view.cursor view view.next := by
      simpa [tx, ActionAuthorization.TxView.Wire] using wire
    have result := (Zcash.Transaction.SignatureDigest.V5.digest_independent_iff hash _ w _).mp digestBuilt
    simpa [tx, ActionAuthorization.TxView.CommonMessage] using result
  | v6 view =>
    have treeBuilt : Zcash.Transaction.SignatureDigest.V6.tree view
        (V6SignatureDigest.shieldedContext source.job.previousOutputs) = .ok tree := by
      cases h : Zcash.Transaction.SignatureDigest.V6.tree view
          (V6SignatureDigest.shieldedContext source.job.previousOutputs) with
      | error e => simp [signingTree, tx, h] at built
      | ok n =>
        have eq : n = tree := by simpa [signingTree, tx, h] using built
        rw [eq]
    have digestBuilt : Zcash.Transaction.SignatureDigest.V6.digest hash view
        (V6SignatureDigest.shieldedContext source.job.previousOutputs) = .ok ⟨tree.eval hash⟩ := by
      simp [Zcash.Transaction.SignatureDigest.V6.digest, treeBuilt]
    have w : Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next := by
      simpa [tx, ActionAuthorization.TxView.Wire] using wire
    have result := (Zcash.Transaction.SignatureDigest.V6.digest_independent_iff hash _ w _).mp digestBuilt
    simpa [tx, ActionAuthorization.TxView.CommonMessage] using result

private theorem signingTree_complete {source : Occurrence}
    (domain : source.transaction.DigestDomain source.job.previousOutputs) :
    ∃ tree, signingTree source = .ok tree := by
  cases tx : source.transaction with
  | v5 view =>
    have valid : Zcash.Transaction.SignatureDigest.V5.ContextValid view
        (V5SignatureDigest.shieldedContext source.job.previousOutputs) := by
      simpa [tx, ActionAuthorization.TxView.DigestDomain] using domain
    obtain ⟨tree, built⟩ := Zcash.Transaction.SignatureDigest.V5.tree_complete valid
    exact ⟨tree, by simp [signingTree, tx, built, Except.mapError]⟩
  | v6 view =>
    have valid : Zcash.Transaction.SignatureDigest.V6.ContextValid view
        (V6SignatureDigest.shieldedContext source.job.previousOutputs) := by
      simpa [tx, ActionAuthorization.TxView.DigestDomain] using domain
    obtain ⟨tree, built⟩ := Zcash.Transaction.SignatureDigest.V6.tree_complete valid
    exact ⟨tree, by simp [signingTree, tx, built, Except.mapError]⟩

theorem buildPlan_sound {g hash source spends outputs plan}
    (wire : source.transaction.Wire) (built : buildPlan g hash source spends outputs = .ok plan) :
    SourcePlan g hash source plan := by
  cases hf : buildFields g source spends outputs with
  | error e => simp [buildPlan, hf] at built
  | ok fields =>
    cases ht : signingTree source with
    | error e => simp [buildPlan, hf, ht] at built
    | ok tree =>
      have eq : Plan.mk fields.val (tree.eval hash) = plan := by
        simpa [buildPlan, hf, ht] using built
      subst plan
      exact ⟨fields.property, signingTree_sound wire ht⟩

theorem buildPlan_complete (g : GroupOps) (hash : Interpretation) {source : Occurrence}
    (wire : source.transaction.Wire) (domain : Domain g source) :
    ∃ ss os p, buildPlan g hash source ss os = .ok p ∧ SourcePlan g hash source p := by
  obtain ⟨ss, spends⟩ := rows_of_domain source.component.spends domain.spends
  obtain ⟨os, outputs⟩ := rows_of_domain source.component.outputs domain.outputs
  let fields : Fields := ⟨ss, os, g.bindingKey (ss.map (·.cv)) (os.map (·.cv)) source.balance⟩
  have derived : SourceFields g source fields := ⟨spends, outputs, rfl⟩
  have fieldsBuilt := buildFields_exact derived
  obtain ⟨tree, treeBuilt⟩ := signingTree_complete domain.digest
  let spendHints := ss.map fun i => i.instanceValues.map Fin.val
  let outputHints := os.map fun i => i.instanceValues.map Fin.val
  let plan : Plan := ⟨fields, tree.eval hash⟩
  have built : buildPlan g hash source spendHints outputHints = .ok plan := by
    change (buildFields g source (fields.spends.map fun i => i.instanceValues.map Fin.val)
      (fields.outputs.map fun i => i.instanceValues.map Fin.val) >>= fun result =>
      signingTree source >>= fun node => pure (Plan.mk result.val (node.eval hash))) = .ok plan
    simp [fieldsBuilt, treeBuilt, plan]
  exact ⟨spendHints, outputHints, plan, built, buildPlan_sound wire built⟩

end Zcash.Validation.Historical.SaplingAuthorization
