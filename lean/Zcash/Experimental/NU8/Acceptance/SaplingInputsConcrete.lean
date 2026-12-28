module

public import Zcash.Experimental.NU8.Acceptance.SaplingInputs
public import Zcash.Pools.Sapling.Statement.Concrete
public import Zcash.Validation.Historical.SaplingBalanceProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingInputs

open Zcash.Types Zcash.Pools.Sapling.Statement Zcash.Accounting.PoolEffects
open Authorization.Shielded
open Zcash.Validation.Historical.SaplingAuthorization (Rows Witnesses spendKey outputKey)

/-- The selected extractor is invoked on the exact accepted plan and its
actual receipt list. Only proof judgments are needed for this interface;
neither binding extraction nor value-commitment security is a premise. -/
def ProofExtraction (prim : MixedShielded.Primitives) (b : SaplingPlan) (rep : SaplingRepresentation)
    (receipts : List Receipt) (extract : SaplingExtraction) : Prop :=
  (∀ (j : Nat) x, b.spends[j]? = some x → (algorithms prim).spendProof spendKey
    (rep.spend x).instanceValues (x.proof.extract b.source.owner.authCursor.bytes)) →
  (∀ (j : Nat) x, b.outputs[j]? = some x → (algorithms prim).outputProof outputKey
    (rep.output x).instanceValues (x.proof.extract b.source.owner.authCursor.bytes)) →
  ∃ assignment, extract.proofs b receipts = some assignment ∧
    Rows (fun x w => SpendMeaning group Concrete.primitives (rep.spend x) w) b.spends assignment.spends ∧
    Rows (fun x w => OutputMeaning group Concrete.primitives (rep.output x) w) b.outputs assignment.outputs

structure Extracted (b : SaplingPlan) (rep : SaplingRepresentation) (receipts : List Receipt)
    (extract : SaplingExtraction) (assignment : Witnesses) : Prop where
  returned : extract.proofs b receipts = some assignment
  spends : Rows (fun x w => SpendMeaning group Concrete.primitives (rep.spend x) w) b.spends assignment.spends
  outputs : Rows (fun x w => OutputMeaning group Concrete.primitives (rep.output x) w) b.outputs assignment.outputs

variable {p plan es i tx r v s bs k b rep e prim extractor assignment}

theorem V7BundleAt.extract (h : V7BundleAt p plan es i tx r v s bs k b rep e prim)
    (laws : ProofExtraction prim b rep e.receipts extractor) :
    ∃ assignment, Extracted b rep e.receipts extractor assignment := by
  have verified := h.verified
  obtain ⟨assignment,returned,spends,outputs⟩ := laws (fun j x atX => (verified.spend j x atX).1) verified.output
  exact ⟨assignment,returned,spends,outputs⟩

/-- The public nullifier and randomized key, the low-251-bit IVK and derived
transmission key belong to this same selected Spend witness. The signature
statement is separate and uses this Spend's own source-derived message. -/
theorem V7SpendAt.extracted {j effect x} (selected : V7SpendAt i r v s b rep e j effect x)
    (extracted : Extracted b rep e.receipts extractor assignment) :
    ∃ w, assignment.spends[j]? = some w ∧ SpendMeaning group Concrete.primitives (rep.spend x) w ∧
      Concrete.SpendEquations (rep.spend x) w ∧ effect.nullifier = (Concrete.derive w).nullifier := by
  obtain ⟨w,atW,meaning⟩ := extracted.spends.atLeft selected.plan
  have equations := Concrete.spendEquations meaning
  exact ⟨w,atW,meaning,equations,selected.input.nullifier.symm.trans equations.nullifier⟩

/-- The very same ordered extraction selects the original Output. Proof
meaning does not use a binding witness or a note opening supplied by a wallet. -/
theorem V7OutputAt.extracted {j effect x} (selected : V7OutputAt b rep e j effect x)
    (extracted : Extracted b rep e.receipts extractor assignment) :
    ∃ w, assignment.outputs[j]? = some w ∧ OutputMeaning group Concrete.primitives (rep.output x) w :=
  extracted.outputs.atLeft selected.plan

private theorem signatureValid {key : Point} (wf : key.WellFormed) (site : RedJubjub.Site)
    (msg : Zcash.Primitives.Blake2b256.Digest) (sig : ByteArray)
    (valid : Zcash.Primitives.RedJubjub.verify site.crypto key.representation.toWireBytes msg.val sig = true) :
    Zcash.Pools.Sapling.Statement.RedJubjub.Valid group RedJubjub.red site.crypto.base key msg sig := by
  let u : RedJubjub.Use := ⟨⟨key,wf⟩,msg,sig⟩
  exact (u.verify_iff site).mp ((u.verify_raw site).symm.trans valid)

private theorem sumClosed {α : Type} (f : α → Point) (xs : List α)
    (valid : ∀ x ∈ xs, (f x).WellFormed) : (group.sum (xs.map f)).WellFormed := by
  induction xs with
  | nil => exact Jubjub.laws.identityWellFormed
  | cons x xs ih =>
    exact Jubjub.laws.addClosed _ _ (valid x (by simp))
      (ih (fun y hy => valid y (List.mem_cons_of_mem _ hy)))

/-- The local profile discharges the Spend and Binding signature meanings
via the existing RedJubjub verification theorem. Only the two Groth16
judgments in `native` survive as external primitive meanings. -/
theorem V7BundleAt.localVerified {native : MixedShielded.Primitives}
    (h : V7BundleAt p plan es i tx r v s bs k b rep e (RedJubjub.primitives native)) :
    SaplingVerified group b rep (RedJubjub.algorithms native) := by
  have v := h.verified
  have sc := sumClosed (fun x => (rep.spend x).cv) b.spends (fun x mem => (h.spends x mem).cv.valid)
  have oc := sumClosed (fun x => (rep.output x).cv) b.outputs (fun x mem => (h.outputs x mem).cv.valid)
  have key : (saplingBindingKey group b rep).WellFormed :=
    Jubjub.laws.addClosed _ _ (Jubjub.laws.addClosed _ _ sc (Jubjub.laws.negClosed _ oc))
      (Jubjub.laws.negClosed _ (Jubjub.laws.scaleClosed _ _ Jubjub.laws.valueBaseSubgroup.1))
  refine ⟨?_,v.output,signatureValid key .binding _ _ v.binding⟩
  intro j x atX
  exact ⟨(v.spend j x atX).1,signatureValid (h.spends x (List.mem_of_getElem? atX)).rk.valid
    (.spend j) _ _ (v.spend j x atX).2⟩

/-- Selected Spend authority under the derived protocol base and canonical
RedJubjub policy. The concrete circuit equation for `rk` is an independent
consequence of the ordered witness, not a premise of this signature result. -/
theorem V7BundleAt.protocolSpend {native : MixedShielded.Primitives}
    (h : V7BundleAt p plan es i tx r v s bs k b rep e (RedJubjub.primitives native))
    {j effect x} (selected : V7SpendAt i r v s b rep e j effect x) :
    Zcash.Primitives.RedJubjub.ProtocolValid .spendAuth (rep.spend x).rk x.auth.message.val x.auth.signature := by
  exact (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff _ _ _ _).mp
    ((Zcash.Primitives.RedJubjub.tx_iff _ _ _ _).mpr (h.localVerified.spend j x selected.plan).2)

/-- The binding context belongs to the same bundle but uses the derived
randomness base, not the Spend base or any Spend's signing message. -/
theorem V7BundleAt.protocolBinding {native : MixedShielded.Primitives}
    (h : V7BundleAt p plan es i tx r v s bs k b rep e (RedJubjub.primitives native)) :
    Zcash.Primitives.RedJubjub.ProtocolValid .binding (saplingBindingKey group b rep)
      b.binding.message.val b.binding.signature :=
  (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff _ _ _ _).mp
    ((Zcash.Primitives.RedJubjub.tx_iff _ _ _ _).mpr h.localVerified.binding)

/-- The two extractor returns, their association and the commitment security
condition are exactly those of the established balance theorem. A second
call to the mathematical option function cannot change the prior assignment. -/
theorem V7BundleAt.net {native : MixedShielded.Primitives}
    (h : V7BundleAt p plan es i tx r v s bs k b rep e (RedJubjub.primitives native))
    (proofs : Extracted b rep e.receipts extractor assignment)
    (laws : SaplingExtractionLaws group b rep (RedJubjub.algorithms native) Concrete.primitives
      RedJubjub.red e.receipts extractor) :
    Fees.delta v.envelope 2 = assignment.net := by
  have verified := h.localVerified
  have statements : SaplingStatements group b rep Concrete.primitives RedJubjub.red :=
    ⟨fun j x atX => ⟨by obtain ⟨w,_,meaning⟩ := proofs.spends.atLeft atX; exact ⟨w,meaning⟩,
        (verified.spend j x atX).2⟩,
      fun _ _ atX => by obtain ⟨w,_,meaning⟩ := proofs.outputs.atLeft atX; exact ⟨w,meaning⟩,
      verified.binding⟩
  obtain ⟨balance,signed⟩ := RedJubjub.modern_balance h.source h.owner
  obtain ⟨w,returned,net⟩ := verified.balance statements Jubjub.laws laws
    (Nat.lt_trans h.bounds.1 (by decide)) (Nat.lt_trans h.bounds.2 (by decide)) signed
  have same := Option.some.inj (returned.symm.trans proofs.returned)
  exact balance.symm.trans (same ▸ net)

/-- One actual economic row with the original resolver occurrence, the
signed wire balance and its opposite physical Sapling contribution. The
remaining pool coordinates and actual gross/checked steps are retained. -/
theorem v7InstalledNet {m q child build c w a trees mmr answers} {assignment : Witnesses}
    (step : Transition m q child build c w answers a trees mmr)
    (h : V7BundleAt c.prepared w.plan answers.shielded i tx r v s bs k b rep e m.shielded)
    (net : Fees.delta v.envelope 2 = assignment.net) :
    ∃ economic, c.prepared.proposal.economics.rows[i]? = some economic ∧ economic.resolved = r ∧
      economic.flows = {Fees.flows7 v.shielded with transparent := r.flow} ∧
      economic.flows.sapling = Flow.ofBalance assignment.net ∧ economic.flows.deltas.sapling = -assignment.net ∧
      Coins.EconomicPoolSteps q.before.profile.consensus q.before.balances.physical
        c.prepared.proposal.economics.rows child.balances.physical ∧
      child.sapling.valueBalance = q.before.sapling.valueBalance +
        (Deltas.sum (c.prepared.proposal.economics.rows.map fun e => e.flows.deltas)).sapling := by
  obtain ⟨_,_,bound⟩ := h.source.bound
  obtain ⟨economic,atE,resolved,read,_⟩ := bound.accounting
  unfold Coins.EconomicReadback at read
  rw [bound.body] at read
  cases detail : economic.detail with
  | old _ => rw [detail] at read; contradiction
  | modern env projection cb =>
    rw [detail] at read
    obtain ⟨rfl,rfl,_,_,_,_,_,_,_,_,_,_,_,_,_,flow⟩ := read
    obtain ⟨balance,_⟩ := RedJubjub.modern_balance h.source h.owner
    have contribution : economic.flows.sapling = Flow.ofBalance assignment.net := by
      rw [flow]
      change Flow.ofBalance (Fees.ownedBalance v.shielded.sapling) = _
      rw [h.owner]
      exact congrArg Flow.ofBalance (balance.trans net)
    have physical : economic.flows.deltas.sapling = -assignment.net := by
      change economic.flows.sapling.delta = _
      rw [contribution,Flow.ofBalance_delta]
    have steps := step.economic.coordinates.2.2.1
    have sum := step.economic.coordinates.2.2.2.1
    have same : child.sapling.valueBalance = child.balances.physical.sapling := rfl
    rw [same,step.writes.ledger.1]
    exact ⟨economic,atE,resolved,flow,contribution,physical,steps,congrArg (·.sapling) sum⟩

private theorem gross_at {co rs rows} {i : Nat} {e : Coins.EconomicRow}
    (checked : Coins.EconomicRows co rs rows) (selected : rows[i]? = some e) :
    Zcash.Validation.Historical.SourceMoney co (e.gross Flow.release) ∧
      Zcash.Validation.Historical.SourceMoney co (e.gross Flow.deposit) := by
  induction checked generalizing i with
  | nil => simp at selected
  | cons _ _ release deposit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at selected
      subst e
      exact ⟨release,deposit⟩
    | succ i => exact ih selected

/-- The stronger composition consumes the exact assignment already available
to the weaker Spend/Output theorem. It does not take a precomputed final
balance, a caller-owned economic row or another verifier success. -/
theorem v7PairedInstalledNet {m q child build c w a trees mmr answers} {assignment : Witnesses}
    (step : Transition (RedJubjub.meaning m) q child build c w answers a trees mmr)
    (h : V7BundleAt c.prepared w.plan answers.shielded i tx r v s bs k b rep e (RedJubjub.primitives m.shielded))
    (proofs : Extracted b rep e.receipts extractor assignment)
    (paired : SaplingExtractionLaws group b rep (RedJubjub.algorithms m.shielded) Concrete.primitives
      RedJubjub.red e.receipts extractor) :
    Fees.delta v.envelope 2 = assignment.net ∧
      ∃ economic, c.prepared.proposal.economics.rows[i]? = some economic ∧ economic.resolved = r ∧
        economic.flows = {Fees.flows7 v.shielded with transparent := r.flow} ∧
        economic.flows.sapling = Flow.ofBalance assignment.net ∧ economic.flows.deltas.sapling = -assignment.net ∧
        Zcash.Validation.Historical.SourceMoney q.before.profile.consensus (economic.gross Flow.release) ∧
        Zcash.Validation.Historical.SourceMoney q.before.profile.consensus (economic.gross Flow.deposit) ∧
        Coins.EconomicPoolSteps q.before.profile.consensus q.before.balances.physical
          c.prepared.proposal.economics.rows child.balances.physical ∧
        child.sapling.valueBalance = q.before.sapling.valueBalance +
          (Deltas.sum (c.prepared.proposal.economics.rows.map fun e => e.flows.deltas)).sapling := by
  have net := h.net proofs paired
  obtain ⟨economic,position,row,flows,contribution,delta,steps,installed⟩ := v7InstalledNet step h net
  obtain ⟨release,deposit⟩ := gross_at step.economic.ready.assessed.2.2.1 position
  exact ⟨net,economic,position,row,flows,contribution,delta,release,deposit,steps,installed⟩

end Zcash.Experimental.NU8.Acceptance.SaplingInputs
