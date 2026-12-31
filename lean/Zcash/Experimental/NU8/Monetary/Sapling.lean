module

public import Zcash.Experimental.NU8.Monetary.Opening
public import Zcash.Experimental.NU8.Acceptance.SaplingLocal

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Pools.Sapling.Statement
open Zcash.Validation.Historical.SaplingAuthorization (Ordered Witnesses)
open Acceptance.SaplingInputs
open ShieldedState (Bundle)

/-- Read the installed event from the exact selected Sapling job. Its
witness order is the order of the original proof and effect spans. -/
private theorem sapling_v7_opened {p plan es i tx r v s bs k b rep e prim roots ws}
    (use : V7BundleAt p plan es i tx r v s bs k b rep e prim)
    (body : r.frame.body = .modern v roots)
    (ordered : Ordered group Concrete.primitives (v7CircuitPlan b rep) ws)
    (net : Fees.delta v.envelope 2 = ws.net) :
    ∃ event, (ShieldedState.events r).sapling = some event ∧ SaplingOpened event ws := by
  have eventRead := (ShieldedState.events_readback r).2.2.2.2
  rw [body] at eventRead
  have read := eventRead.1
  rw [use.owner] at read
  cases hit : (ShieldedState.events r).sapling with
  | none => simp [ShieldedState.ModernSaplingReadback,hit] at read
  | some event =>
    obtain ⟨value, anchor, spend, output⟩ :=
      (show event.balance = b.source.owner.balance ∧ event.anchor = _ ∧ _ by
        simpa only [ShieldedState.ModernSaplingReadback, hit] using read)
    have boundsS := congrArg List.length use.saplingSource.spendEffects
    have boundsO := congrArg List.length use.saplingSource.outputEffects
    simp only [List.length_map] at boundsS boundsO
    have hs := ordered.spends.lengths
    have ho := ordered.outputs.lengths
    simp only [v7CircuitPlan, List.length_map] at hs ho
    refine ⟨event, rfl, spend.1.trans (boundsS.symm.trans hs), output.1.trans (boundsO.symm.trans ho), ?_, ?_,
      value.trans ((Acceptance.RedJubjub.modern_balance use.source use.owner).1.trans net)⟩
    · intro j f selected
      obtain ⟨effect, atEffect, rfl⟩ := fieldStream_at spend selected
      obtain ⟨x, selected⟩ := use.spendAt atEffect
      have atInput : (v7CircuitPlan b rep).spends[j]? = some (rep.spend x) := by
        simp [v7CircuitPlan, List.getElem?_map, selected.plan]
      obtain ⟨w, hw, meaning⟩ := ordered.spends.atLeft atInput
      obtain ⟨span, atSpan, decoded⟩ := use.anchorAt selected
      exact ⟨_, w, hw, meaning, by simpa [anchor, atSpan, Function.comp_def] using decoded,
        selected.input.nullifier.symm.trans (Concrete.spendEquations meaning).nullifier⟩
    · intro j f selected
      obtain ⟨effect, atEffect, rfl⟩ := fieldStream_at output selected
      obtain ⟨x, selected⟩ := use.outputAt atEffect
      have atInput : (v7CircuitPlan b rep).outputs[j]? = some (rep.output x) := by
        simp [v7CircuitPlan, List.getElem?_map, selected.plan]
      obtain ⟨w, hw, meaning⟩ := ordered.outputs.atLeft atInput
      exact ⟨_, w, hw, meaning, selected.input.cmu⟩

open Zcash.Validation.Historical.SaplingCircuit
open Zcash.Validation.Historical.SaplingEquationCircuit

/-- Receipt-free opening, including output-only coinbase. The return is
selected from the installed job's circuit transcript; the only additional
hypotheses are setup, extraction and value-commitment security. -/
theorem sapling_v7_local {keys residual p plan es i tx r v s bs k b rep e roots artifact}
    (use : V7BundleAt p plan es i tx r v s bs k b rep e (Acceptance.SaplingLocal.primitives keys residual))
    (body : r.frame.body = .modern v roots)
    (matrices : checkSystems artifact = true) (setup : (selection keys artifact).Setup)
    {returns : BalanceReturns V7CircuitTranscript}
    (extract : Zcash.Validation.Historical.SaplingCircuit.ProofExtraction (selection keys artifact)
      returns.assignments use.circuitTranscript
      (v7CircuitPlan b rep) (v7CircuitProofBytes b))
    (binding : V7BalanceSecurity use.circuitTranscript returns) :
    ∃ assignment event, returns.assignments use.circuitTranscript = some assignment ∧
      (ShieldedState.events r).sapling = some event ∧ SaplingOpened event (projectAssignment assignment) := by
  obtain ⟨spend, output⟩ := Acceptance.SaplingLocal.v7Proofs use
  have proofs : V7Proofs keys b rep := ⟨spend, output⟩
  obtain ⟨assignment, returned, _, ordered⟩ := proofs.circuitOrdered use.saplingSource matrices setup extract
  obtain ⟨value, signed⟩ := Acceptance.RedJubjub.modern_balance use.source use.owner
  have net := binding.net returned ordered use.protocolBinding use.bounds signed
  obtain ⟨event, found, opened⟩ := sapling_v7_opened use body ordered (value.symm.trans net)
  exact ⟨assignment,event,returned,found,opened⟩

open Zcash.Validation.Historical.SaplingAuthorization (Rows SpendSource OutputSource componentOf)
open Authorization.Shielded (SaplingExtraction SaplingExtractionLaws SaplingStatements SaplingVerified saplingBindingKey)

private theorem represented_rows {α β γ : Type} {relation : β → γ → Prop} {rep : α → β}
    {xs : List α} {ys : List γ} (rows : Rows (fun x y => relation (rep x) y) xs ys) :
    Rows relation (xs.map rep) ys := by
  induction rows with
  | nil => exact .nil
  | cons head _ tail => exact .cons head tail

/-- On native Sapling, adapt the actual per-site signature judgments before
using the paired proof and binding returns. No receipt is used in place of
its selected circuit relation. -/
theorem sapling_v7_native {p plan es i tx r v s bs k b rep e prim roots red}
    (use : V7BundleAt p plan es i tx r v s bs k b rep e prim)
    (body : r.frame.body = .modern v roots)
    (extractor : SaplingExtraction)
    (extract : SaplingExtractionLaws group b rep (algorithms prim) Concrete.primitives red e.receipts extractor)
    (spend : ∀ (j : Nat) x, b.spends[j]? = some x →
      (algorithms prim).spendAuthorization (rep.spend x).rk x.auth.message x.auth.signature →
      RedJubjub.SpendValid group red (rep.spend x).rk x.auth.message x.auth.signature)
    (binding : (algorithms prim).bindingAuthorization (saplingBindingKey group b rep)
      b.binding.message b.binding.signature →
      RedJubjub.BindingValid group red (saplingBindingKey group b rep) b.binding.message b.binding.signature) :
    ∃ ws event, extractor.proofs b e.receipts = some ws ∧
      (ShieldedState.events r).sapling = some event ∧ SaplingOpened event ws := by
  have verified := use.verified
  obtain ⟨ws, returned, sw, ow⟩ := extract.proofs verified
  have statements : SaplingStatements group b rep Concrete.primitives red := by
    refine ⟨?_, ?_, binding verified.binding⟩
    · intro j x hit
      obtain ⟨w, _, rel⟩ := sw.atLeft hit
      exact ⟨⟨w,rel⟩,spend j x hit (verified.spend j x hit).2⟩
    · intro j x hit
      obtain ⟨w, _, rel⟩ := ow.atLeft hit
      exact ⟨w,rel⟩
  obtain ⟨value, signed⟩ := Acceptance.RedJubjub.modern_balance use.source use.owner
  obtain ⟨selected, same, hidden⟩ := verified.balance statements Jubjub.laws extract
    (Nat.lt_trans use.bounds.1 (by decide)) (Nat.lt_trans use.bounds.2 (by decide)) signed
  cases Option.some.inj (same.symm.trans returned)
  obtain ⟨event, found, opened⟩ := sapling_v7_opened use body
    ⟨represented_rows sw, represented_rows ow⟩ (value.symm.trans hidden)
  exact ⟨ws,event,returned,found,opened⟩

/-- Two openings of the exact selected binding fold. The cryptographic
condition excludes equivocation on this pair, not every abstract opening
or any proposed value equation. -/
def SaplingBindingPair (key : Point) (balance : Int) (ws : Witnesses) : Prop :=
  ∃ k : Fin jubjubR,
    group.scale 8 key = group.scale 8 (group.scale (Int.ofNat k.val) group.randomnessBase) ∧
    ¬ DistinctValueOpenings group key (residual ws.spends ws.outputs balance)
      (totalRandomness ws.spends ws.outputs) k

/-- Exact-input V7 extraction after either native proof interpretation or
receipt-free Groth16 checking. The balance is derived from the same
represented rows and the paired binding return. -/
theorem sapling_v7_ordered {p plan es i tx r v s bs k b rep e prim roots ws}
    (use : V7BundleAt p plan es i tx r v s bs k b rep e prim)
    (body : r.frame.body = .modern v roots)
    (ordered : Ordered group Concrete.primitives (v7CircuitPlan b rep) ws)
    (binding : SaplingBindingPair (saplingBindingKey group b rep) b.source.owner.balance ws) :
    ∃ event, (ShieldedState.events r).sapling = some event ∧ SaplingOpened event ws := by
  obtain ⟨secret, cleared, secure⟩ := binding
  have residualKey : saplingBindingKey group b rep =
      group.commitInt (residual ws.spends ws.outputs b.source.owner.balance)
        (totalRandomness ws.spends ws.outputs) := by
    have sc := ordered.openings.1
    have oc := ordered.openings.2
    simp only [v7CircuitPlan, List.map_map, Function.comp_def] at sc oc
    rw [saplingBindingKey, sc, oc, bindingKey_residual Jubjub.laws]
  have modular : residual ws.spends ws.outputs b.source.owner.balance % (jubjubR : Int) = 0 := by
    by_contra nonzero
    exact secure (distinctOpenings_of_nonzero Jubjub.laws _ _ _ _ residualKey secret cleared nonzero)
  obtain ⟨value, signed⟩ := Acceptance.RedJubjub.modern_balance use.source use.owner
  have ns : ws.spends.length < 2 ^ 64 := by
    rw [← ordered.spends.lengths]
    exact Nat.lt_trans (by simpa [v7CircuitPlan] using use.bounds.1 : _ < 65536) (by decide)
  have no : ws.outputs.length < 2 ^ 64 := by
    rw [← ordered.outputs.lengths]
    exact Nat.lt_trans (by simpa [v7CircuitPlan] using use.bounds.2 : _ < 65536) (by decide)
  have net := (Int.sub_eq_zero.mp (residual_eq_zero_of_mod _ _ _ ns no signed modular)).symm
  exact sapling_v7_opened use body ordered (value.symm.trans net)

def SaplingLegacyOpens (m : Acceptance.Meaning) (work : Acceptance.Work) (answers : Acceptance.Answers)
    (i : Nat) (v : Zcash.Validation.Historical.ActionAuthorization.TxView) (ws : Witnesses) : Prop :=
  ∀ (row : Acceptance.MixedShielded.OldRow) (k : Nat) e balance span binding spends outputs,
    (Acceptance.MixedShielded.jobs work.plan)[Acceptance.RedPallas.jobIndex work.plan i k]? = some (.old row .sapling) →
    answers.shielded[Acceptance.RedPallas.jobIndex work.plan i k]? = some e →
    (∀ receipt ∈ e.receipts, m.shielded.meaning (.old row .sapling) receipt.call) →
    (componentOf v).balance = some (balance,span) → (componentOf v).bindingSig = some binding →
    Rows (SpendSource group ((componentOf v).anchor.map Prod.fst)) (componentOf v).spends spends →
    Rows (OutputSource group) (componentOf v).outputs outputs →
    let key := group.bindingKey (spends.map (·.cv)) (outputs.map (·.cv)) balance
    key.representation = e.derived →
    Ordered group Concrete.primitives ⟨⟨spends,outputs,key⟩,row.message⟩ ws ∧ SaplingBindingPair key balance ws ∧
      ws.spends.length < 2 ^ 64 ∧ ws.outputs.length < 2 ^ 64 ∧ SignedBalance balance

/-- The selected old mixed job can be native or the local Sapling checker.
This is the original V5/V6 grammar and common message, not a V7 projection.
The extractor's two returns provide the cofactor-cleared binding condition
and the exact ordered proof assignment. -/
theorem sapling_old_opened {m q after build c work answers auth trees mmr} {i : Nat}
    {v : Zcash.Validation.Historical.ActionAuthorization.TxView} {resolved : Coins.Resolved} {body : Fees.LegacyBody}
    (step : Acceptance.Transition m q after build c work answers auth trees mmr)
    (wire : c.prepared.block.view.transactions[i]? = some (.old v.supported))
    (atRow : c.prepared.proposal.rows[i]? = some resolved) (old : resolved.frame.body = .old body)
    (present : (componentOf v).bindingSig.isSome = true)
    {ws : Witnesses} (opens : SaplingLegacyOpens m work answers i v ws) :
    ∃ event, (ShieldedState.events resolved).sapling = some event ∧ SaplingOpened event ws := by
  obtain ⟨previous,message,_,_,scheduled⟩ := step.shielded.old i v resolved body wire atRow old
  obtain ⟨k, slot⟩ := List.mem_iff_getElem?.mp (Acceptance.MixedShielded.sapling_pool_present v present)
  let row : Acceptance.MixedShielded.OldRow := ⟨i,resolved,v,previous,message,Acceptance.MixedShielded.pools v⟩
  have jobAt : (Acceptance.MixedShielded.jobs work.plan)[Acceptance.RedPallas.jobIndex work.plan i k]? =
      some (.old row .sapling) :=
    Acceptance.RedPallas.job_at scheduled (by simp [Acceptance.RedPallas.rowJobs,row,List.getElem?_map,slot])
  obtain ⟨e, evidenceAt, associated, _⟩ := step.shielded.ordered.at jobAt
  have meaning := verifiedAt step.shielded.verified jobAt evidenceAt
  have check : Acceptance.MixedShielded.checkOldSapling row e.derived e.receipts = true := associated
  obtain ⟨balance, span, sign, spends, outputs, value, binding, spendSource, outputSource, fold⟩ :=
    Acceptance.MixedShielded.checkOldSapling_source check
  change (componentOf v).balance = some (balance,span) at value
  obtain ⟨ordered, ⟨k', cleared, secure⟩, ns, no, signed⟩ :=
    opens row k e balance span sign spends outputs jobAt evidenceAt meaning value binding spendSource outputSource fold
  have residualKey : group.bindingKey (spends.map (·.cv)) (outputs.map (·.cv)) balance =
      group.commitInt (residual ws.spends ws.outputs balance) (totalRandomness ws.spends ws.outputs) := by
    have sc := ordered.openings.1
    have oc := ordered.openings.2
    change spends.map SpendInputs.cv = _ at sc
    change outputs.map OutputInputs.cv = _ at oc
    rw [sc, oc, bindingKey_residual Jubjub.laws]
  have modular : residual ws.spends ws.outputs balance % (jubjubR : Int) = 0 := by
    by_contra nonzero
    exact secure (distinctOpenings_of_nonzero Jubjub.laws _ _ _ _ residualKey k' cleared nonzero)
  have hidden : balance = ws.net := (Int.sub_eq_zero.mp
    (residual_eq_zero_of_mod _ _ _ ns no signed modular)).symm
  have frame := legacy_frame_of_transition step wire atRow old
  have source := (ShieldedState.events_readback resolved).2.2.2.2
  rw [old,frame] at source
  have read : ShieldedState.OldSaplingReadback (componentOf v) (ShieldedState.events resolved).sapling := by
    cases v <;> exact source.1
  cases hit : (ShieldedState.events resolved).sapling with
  | none => simp [ShieldedState.OldSaplingReadback, value, hit] at read
  | some event =>
    have fields : event.balance = balance ∧ event.anchor = (componentOf v).anchor ∧
        ShieldedState.SaplingReadback (componentOf v).spends (componentOf v).outputs event := by
      simpa only [ShieldedState.OldSaplingReadback, value, hit] using read
    obtain ⟨eqValue, anchor, spend, output⟩ := fields
    refine ⟨event, rfl, spend.1.trans (spendSource.lengths.trans ordered.spends.lengths),
      output.1.trans (outputSource.lengths.trans ordered.outputs.lengths), ?_, ?_, eqValue.trans hidden⟩
    · intro j f selected
      obtain ⟨effect, atEffect, rfl⟩ := fieldStream_at spend selected
      obtain ⟨inputs, atInput, src⟩ := spendSource.atLeft atEffect
      obtain ⟨w, hw, rel⟩ := ordered.spends.atLeft atInput
      exact ⟨inputs,w,hw,rel,by simpa [anchor, Function.comp_def, Option.bind_map] using src.shared,
        src.nullifier.symm.trans (Concrete.spendEquations rel).nullifier⟩
    · intro j f selected
      obtain ⟨effect, atEffect, rfl⟩ := fieldStream_at output selected
      obtain ⟨inputs, atInput, src⟩ := outputSource.atLeft atEffect
      obtain ⟨w, hw, rel⟩ := ordered.outputs.atLeft atInput
      exact ⟨inputs,w,hw,rel,src.cmu⟩

end Zcash.Experimental.NU8.Monetary
