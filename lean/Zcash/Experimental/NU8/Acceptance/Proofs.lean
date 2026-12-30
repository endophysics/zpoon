module
public import Zcash.Experimental.NU8.Acceptance.ReadyProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Primitives Zcash.Pools Zcash.Validation.Historical ShieldedState
open Zcash.Transaction.V7.Shielded.Laws (bind_ok map_ok pure_ok)

theorem coverage_of_checked {m : Meaning} {q p plan build r}
    (ready : Policy.PreparedFrom m.sha q p) (schedule : MixedShielded.prepare p = .ok plan)
    (e : Evidence m build plan r) (done : MixedShielded.finish plan r.shielded = .ok ()) :
    Coverage m p plan r.shielded := by
  obtain ⟨calls,folds,encoding⟩ := MixedShielded.finish_primitives_context done e.shielded e.binding e.encoding
  have prepared : plan.prepared = p := by
    have scheduled := schedule
    simp only [MixedShielded.prepare,bind_ok,pure_ok] at scheduled
    obtain ⟨_,_,rfl⟩ := scheduled
    rfl
  exact ⟨prepared,MixedShielded.prepare_length schedule,fun _ _ => MixedShielded.original_at ready schedule,
    fun _ _ _ _ => MixedShielded.original_old_message_derived ready schedule,
    fun _ _ _ _ _ => MixedShielded.original_modern_inventory ready schedule,
    MixedShielded.finish_sound done,calls,folds,encoding⟩

private theorem begin_exact {q c reply w} (ok : beginChecks q c reply = .ok w) :
    Header.check q c.prepared.block reply = .ok w.header ∧
    effects q.before c.prepared = .ok w.effects ∧ MixedShielded.prepare c.prepared = .ok w.plan := by
  simp only [beginChecks,beginWithHeader,bind_ok,map_ok,pure_ok] at ok
  obtain ⟨h,hh,p,hp,plan,hplan,rfl⟩ := ok
  exact ⟨hh,hp,hplan⟩

private theorem authorized_exact {build c w r a} (ok : authorize build c w r = .ok a) :
    Transparent.check c.prepared build r.scripts r.old = .ok a.resources ∧
    MixedShielded.finish w.plan r.shielded = .ok () ∧ Economics.finish c r.recovery = .ok a.ledger := by
  simp only [authorize,authorizeWith,bind_ok,map_ok,pure_ok] at ok
  obtain ⟨resources,check,⟨⟩,shield,x,ledger,rfl⟩ := ok
  exact ⟨check,shield,ledger⟩

private theorem parents {s : State} {request p} (ctx : Contextual s.asState request p) :
    p.inputs.sapling.parent = s.sapling.current ∧ p.inputs.orchard.parent = s.orchard.current ∧
    p.inputs.ironwood.parent = s.ironwood.current := by
  obtain ⟨_,_,_,_,_,orchard,_,_,_,ironwood,_⟩ := Trees.prepare_sources ctx.trees
  exact ⟨(Trees.prepare_checks ctx.trees).1,orchard,ironwood⟩

/-- Construction progress is restricted to represented parent frontiers,
agreed initial roots and the two bounded operational channels. It does not
assume that any tree, or the whole validator, has already succeeded. -/
theorem tree_progress {m : Meaning} {q : Scope} {c : Economics.Candidate} {request p}
    (ctx : Contextual q.before.asState request p) (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    {job : Nat} (fits : job < 2 ^ 64) :
    ∃ trees, Trees.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen)
      (NoteTreeStaged.idealExchange m.sinsemilla) (saplingContext q job c)
      (actionContext q job c) p.inputs = .ok trees := by
  obtain ⟨l,h⟩ := prior
  obtain ⟨s,o,i⟩ := parents ctx
  obtain ⟨trees,ran,_⟩ := Trees.run_ideal_exists m.pedersen m.sinsemilla
    (saplingContext q job c) (actionContext q job c) fits fits ctx.trees
    l.sapling l.orchard l.ironwood (s.symm ▸ h.sapling) (o.symm ▸ h.orchard) (i.symm ▸ h.ironwood)
    initialS initialM
  exact ⟨trees,ran⟩

/-- Both routes discharge exactly this join. Prior fidelity supplies the old
frontiers, not a purported append, final root, funding choice or child. -/
theorem Execution.sound {m : Meaning} {q header r build out c w a trees mmr}
    (e : Execution m.sha m.pedersen m.sinsemilla build q header r out c w a trees mmr)
    (prior : Fidelity m q.before) (honest : ∀ owner, header = Header.Reply.result owner true → m.equihash owner)
    (obs : Evidence m build w.plan r) :
    Transition m q out.after build c w r a trees mmr := by
  obtain ⟨hh,effectsOk,schedule⟩ := begin_exact e.checked
  obtain ⟨script,shield,paid⟩ := authorized_exact e.authorized
  have original := original_of_prepared e.domain e.prepared
  have money := Economics.finish_sound e.prepared obs.recovery paid
  obtain ⟨ctx,block,_,proposal,events⟩ := effects_sound e.prepared.policy effectsOk
  have writes : Writes q c.prepared.block w.header w.effects a.ledger trees mmr out.after := by
    rw [e.result]
    exact child_writes ctx (proposal ▸ money.balances.symm) e.unchanged
  have coins := writes.coins
  rw [proposal] at coins
  obtain ⟨live,unique,spent⟩ := exact_inventory original coins
  have installed : out.after.pools = (assemble q.before.asState w.effects trees).pools := by rw [e.result]; rfl
  have history : History.construct q.before c.prepared.block w.effects.rows (roots out.after.pools) = .ok mmr := by
    rw [installed]; exact e.history
  obtain ⟨_,fidelity⟩ := prior
  obtain ⟨epoch,leaves,info,source⟩ := History.construct_source fidelity.mmr history
  obtain ⟨start,range,window,old,_⟩ := History.prepare_info info
  obtain ⟨s,o,i⟩ := parents ctx
  refine ⟨original,Header.check_sound _ _ _ _ _ honest hh,
    Transparent.check_sound e.prepared.policy obs.transparent script,
    coverage_of_checked e.prepared.policy schedule obs shield,money,ctx,block,proposal,events,live,unique,spent,
    writes,⟨epoch,leaves,start,range,window,old,source⟩,?_,?_⟩
  · intro l before
    obtain ⟨sapling,orchard,ironwood⟩ := Trees.construct_represents m.pedersen m.sinsemilla ctx.trees
      l.sapling l.orchard l.ironwood (s.symm ▸ before.sapling) (o.symm ▸ before.orchard)
      (i.symm ▸ before.ironwood) e.built
    have after := History.construct_preserves before.mmr history writes.profile writes.height writes.history
    rw [e.result] at after ⊢
    exact ⟨sapling,orchard,ironwood,after⟩
  · obtain ⟨sapling,orchard,ironwood⟩ := Trees.construct_empty m.pedersen m.sinsemilla _ _ e.built
    rw [e.result]
    exact ⟨fun h => (sapling h).trans s,fun h => (orchard h).trans o,fun h => (ironwood h).trans i⟩

theorem validate_sound {m : Meaning} {q : Scope} {header r build out}
    (prior : Fidelity m q.before) (honest : ∀ owner, header = Header.Reply.result owner true → m.equihash owner)
    (obs : ∀ c w, Economics.PreparedFrom m.sha q c → beginChecks q c header = .ok w → Evidence m build w.plan r)
    (ok : validate m.sha m.pedersen m.sinsemilla build q header r = .ok out) : Source m q out.after := by
  obtain ⟨c,w,a,trees,mmr,ran⟩ := validate_steps ok
  exact ⟨build,c,w,r,a,trees,mmr,ran.sound prior honest (obs c w ran.prepared ran.checked)⟩

theorem validateM_sound {m : Meaning} {q : Scope} {b : Backend Id} {out}
    (prior : Fidelity m q.before) (honest : Faithful m q b)
    (ok : validateM b q = .ok out) : Source m q out.after := by
  obtain ⟨c,w,a,trees,mmr,r,collected,ran⟩ := validateM_steps honest.hashes honest.sapling honest.action ok
  exact ⟨b.build,c,w,r,a,trees,mmr,ran.sound prior (honest.header _) (honest.observations _ _ _ collected)⟩

theorem Source.recorded {m q s} (source : Source m q s) :
    Recorded m.sha Blake2b256.Model.hash q.before q.stop q.input.cursor s := by
  obtain ⟨_,c,_,_,_,_,_,t⟩ := source
  exact ⟨c.prepared.block,_,_,_,t.original.context,t.original.bytes.toCommitments,
    t.original.commitments,t.original.unique,t.writes.profile,t.writes.height,t.writes.tip,
    t.writes.sprout,by rw [t.writes.history]; rfl,t.writes.original⟩

theorem validate_recorded {m : Meaning} {q : Scope} {header r build out}
    (prior : Fidelity m q.before) (honest : ∀ owner, header = Header.Reply.result owner true → m.equihash owner)
    (obs : ∀ c w, Economics.PreparedFrom m.sha q c → beginChecks q c header = .ok w → Evidence m build w.plan r)
    (ok : validate m.sha m.pedersen m.sinsemilla build q header r = .ok out) :
    Source m q out.after ∧ Recorded m.sha Blake2b256.Model.hash q.before q.stop q.input.cursor out.after :=
  let step := validate_sound prior honest obs ok
  ⟨step,step.recorded⟩

theorem validateM_recorded {m : Meaning} {q : Scope} {b : Backend Id} {out}
    (prior : Fidelity m q.before) (honest : Faithful m q b)
    (ok : validateM b q = .ok out) :
    Source m q out.after ∧ Recorded m.sha Blake2b256.Model.hash q.before q.stop q.input.cursor out.after :=
  let step := validateM_sound prior honest ok
  ⟨step,step.recorded⟩

theorem Source.conservation {m q s} (source : Source m q s) :
    Economics.gap s = Economics.gap q.before ∧
    s.fdldf = q.before.fdldf + Economics.sourceFuture q.before.profile.consensus (q.before.height + 1)
      (sourceTotalBlockSubsidy q.before.profile.consensus (q.before.height + 1) q.before.reserve) ∧
    s.balances.issued + s.nsmValueBalance - (q.before.balances.issued + q.before.nsmValueBalance) =
      sourceBlockSubsidy q.before.profile.consensus (q.before.height + 1) := by
  obtain ⟨_,_,_,_,_,_,_,t⟩ := source
  exact ⟨t.economic.gap_eq t.writes.ledger t.writes.profile t.writes.height,
    t.economic.fdldf t.writes.ledger,t.economic.combined t.writes.ledger⟩

end Zcash.Experimental.NU8.Acceptance
