module

public import Zcash.Experimental.NU8.ShieldedState.Exec
public import Zcash.Experimental.NU8.ShieldedState.EventProofs
public import Zcash.Experimental.NU8.ShieldedState.InventoryHistory
public import Zcash.Experimental.NU8.ShieldedState.TreeProofs
public import Zcash.Experimental.NU8.Block.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.ShieldedState
open Zcash.Types Zcash.Primitives Zcash.Validation.Historical Zcash.Pools
open Zcash.Experimental.NU8.Authorization
open Zcash.Transaction.V7.Shielded.Laws (bind_ok map_ok pure_ok)

/-- The selected cut is supplied. Resolution and public arithmetic are checked,
not supplied. No assertion here about the ancestry of an imported extension. -/
structure Contextual (s : State) (q : Request) (p : Prepared) : Prop where
  parent : ParentAgreement q.context s q.parent
  matched : ∃ checked, Block.check Blake2b256.Model.hash q.context p.block = .ok checked ∧
    Block.HeaderMatch Blake2b256.Model.hash q.context p.block checked
  manifest : Block.Resolver.request p.block q.context q.parent q.funding q.input.job q.input.budget = .ok p.request
  submitted : (Authorization.submit s.profile p.request).2 = .ok p.proposal
  selected : p.request.parent = q.parent ∧ p.request.parameters = ⟨q.context.epoch,q.input.job,q.input.budget⟩ ∧
    p.request.funding = q.funding ∧ p.request.transactions = Block.Resolver.manifest p.block
  ordered : p.rows = p.proposal.rows.map events
  orchard : ∀ r ∈ p.rows, OrchardRule r
  inventory : Inventory.Valid s p.rows p.fresh
  assessed : Coins.Assessed s.profile q.parent.economics p.proposal.economics.funding p.proposal.rows p.proposal.economics
  balances : ∀ pool, poolDelta pool p.proposal.economics.after.physical =
    (pool.parent s).valueBalance - (p.rows.map (fun e => e.balance pool)).sum
  trees : Trees.prepare s p.rows = .ok p.inputs
  sapling : p.inputs.sapling.leaves.map Sapling.Statement.encodeBase =
    (commitments .sapling p.rows).map (fun site => site.field.value)
  orchardLeaves : p.inputs.orchard.leaves.map Orchard.Statement.encodeBase =
    (commitments .orchard p.rows).map (fun site => site.field.value)
  ironwood : p.inputs.ironwood.leaves.map Orchard.Statement.encodeBase =
    (commitments .ironwood p.rows).map (fun site => site.field.value)

private theorem parent_balance {ctx s parent} (a : ParentAgreement ctx s parent) (pool : Pool) :
    poolDelta pool parent.economics.balances.physical = (pool.parent s).valueBalance := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sap,orc,iron,_⟩ := a
  cases pool
  · exact sap
  · exact orc
  · exact iron

theorem fromBlock_sound {q : Request} {s b p}
    (ok : fromBlock q.input q.context s q.parent q.funding b = .ok p) :
    p.block = b ∧ Contextual s q p := by
  unfold fromBlock at ok
  split at ok
  · contradiction
  rename_i agreed
  have parent := Decidable.of_not_not agreed
  simp only [bind_ok,map_ok] at ok
  obtain ⟨checked,matched,req,made,proposal,accepted,ok⟩ := ok
  split at ok
  · contradiction
  rename_i orchard
  simp only [bind_ok,map_ok,pure_ok] at ok
  obtain ⟨fresh,inserted,inputs,tree,rfl⟩ := ok
  obtain ⟨_,_,_,same,params,funding,manifest,_⟩ := Block.Resolver.request_sound made
  obtain ⟨_,_,_,_,_,_,_,_,_,econ⟩ := ((Authorization.submit_iff ..).mp accepted).2.2
  change Coins.Assessed s.profile req.parent.economics proposal.economics.funding proposal.rows proposal.economics at econ
  rw [same] at econ
  have leaves := Trees.prepare_sources tree
  refine ⟨rfl,parent,⟨checked,matched,Block.check_sound matched⟩,made,accepted,
    ⟨same,params,funding,manifest⟩,rfl,Decidable.of_not_not orchard,(Inventory.check_iff ..).mp inserted,econ,
    ?_,tree,leaves.1,leaves.2.2.2.2.2.2.1,leaves.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨_,_,rows,_,_,_,_,_,_,settled⟩ := econ
  intro pool
  exact (economic_steps_balance rows settled.2.1 pool).trans (congrArg (· - _) (parent_balance parent pool))

theorem prepare_sound {sha s q p} (ok : prepare sha s q = .ok p) :
    Block.decodeExact sha Blake2b256.Model.hash q.input = .ok p.block ∧
    Block.Source sha Blake2b256.Model.hash q.input p.block ∧ Contextual s q p ∧
    p.rows.length = p.block.view.transactions.length := by
  simp only [prepare,bind_ok,map_ok] at ok
  obtain ⟨b,read,done⟩ := ok
  obtain ⟨rfl,ctx⟩ := fromBlock_sound (q := q) done
  have src := Block.decode_source read
  exact ⟨read,src,ctx,by rw [ctx.ordered,List.length_map]; exact
    Block.Resolver.original_count src.toInventory ctx.manifest ctx.submitted⟩

/-- The wire row, resolved coins, source sites, ZIP 219 check and economic row
all use the same ordinal, even if a different ordinal has identical bytes. -/
theorem original_effect {sha s q p j tx} (ok : prepare sha s q = .ok p)
    (hit : p.block.view.transactions[j]? = some tx) :
    ∃ br r e, p.block.rows[j]? = some br ∧ p.proposal.rows[j]? = some r ∧
      br.ordinal = j ∧ br.source = tx.source ∧ r.frame.request = Block.Resolver.occurrence br ∧
      r.frame.txid = br.txid ∧ Coins.Original p.request.parameters (Block.Resolver.occurrence br) r.frame ∧
      Block.Resolver.sameRoots br r.frame = true ∧ Coins.Aligned r.frame.inputs r.spent ∧
      p.proposal.economics.rows[j]? = some e ∧ e.resolved = r ∧
      p.rows[j]? = some (events r) ∧ EventReadback r (events r) ∧
      (∀ pool, (events r).balance pool = -poolDelta pool e.flows.deltas) ∧
      (match r.frame.body with
       | .old b => Zip219.Permitted true (Coins.legacyFacts b)
       | .modern v _ => Zip219.Permitted true (Fees.saplingFacts v.shielded)) := by
  obtain ⟨_,src,ctx,_⟩ := prepare_sound ok
  obtain ⟨br,r,atBlock,atRow,ord,cursor,request,id,original,rootsEq,aligned⟩ :=
    Block.Resolver.original_index src.toInventory ctx.manifest ctx.submitted hit
  obtain ⟨e,found,same,atEvent,read,balance,zip⟩ := economic_event_index ctx.assessed.2.2.1 atRow
  exact ⟨br,r,e,atBlock,atRow,ord,cursor,request,id,original,rootsEq,aligned,found,same,
    by rw [ctx.ordered]; exact atEvent,read,balance,zip⟩

structure ExactSlices (s : State) (p : Prepared) (trees : Triple TreeState)
    (pools : Triple NotePoolState) : Prop where
  active : ∀ k, (pools.get k).active = (k.parent s).active
  treesAt : ∀ k, (pools.get k).current = trees.get k
  balances : ∀ k, (pools.get k).valueBalance = (k.parent s).valueBalance -
    (p.rows.map (fun e => e.balance k)).sum
  anchors : ∀ k key, (pools.get k).anchors[key]? =
    if (trees.get k).root = key then some (trees.get k).root else (k.parent s).anchors[key]?
  nullifiers : ∀ k key value, (pools.get k).nullifiers[key]? = some value ↔
    (key ∈ Inventory.keys k p.rows ∧ value = key) ∨
    (key ∉ Inventory.keys k p.rows ∧ (k.parent s).nullifiers[key]? = some value)

theorem assemble_exact {q s p} (ctx : Contextual s q p) (trees : Triple TreeState) :
    ExactSlices s p trees (assemble s p trees).pools := by
  refine ⟨by intro k; cases k <;> rfl, by intro k; cases k <;> rfl, ?_, ?_, ?_⟩
  · intro k
    have eq := ctx.balances k
    cases k <;> exact eq
  · intro k key; cases k <;> exact Inventory.register_lookup _ _ key
  · intro k key v
    have lookup := Inventory.check_lookup ((Inventory.check_iff ..).mpr ctx.inventory) k key v
    cases k <;> exact lookup

theorem history_roots (s : State) (c : Candidate) :
    c.historyRoots = CheckedHistory.PoolRoots.ofState (preview s c.pools) ∧
    c.historyRoots.sapling = c.pools.sapling.current.root ∧
    c.historyRoots.orchard = c.pools.orchard.current.root ∧
    c.historyRoots.ironwood = c.pools.ironwood.current.root ∧
    preview (preview s c.pools) ⟨s.sapling,s.orchard,s.ironwood⟩ = s :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem construct_sound {sha pedersen sinsemilla s q c}
    (ok : construct sha pedersen sinsemilla s q = .ok c) :
    prepare sha s q = .ok c.prepared ∧ Block.Source sha Blake2b256.Model.hash q.input c.prepared.block ∧
    Contextual s q c.prepared ∧ ∃ trees, Trees.construct pedersen sinsemilla c.prepared.inputs = .ok trees ∧
      ExactSlices s c.prepared trees c.pools := by
  simp only [construct,bind_ok,map_ok,pure_ok] at ok
  obtain ⟨p,prepared,trees,built,rfl⟩ := ok
  obtain ⟨_,src,ctx,_⟩ := prepare_sound prepared
  exact ⟨prepared,src,ctx,trees,built,assemble_exact ctx trees⟩

/-- The actual scheduler must recover the very same plan and proposed coins.
Old rows have explicit outstanding obligations, never an empty authorization. -/
theorem authorized_sound {sha s q} {c : Candidate} {verify : Verify Id} {coverage}
    (prepared : prepare sha s q = .ok c.prepared)
    (ok : authorize (m := Id) verify c = .ok (.authorized c coverage)) :
    outstanding c.prepared.rows = [] ∧ coverage.plan.proposal = c.prepared.proposal ∧
    Shielded.prepare s.profile c.prepared.request = .ok coverage.plan ∧
    verify coverage.plan.rows.flatten = .ok coverage.answers ∧
    Shielded.finish coverage.plan coverage.answers = .ok coverage ∧
    Shielded.Covered coverage.plan coverage.answers := by
  have ctx := (prepare_sound prepared).2.2.1
  cases sched : schedule c.prepared with
  | error e => simp [authorize,sched] at ok
  | ok plan =>
    cases verified : verify plan.rows.flatten with
    | error e => simp [authorize,sched,verified] at ok
    | ok answers =>
      cases finished : Shielded.finish plan answers with
      | error e => simp [authorize,sched,verified,finished,Except.mapError,bind,Except.bind] at ok
      | ok covered =>
        simp [authorize,sched,verified,finished,Except.mapError,bind,Except.bind,pure,Except.pure] at ok
        cases ok
        obtain ⟨rfl,truth⟩ := (Shielded.finish_iff ..).mp finished
        unfold schedule at sched
        split at sched
        · contradiction
        rename_i noOld
        simp only [bind_ok,map_ok,pure_ok] at sched
        obtain ⟨jobs,scheduled,rfl⟩ := sched
        exact ⟨Decidable.of_not_not noOld,rfl,(Shielded.prepare_iff ..).mpr
          ⟨ctx.submitted,(Shielded.scheduled_iff ..).mp scheduled⟩,verified,finished,truth⟩

/-- Per-index verified-input consumer. `Planned` retains the actual resolved
coins, full message schedule and eligibility; the individual adapter and
verifier premises remain those of `Planned.sapling` and `Planned.actions`. -/
theorem verified_at {sha s q} {c : Candidate} {verify : Verify Id} {coverage j tx r v digests}
    (prepared : prepare sha s q = .ok c.prepared)
    (ok : authorize (m := Id) verify c = .ok (.authorized c coverage))
    (hit : c.prepared.block.view.transactions[j]? = some tx)
    (row : c.prepared.proposal.rows[j]? = some r) (body : r.frame.body = .modern v digests) :
    Shielded.Covered coverage.plan coverage.answers ∧
    ∃ br signed bundles, c.prepared.block.rows[j]? = some br ∧ br.ordinal = j ∧ br.source = tx.source ∧
      Shielded.Planned s.profile c.prepared.request coverage.plan j (Block.Resolver.occurrence br) r v digests signed bundles := by
  obtain ⟨_,same,plan,_,finished,covered⟩ := authorized_sound prepared ok
  obtain ⟨read,_,ctx,_⟩ := prepare_sound prepared
  obtain ⟨_,matched,_⟩ := ctx.matched
  rw [← same] at row
  obtain ⟨_,_,_,_,_,_,_,br,signed,bs,found,ord,src,_,_,_,_,_,planned,_⟩ :=
    Block.finished_shielded read matched ctx.manifest plan finished hit row body
  exact ⟨covered,br,signed,bs,found,ord,src,planned⟩

private theorem submit_id (send) (sap : SaplingExchange Id) (act : ActionExchange Id)
    (verify : Verify Id) (job auth s q) :
    submit (m := Id) send sap act verify job auth s q =
      match start send s q with
      | .error e => (s, .error e)
      | .ok p => match complete (m := Id) sap act job s p with
        | .error e => (s, .error e)
        | .ok c => (s, if auth then authorize (m := Id) verify c else .ok (.contextual c)) := by
  unfold submit
  cases start send s q with
  | error => rfl
  | ok p =>
    change (match complete (m := Id) sap act job s p with
      | .error e => (s, Except.error (α := Result) e)
      | .ok c => if auth then (s, authorize (m := Id) verify c) else (s, .ok (.contextual c))) = _
    dsimp only
    cases complete (m := Id) sap act job s p <;> cases auth <;> rfl

theorem submit_preserves (send) (sap : SaplingExchange Id) (act : ActionExchange Id)
    (verify : Verify Id) (job auth s q) :
    (submit (m := Id) send sap act verify job auth s q).1 = s := by
  rw [submit_id]
  split <;> first | rfl | split <;> rfl

/-- Staged success at either strength recovers the pure candidate. This is
one directional: operational failures are not candidate rule violations. -/
theorem submit_agrees {sha pedersen sinsemilla send} {sap : SaplingExchange Id} {act : ActionExchange Id}
    {verify : Verify Id} {job auth s} {q : Request} {result}
    (shaTruth : Block.Batch.ShaSuccess sha (Block.Staged.shaChannel q.input.job send))
    (pedersenTruth : SaplingTreeStaged.Truthful pedersen sap)
    (sinsemillaTruth : NoteTreeStaged.Truthful sinsemilla act)
    (ok : (submit (m := Id) send sap act verify job auth s q).2 = .ok result) :
    ∃ c, construct sha pedersen sinsemilla s q = .ok c ∧
      ((auth = false ∧ result = .contextual c) ∨
       (auth = true ∧ authorize (m := Id) verify c = .ok result ∧
         ∃ coverage, result = .authorized c coverage)) := by
  rw [submit_id] at ok
  cases first : start send s q with
  | error => simp [first] at ok
  | ok p =>
    have prepared : prepare sha s q = .ok p := by
      simp only [start,bind_ok,map_ok] at first
      obtain ⟨b,read,done⟩ := first
      exact (show prepare sha s q = .ok p by
        simp only [prepare,bind_ok,map_ok]; exact ⟨b,(Block.Staged.local_success shaTruth read).1,done⟩)
    cases next : complete (m := Id) sap act job s p with
    | error => simp [first,next] at ok
    | ok c =>
      have pureCandidate : construct sha pedersen sinsemilla s q = .ok c := by
        cases resultEq : Trees.run (m := Id) sap act ⟨job,p.block.headerId,s.tip,p.block.fingerprint⟩
            ⟨job,p.block.headerId,s.tip,p.block.fingerprint⟩ p.inputs with
        | error e => cases e <;> simp [complete,resultEq] at next
        | ok trees =>
          have built := Trees.run_agrees pedersen sinsemilla sap act pedersenTruth sinsemillaTruth _ _ _ _ resultEq
          simp only [complete,resultEq] at next
          simp only [construct,bind_ok,map_ok,pure_ok]
          exact ⟨p,prepared,trees,built,Except.ok.inj (show (Except.ok (assemble s p trees) : Except Error Candidate) = .ok c from next)⟩
      refine ⟨c,pureCandidate,?_⟩
      cases auth with
      | false => left; exact ⟨rfl,by simpa [first,next] using ok.symm⟩
      | true =>
        have valid : authorize (m := Id) verify c = .ok result := by simpa [first,next] using ok
        refine .inr ⟨rfl,valid,?_⟩
        cases sched : schedule c.prepared with
        | error => simp [authorize,sched] at valid
        | ok plan => cases verified : verify plan.rows.flatten with
          | error => simp [authorize,sched,verified] at valid
          | ok answers =>
            cases finished : Shielded.finish plan answers <;>
              simp [authorize,sched,verified,finished,Except.mapError,bind,Except.bind,pure,Except.pure] at valid
            exact ⟨_,Except.ok.inj valid.symm⟩

end Zcash.Experimental.NU8.ShieldedState
