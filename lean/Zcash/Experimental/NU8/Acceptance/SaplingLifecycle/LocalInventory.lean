module

public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Local
import all Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.LocalReplay
import all Zcash.Experimental.NU8.Selection.BatchPublication

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingLifecycle

open Zcash.Chain.Historical Zcash.Validation.Historical UtxoProvenance
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Primitives.Blake2b256.Model (hash)
open Parallel.SpendBatch

/-- The replay's existing source history and the local provenance of every
modern record in its actual image. Each implication uses that record's own
parent and the session that issued the selected replay. -/
structure LocalInventory (m : Meaning) (keys : SaplingGroth16.Keys) (session : Nat)
    (image : Selection.Image) : Prop where
  replay : LocalReplay (SaplingLocal.meaning keys m) keys image
  installed : ∀ (n : Nat) edge, image.recent[n]? = some edge →
    Fidelity (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)) (issuedScope edge).before →
      SaplingLocal.Installed keys (ProtocolPedersen.meaning m) (issuedScope edge) edge.checked ∧
      (∀ e ∈ edge.checked.localSapling, e.owner.session = session)

theorem LocalInventory.historicalStart {m keys session past}
    (history : Branch.RetainedLocal (Selection.primitives (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)))
      keys past) : LocalInventory m keys session ⟨past, []⟩ :=
  ⟨.historicalStart history, by simp⟩

/-- At the retained ordinal the original parent supplies fidelity. Read the
installation and owners for the very checked value at that ordinal. -/
theorem LocalInventory.edge {m keys session image n edge} (h : LocalInventory m keys session image)
    (initial : SaplingTreeValidation.InitialRootAgreement tree image.past.state.profile)
    (hit : image.recent[n]? = some edge) :
    RetainedEdge (SaplingLocal.meaning keys m) image.past image.recent n edge ∧
      SaplingLocal.Installed keys (ProtocolPedersen.meaning m) (issuedScope edge) edge.checked ∧
      (∀ e ∈ edge.checked.localSapling, e.owner.session = session) := by
  have atEdge := h.replay.edge initial hit
  obtain ⟨_, parent, _, _⟩ := atEdge.accepted
  exact ⟨atEdge, h.installed n edge hit (parent.chain.project.fidelity parent.start)⟩

/-- The order alone does not identify a creator's authorization. Keep its
actual local answers on the very occurrence used for the anchor history. -/
structure RetainedAnswers (session : Nat) (records : List RetainedCore.Edge)
    (xs : List SuffixOccurrence) : Prop where
  order : xs.map (fun x => (x.request,x.child)) = records.map (fun e => (issuedScope e,e.checked.after))
  indexed : ∀ (i : Nat) x, xs[i]? = some x → ∃ edge, records[i]? = some edge ∧
    SaplingLocal.Used edge.checked x.plan x.shielded ∧
    ∀ ev ∈ edge.checked.localSapling, ev.owner.session = session

/-- Rebuild the parent from the tickets, not from arbitrary transitions
with the same children. The source chain determines the order and cuts;
each ticket determines which authorization to use at its cut. -/
private theorem installedHistory {m keys session start xs last} {records : List RetainedCore.Edge}
    (chain : SuffixChain (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)) start xs last)
    (order : xs.map (fun x => (x.request,x.child)) = records.map (fun e => (issuedScope e,e.checked.after)))
    (installed : ∀ edge ∈ records,
      SaplingLocal.Installed keys (ProtocolPedersen.meaning m) (issuedScope edge) edge.checked ∧
      ∀ ev ∈ edge.checked.localSapling, ev.owner.session = session) :
    ∃ ys, SuffixChain (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)) start ys last ∧
      RetainedAnswers session records ys := by
  induction chain generalizing records with
  | origin =>
    cases records with
    | nil => exact ⟨[],.origin,rfl,by simp⟩
    | cons => contradiction
  | @next prior q out build c w r a trees mmr before step ih =>
    cases records with
    | nil => contradiction
    | cons edge rest =>
      obtain ⟨head,tail⟩ := List.cons.inj order
      change (q,out) = (issuedScope edge,edge.checked.after) at head
      obtain ⟨qEq,outEq⟩ := Prod.mk.inj head
      subst q out
      obtain ⟨ys,history,paired⟩ := ih tail (fun e mem => installed e (.tail _ mem))
      obtain ⟨⟨_,_,_,_,_,_,_,actual,used⟩,owners⟩ := installed edge (.head _)
      refine ⟨_,.next history actual,congrArg (_ :: ·) paired.order,?_⟩
      intro i x atX
      cases i with
      | zero =>
        cases Option.some.inj atX
        exact ⟨edge,rfl,used,owners⟩
      | succ i => exact paired.indexed i x atX

/-- Use the installed transition and its inventory together when selecting
Spends. The selected public state and accounting row, and any subsequent
circuit opening, can all be read from this same transition. -/
theorem LocalInventory.selectSpends {m keys session image n edge} (h : LocalInventory m keys session image)
    (initial : SaplingTreeValidation.InitialRootAgreement tree image.past.state.profile)
    (hit : image.recent[n]? = some edge) :
    ∃ earlier build c work replies auth trees mmr,
      Parent (SaplingLocal.meaning keys m) image.past earlier (issuedScope edge).before ∧
      RetainedAnswers session (image.recent.drop (n+1)) earlier ∧
      Transition (ProtocolPedersen.meaning (SaplingLocal.meaning keys m))
        (issuedScope edge) edge.checked.after build c work replies auth trees mmr ∧
      SaplingLocal.Used edge.checked work.plan replies.shielded ∧
      (∀ e ∈ edge.checked.localSapling, e.owner.session = session) ∧
      SpendSelection (SaplingLocal.meaning keys m) image.past earlier (issuedScope edge) edge.checked.after c work replies := by
  obtain ⟨retained, installed, owners⟩ := h.edge initial hit
  obtain ⟨earlier, parent, order, _⟩ := retained.accepted
  obtain ⟨build,c,work,replies,auth,trees,mmr,step,inventory⟩ := installed
  obtain ⟨xs,chain,paired⟩ := installedHistory (session := session) parent.chain order (by
    intro e mem
    obtain ⟨i,atEdge⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_drop mem)
    exact (h.edge initial atEdge).2)
  have joined : Parent (SaplingLocal.meaning keys m) image.past xs (issuedScope edge).before :=
    ⟨parent.history,parent.initial,parent.start,chain⟩
  exact ⟨xs,build,c,work,replies,auth,trees,mmr,joined,paired,step,inventory,owners,
    SaplingLifecycle.selectSpends joined step⟩

/-- Specialize an installed inventory to the original Spend's job. The
session in the expected owner is independent of the evidence's own fields. -/
theorem AcceptedSpend.localEvidence {m keys session past earlier q c work replies i j tx row v s bs k b rep e effect x a}
    {out : Ready q}
    (picked : AcceptedSpend (SaplingLocal.meaning keys m) past earlier q out.after c work replies
      i j tx row v s bs k b rep e effect x a)
    {build auth trees mmr}
    (step : Transition (ProtocolPedersen.meaning (SaplingLocal.meaning keys m))
      q out.after build c work replies auth trees mmr)
    (inventory : SaplingLocal.Used out work.plan replies.shielded)
    (owners : ∀ ev ∈ out.localSapling, ev.owner.session = session) :
    ∃ ev : LocalSaplingCheck.Evidence, e = .localSapling ev ∧ ev ∈ out.localSapling ∧
      ev.owner = LocalSaplingCheck.owner session c.prepared (RedPallas.jobIndex work.plan i k) ∧
      ev.keys = keys ∧ ev.site = .v7
        (Authorization.Shielded.job c.prepared.request.parent.economics.cut s (.sapling b)) (RedJubjub.modernWire b) := by
  obtain ⟨ev,exactEvidence,kept,owner,selectedKeys,site⟩ := inventory.v7At picked.bundle
  rw [owners ev kept,step.shielded.prepared] at owner
  exact ⟨ev,exactEvidence,kept,owner,selectedKeys,site⟩

/-- A historical creator in the inherited common prefix is not inferred to
have local authorization. A freshly local creator has the original opened
edge and selected proof input, using the retained parent invariant. -/
theorem LocalInventory.historicalCreator {m keys session image old pos leaf site}
    (h : LocalInventory m keys session image)
    (origin : SaplingOutputAt m.sha hash old pos leaf site) (within : old <+: Branch.occurrences image.past) :
    (∃ edge, image.past.records.reverse[site.blockIndex]? = some edge ∧ Branch.occurrence edge = site.block ∧
      ∃ common, Branch.Certified (Selection.primitives (ProtocolPedersen.meaning (SaplingLocal.meaning keys m))) common ∧
        common.records.reverse[site.blockIndex]? = some edge) ∨
    ∃ edge accepted checked input,
      HistoricalLocalOutput (m := SaplingLocal.meaning keys m) (past := image.past) (keys := keys)
        origin edge accepted checked input := by
  obtain ⟨edge,found,record⟩ := Branch.retainedSaplingOutputEdge origin within
  rcases h.replay.historical.atEdge found with common | ⟨prior, observed⟩
  · exact .inl ⟨edge,found,record,common⟩
  · refine .inr (historicalLocalOutput (m := SaplingLocal.meaning keys m) origin within ?_)
    intro candidate exactAt
    have same := Option.some.inj (exactAt.symm.trans found)
    subst candidate
    exact ⟨prior.invariant, observed⟩

private inductive InventoryEdge (m : Meaning) (keys : SaplingGroth16.Keys) (v : Selection.Validators IO)
    (c : Selection.Controller) (x : Selection.Request) : Selection.Image → Prop where
  | historical (out : Branch.Checked (Selection.historicalParent c) x.block)
      (lane : Selection.route c.active.image = .ok .historical)
      (returned : Returned (v.historical c.session (Selection.historicalParent c) x.block) (.ok out)) :
      InventoryEdge m keys v c x ⟨(Branch.install out).active,[]⟩
  | modern (out : Ready (Selection.modernScope c x))
      (lane : Selection.route c.active.image = .ok .activation ∨ Selection.route c.active.image = .ok .modern)
      (returned : Returned (v.modern c.session (Selection.modernScope c x)) (.ok out))
      (readback : Fidelity (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)) (Selection.modernScope c x).before →
        SaplingLocal.Installed keys (ProtocolPedersen.meaning m) (Selection.modernScope c x) out ∧
        (∀ e ∈ out.localSapling, e.owner.session = c.session)) :
      InventoryEdge m keys v c x (Selection.extend c.active.image c.generation x.block.source out)

private theorem InventoryEdge.source {m keys v c x image} (observed : InventoryEdge m keys v c x image) :
    Selection.BatchSourceEdge (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)) v c x image := by
  cases observed with
  | historical out lane returned => exact .historical out lane returned
  | modern out lane returned readback => exact .modern out lane returned (installedPreserves fun prior => (readback prior).1)

private theorem replayedInventoryEdges {m keys v first xs next}
    (ran : Selection.Replayed (@Selection.install)
      (fun c x out => Selection.ObservedEdge v c x out.image) first xs next)
    (readback : ∀ session q out, Returned (v.modern session q) (.ok out) → out.batch ⊆ next.active.image.batch →
      Fidelity (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)) q.before →
        SaplingLocal.Installed keys (ProtocolPedersen.meaning m) q out ∧
        (∀ e ∈ out.localSapling, e.owner.session = session)) :
    Selection.Replayed (@Selection.install) (fun c x out => InventoryEdge m keys v c x out.image) first xs next := by
  induction ran with
  | nil => exact .nil
  | @cons c x xs child ok checked rest ih =>
    refine .cons ok ?_ (ih readback)
    have kept : ok.image.batch ⊆ child.active.image.batch := rest.batch_mono
    generalize eq : ok.image = after at checked kept ⊢
    cases checked with
    | historical out lane returned => exact .historical out lane returned
    | modern out lane _ returned =>
      exact .modern out lane returned (readback _ _ _ returned (fun _ seen => kept (List.mem_append_left _ seen)))

private theorem extendInventory {m keys v c x image}
    (ran : InventoryEdge m keys v c x image)
    (prior : ∀ (n : Nat) edge, c.active.image.recent[n]? = some edge →
      Fidelity (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)) (issuedScope edge).before →
        SaplingLocal.Installed keys (ProtocolPedersen.meaning m) (issuedScope edge) edge.checked ∧
        (∀ e ∈ edge.checked.localSapling, e.owner.session = c.session)) :
    ∀ (n : Nat) edge, image.recent[n]? = some edge →
      Fidelity (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)) (issuedScope edge).before →
        SaplingLocal.Installed keys (ProtocolPedersen.meaning m) (issuedScope edge) edge.checked ∧
        (∀ e ∈ edge.checked.localSapling, e.owner.session = c.session) := by
  cases ran with
  | historical => simp
  | modern out lane returned readback =>
    intro n edge hit
    cases n with
    | zero =>
      have same : (⟨c.generation,x.block.source,c.active.image.phase,out⟩ : RetainedCore.Edge) = edge :=
        Option.some.inj hit
      subst edge
      exact readback
    | succ n => exact prior n edge hit

private theorem replayedInventory {m keys v first xs next}
    (ran : Selection.Replayed (@Selection.install)
      (fun c x out => InventoryEdge m keys v c x out.image) first xs next)
    (boundary : LocalReplayBoundary (SaplingLocal.meaning keys m) keys v)
    (before : LocalInventory m keys first.session first.active.image) :
    LocalInventory m keys first.session next.active.image := by
  refine ⟨before.replay.replayed boundary (ran.consequence (fun _ _ _ observed => observed.source)), ?_⟩
  have keep := before.installed
  clear before boundary
  induction ran with
  | nil => exact keep
  | @cons c x xs child ok checked rest ih => exact ih (extendInventory (c := c) checked keep)

/-- Extend the inventory over the actual observed replay. For conditional
readback, inclusion transports the final image's bad-event exclusion to
each reached modern return. -/
theorem LocalInventory.replayed {m keys v first xs next}
    (boundary : LocalReplayBoundary (SaplingLocal.meaning keys m) keys v)
    (before : LocalInventory m keys first.session first.active.image)
    (ran : Selection.Replayed (@Selection.install)
      (fun c x out => Selection.ObservedEdge v c x out.image) first xs next)
    (readback : ∀ session q out, Returned (v.modern session q) (.ok out) → out.batch ⊆ next.active.image.batch →
      Fidelity (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)) q.before →
        SaplingLocal.Installed keys (ProtocolPedersen.meaning m) q out ∧
        (∀ e ∈ out.localSapling, e.owner.session = session)) :
    LocalInventory m keys first.session next.active.image :=
  replayedInventory (replayedInventoryEdges ran readback) boundary before

private theorem publishInventory {m keys v book key result}
    (ran : Returned (Selection.publishM v book key) result) (success : result.status = .published)
    (boundary : LocalReplayBoundary (SaplingLocal.meaning keys m) keys v)
    (readback : ∀ session q out, Returned (v.modern session q) (.ok out) →
      out.batch ⊆ result.book.current.active.image.batch →
      Fidelity (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)) q.before →
        SaplingLocal.Installed keys (ProtocolPedersen.meaning m) q out ∧
        (∀ e ∈ out.localSapling, e.owner.session = session))
    (totals : ∀ t ∈ Selection.eligible book, Selection.SourceTotal t.path.image.past
      (t.path.image.recent.map RetainedCore.Edge.source) (Selection.score t))
    (rewound : ∀ tip base, Selection.nominate book = .ok tip →
      Selection.rewind book.current.session book.current.generation book.current.active
        (Selection.handles book.current.active tip.path) = .ok base → LocalInventory m keys book.current.session base.image) :
    ∃ tip, Selection.Greatest (Selection.roster book) tip ∧ Selection.nominate book = .ok tip ∧
      key = Selection.ticket book tip ∧ Selection.Matches result.book.current.active tip.path ∧
      LocalInventory m keys book.current.session result.book.current.active.image := by
  obtain ⟨_,_,executed⟩ := ran
  obtain ⟨tip,base,next,selected,keyEq,cut,replayed,installed,agrees,_⟩ := Selection.publishIO executed success
  have same : result.book.current.active = next.active := by rw [installed]; split <;> rfl
  have inventory := LocalInventory.replayed (first := ⟨base,book.current.generation,book.current.session⟩)
    boundary (rewound tip base selected cut) replayed (by simpa only [same] using readback)
  exact ⟨tip,greatestOfNomination selected totals,selected,keyEq,agrees,same ▸ inventory⟩

/-- Strict or deterministic publication preserves the exact indexed local
inventory for the common retained cut and every freshly checked modern edge. -/
theorem publishIO_localInventory {m keys v book key result}
    (ran : Returned (Selection.publishM v book key) result) (success : result.status = .published)
    (boundary : LocalReplayBoundary (SaplingLocal.meaning keys m) keys v)
    (modern : ∀ session q out, Returned (v.modern session q) (.ok out) →
      Fidelity (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)) q.before →
        SaplingLocal.Installed keys (ProtocolPedersen.meaning m) q out ∧
        (∀ e ∈ out.localSapling, e.owner.session = session))
    (totals : ∀ t ∈ Selection.eligible book, Selection.SourceTotal t.path.image.past
      (t.path.image.recent.map RetainedCore.Edge.source) (Selection.score t))
    (rewound : ∀ tip base, Selection.nominate book = .ok tip →
      Selection.rewind book.current.session book.current.generation book.current.active
        (Selection.handles book.current.active tip.path) = .ok base → LocalInventory m keys book.current.session base.image) :
    ∃ tip, Selection.Greatest (Selection.roster book) tip ∧ Selection.nominate book = .ok tip ∧
      key = Selection.ticket book tip ∧ Selection.Matches result.book.current.active tip.path ∧
      LocalInventory m keys book.current.session result.book.current.active.image :=
  publishInventory ran success boundary (fun session q out returned _ => modern session q out returned) totals rewound

/-- For conditional publication the bad-event exclusion belongs to the
actual published image. Each fresh edge's observations occur in that image;
no conditional authorization of an unobserved attempt is needed. -/
theorem publishIO_batchLocalInventory {m keys v book key result}
    (ran : Returned (Selection.publishM v book key) result) (success : result.status = .published)
    (boundary : LocalReplayBoundary (SaplingLocal.meaning keys m) keys v)
    (readback : ∀ session q out, Returned (v.modern session q) (.ok out) → ¬ TranscriptBad out.batch →
      Fidelity (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)) q.before →
        SaplingLocal.Installed keys (ProtocolPedersen.meaning m) q out ∧
        (∀ e ∈ out.localSapling, e.owner.session = session))
    (safe : ¬ TranscriptBad result.book.current.active.image.batch)
    (totals : ∀ t ∈ Selection.eligible book, Selection.SourceTotal t.path.image.past
      (t.path.image.recent.map RetainedCore.Edge.source) (Selection.score t))
    (rewound : ∀ tip base, Selection.nominate book = .ok tip →
      Selection.rewind book.current.session book.current.generation book.current.active
        (Selection.handles book.current.active tip.path) = .ok base → LocalInventory m keys book.current.session base.image) :
    ∃ tip, Selection.Greatest (Selection.roster book) tip ∧ Selection.nominate book = .ok tip ∧
      key = Selection.ticket book tip ∧ Selection.Matches result.book.current.active tip.path ∧
      LocalInventory m keys book.current.session result.book.current.active.image := by
  refine publishInventory ran success boundary ?_ totals rewound
  intro session q out returned kept
  apply readback session q out returned
  rintro ⟨o,seen,bad⟩
  exact safe ⟨o,kept seen,bad⟩

end Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
