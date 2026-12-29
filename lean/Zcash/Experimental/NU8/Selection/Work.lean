module

public import Zcash.Experimental.NU8.Selection.History
public import Zcash.Experimental.NU8.Block.WireProofs
public import Zcash.Experimental.NU8.Acceptance.Ancestry
public import Zcash.Chain.Historical.SelectionProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Selection
open Zcash.Chain.Historical Acceptance Zcash.Primitives Parallel.SpendBatch ShieldedState
open Zcash.Transaction.V7.Shielded.Laws (bind_ok map_ok pure_ok)

/-- Shared hash/tree interpretations; historical authorization is a separate
obligation, not inferred from a successful exchange. -/
def primitives (m : Meaning) : Branch.Interpreters :=
  ⟨m.sha,Blake2b256.Model.hash,m.sinsemilla,m.pedersen⟩

structure ModernStep (m : Meaning) (q : Scope) (s : State) : Prop where
  supported : Supported q
  profile : s.profile = q.before.profile
  height : s.height = q.before.height + 1
  work : ∃ w, Contribution ⟨q.input.cursor.bytes,q.receivedAt⟩ w ∧ s.chainWork = q.before.chainWork + w
  sound : Preserves m q s

/-- The arithmetic readback does not require an arbitrary state's tree or
MMR representation. Full source soundness additionally uses that invariant. -/
theorem staged_step_exact {m : Meaning} {q : Scope} {header c w} {a : Authorized} {trees mmr out}
    (domain : Supported q) (prepared : Economics.PreparedFrom m.sha q c)
    (start : beginChecks q c header = .ok w)
    (honest : ∀ owner, header = Header.Reply.result owner true → m.equihash owner)
    (installed : out = child q c.prepared.block w.header (assemble q.before.asState w.effects trees) a.ledger mmr)
    (sound : Preserves m q out) : ModernStep m q out := by
  simp only [beginChecks,beginWithHeader,bind_ok,map_ok,pure_ok] at start
  obtain ⟨header,checked,e,_,plan,_,he⟩ := start
  have same : header = w.header := congrArg Work.header he
  have hw := Header.check_sound m.equihash q c.prepared.block _ _ honest checked
  obtain ⟨_,_,_,_,_,_,bits,work⟩ := hw
  rw [bits] at work
  have original := original_of_prepared domain prepared
  have wire := original.bytes.wire
  have extent : q.input.cursor.position = 0 ∧ q.input.cursor.limit = q.input.cursor.bytes.size :=
    ⟨domain.2.2.2.2.2.2.1,domain.2.2.2.2.2.2.2.1⟩
  have exactCursor : q.input.cursor = ⟨q.input.cursor.bytes,0,q.input.cursor.bytes.size⟩ := by
    obtain ⟨pos,lim⟩ := extent
    conv => rhs; rw [← pos,← lim]
  rw [exactCursor] at wire
  refine ⟨domain,by rw [installed]; rfl,by rw [installed]; rfl,
    ⟨header.work,⟨c.prepared.block.view,wire,work⟩,?_⟩,sound⟩
  rw [installed,same]; rfl

theorem staged_step {m : Meaning} {q : Scope} {b : Backend Id} {ok : Ready q}
    (truth : Faithful m q b) (success : validateM b q = .ok ok) : ModernStep m q ok.after := by
  obtain ⟨c,w,a,trees,mmr,r,_,ran⟩ := validateM_steps truth.hashes truth.sapling truth.action success
  exact staged_step_exact ran.domain ran.prepared ran.checked (truth.header _) ran.result
    (fun prior => validateM_sound prior truth success)

structure Refines (m : Meaning) (v : Validators Id) : Prop where
  historical : ∀ session, Branch.Refines (primitives m) (v.historical session)
  modern : ∀ session q ok, v.modern session q = .ok ok → ModernStep m q ok.after

/-- An instantiation with real staged exchanges on both sides. The old
backend's resource and primitive premises are exactly those of
`Branch.staged_observed`; neither implication concerns a switch oracle. -/
theorem staged_refines (m : Meaning) (old : Nat → Branch.Checker Id)
    (backend : Nat → Scope → Backend Id)
    (hist : ∀ session, Branch.Refines (primitives m) (old session))
    (truth : ∀ session q, Faithful m q (backend session q)) :
    Refines m ⟨old,fun session q => validateM (backend session q) q⟩ :=
  ⟨hist,fun session q _ => staged_step (truth session q)⟩

theorem Contribution.unique {x a b} (ha : Contribution x a) (hb : Contribution x b) : a = b := by
  obtain ⟨va,sa,wa⟩ := ha
  obtain ⟨vb,sb,wb⟩ := hb
  have lhs := (Block.Wire.decodeExact_view_iff _ _).mpr sa
  have rhs := (Block.Wire.decodeExact_view_iff _ _).mpr sb
  rw [lhs] at rhs
  cases rhs
  exact Zcash.Chain.Historical.Selection.work_unique wa wb

theorem Contribution.positive {x w} (h : Contribution x w) : 0 < w := by
  obtain ⟨_,_,work⟩ := h
  exact Zcash.Chain.Historical.Selection.work_positive work

theorem SourceTotal.unique {past xs a b} (ha : SourceTotal past xs a) (hb : SourceTotal past xs b) : a = b := by
  induction ha generalizing b with
  | base h => cases hb with | base other => exact Zcash.Chain.Historical.Selection.total_unique h other
  | step _ edge ih =>
    cases hb with
    | step prior e => rw [ih prior,edge.unique e]

theorem SourceTotal.positive {past xs total} (h : SourceTotal past xs total) : 0 < total := by
  induction h with
  | base h => exact Zcash.Chain.Historical.Selection.total_positive h
  | step _ _ ih => omega

theorem work_view (p : Image) : p.work = p.phase.view.chainWork := by
  unfold Image.work; cases p.phase <;> rfl

theorem profile_view (p : Image) : p.profile = p.phase.view.profile := by
  unfold Image.profile; cases p.phase <;> rfl

theorem height_view (p : Image) : p.height = p.phase.view.height := by
  unfold Image.height; cases p.phase <;> rfl

theorem route_old {p : Image} (h : route p = .ok .historical) :
    p.recent = [] ∧ ∃ a, Deployment.Admissible p.profile a ∧
      Deployment.Within p.profile (p.height + 1) ∧ p.height + 1 < a := by
  cases selected : Deployment.select p.profile (p.height + 1) with
  | error e => simp [route,selected] at h
  | ok phase =>
    cases phase with
    | modern a => simp [route,selected] at h; split at h <;> split at h <;> cases h
    | historical =>
      have empty : p.recent = [] := by simpa [route,selected] using h
      refine ⟨empty,?_⟩
      unfold Deployment.select at selected
      split at selected
      · contradiction
      · rename_i a ha
        split at selected
        · contradiction
        · rename_i supported
          split at selected
          · contradiction
          · rename_i within
            split at selected
            · cases selected
            · exact ⟨a,(Deployment.enabled_iff ..).mp (by simpa using supported),
                Decidable.byContradiction within,Nat.lt_of_not_ge (by assumption)⟩

theorem route_new {p : Image} (h : route p = .ok .activation ∨ route p = .ok .modern) :
    ∃ a, Deployment.Admissible p.profile a ∧ Deployment.Within p.profile (p.height + 1) ∧
    ((p.recent = [] ∧ p.height + 1 = a ∧ route p = .ok .activation) ∨
      (p.recent ≠ [] ∧ a < p.height + 1 ∧ route p = .ok .modern)) := by
  cases selected : Deployment.select p.profile (p.height + 1) with
  | error e => simp [route,selected] at h
  | ok phase =>
    cases phase with
    | historical => simp [route,selected] at h; split at h <;> simp_all
    | modern a =>
      obtain ⟨ok,within,_⟩ := (Deployment.select_iff ..).mp selected
      refine ⟨a,ok,within,?_⟩
      simp only [route,selected] at h ⊢
      by_cases empty : p.recent = []
      · by_cases eq : p.height + 1 = a <;> simp [empty,eq] at h ⊢
      · by_cases lt : a < p.height + 1 <;> simp [empty,lt] at h ⊢

/-- The branch-specific historical extension, its authenticated activation
cut and modern derivation share the same predecessor. -/
structure Certified (m : Meaning) (root : Branch.Path) (i : Image) : Prop where
  forward : ∃ es, Branch.Extension (primitives m) root es i.past
  past : Branch.Certified (primitives m) i.past
  deployment : i.past.state.profile = root.state.profile
  profile : i.profile = root.state.profile
  cut : i.recent ≠ [] → ActivationCut (embed i.past.state) ∧ Configured (embed i.past.state)
  suffix : Active m i.past i.suffix
  total : SourceTotal i.past (i.recent.map RetainedCore.Edge.source) i.work

theorem Certified.initial {m root} (h : Branch.Certified (primitives m) root) : Certified m root ⟨root,[]⟩ :=
  ⟨⟨[],.here⟩,h,rfl,rfl,by simp,.root rfl,.base (Zcash.Chain.Historical.Selection.stored_total h)⟩

variable {m : Meaning} {v : Validators Id} {root : Branch.Path} {session : Nat}

def Image.batch (i : Image) : List Observation := i.recent.flatMap (·.checked.batch)

def Image.batchEntries (i : Image) : List OwnedEntry := i.recent.flatMap (·.checked.assurance.entries)

theorem Image.batchEntries_exact (i : Image) : i.batchEntries.map OwnedEntry.observation = i.batch := by
  simp only [Image.batchEntries,Image.batch,List.map_flatMap,Ready.batch,Assurance.batch]

theorem advanceHistorical {c : Controller} {x : Request} {old : Branch.Checked (historicalParent c) x.block}
    (prior : Certified m root c.active.image)
    (lane : route c.active.image = .ok .historical)
    (obs : Branch.Observed (primitives m).sha (primitives m).blake
      (primitives m).sinsemilla (primitives m).pedersen (Branch.recorded old)) :
    Certified m root ⟨(Branch.install old).active,[]⟩ ∧
      c.active.image.work < (⟨(Branch.install old).active,[]⟩ : Image).work := by
  have installed : Branch.Certified (primitives m) (Branch.install old).active := .step prior.past obs
  obtain ⟨es,fwd⟩ := prior.forward
  have profile := (Branch.journal_of_source obs.source).profile_preserved.trans prior.deployment
  refine ⟨⟨⟨es ++ [Branch.recorded old],.next fwd obs⟩,installed,profile,profile,
    by simp,.root rfl,.base (Zcash.Chain.Historical.Selection.stored_total installed)⟩,?_⟩
  have empty := (route_old lane).1
  have strict := Zcash.Chain.Historical.Selection.edge_strict obs.source
  simp only [Image.work,Image.phase,empty]
  exact strict

theorem advanceModern {c : Controller} {x} {ok : Ready (modernScope c x)}
    (prior : Certified m root c.active.image)
    (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
    (st : ModernStep m (modernScope c x) ok.after) :
    Certified m root (extend c.active.image c.generation x.block.source ok) ∧
      c.active.image.work < (extend c.active.image c.generation x.block.source ok).work := by
  obtain ⟨w,contribution,eq⟩ := st.work
  change ok.after.chainWork = c.active.image.phase.view.chainWork + w at eq
  rw [← work_view] at eq
  have score : (extend c.active.image c.generation x.block.source ok).work =
      c.active.image.work + w := eq
  have positive := contribution.positive
  refine ⟨⟨prior.forward,prior.past,prior.deployment,
    st.profile.trans ((profile_view _).symm.trans prior.profile),?_,
    .next prior.suffix ok st.sound,?_⟩,by rw [score]; omega⟩
  · intro _
    obtain ⟨a,admissible,_,alternatives⟩ := route_new lane
    rcases alternatives with ⟨empty,cut,_⟩ | ⟨nonempty,_⟩
    · have activation := admissible.2.1.1
      rw [← cut] at activation
      have domain := st.supported.1
      simp only [modernScope,scope,Image.height,Image.profile,Image.phase,empty,
        RetainedCore.Phase.view] at domain activation
      exact ⟨activation,domain⟩
    · exact prior.cut nonempty
  · rw [score]
    exact .step prior.total contribution

private theorem advanceWith {c : Controller} {x i}
    (historical : Branch.Refines (primitives m) (v.historical c.session))
    (modern : ∀ q ok, v.modern c.session q = .ok ok → ok.batch ⊆ i.batch → ModernStep m q ok.after)
    (prior : Certified m root c.active.image) (step : Issued v c x i) :
    Certified m root i ∧ c.active.image.work < i.work := by
  cases step with
  | historical old lane checked => exact advanceHistorical prior lane (historical _ _ _ checked)
  | modern ok lane _ checked =>
    exact advanceModern (x := x) prior lane (modern _ _ checked (fun _ found => List.mem_append_left _ found))

theorem advance {c : Controller} {x i} (laws : Refines m v) (prior : Certified m root c.active.image)
    (step : Issued v c x i) : Certified m root i ∧ c.active.image.work < i.work :=
  advanceWith (laws.historical c.session) (fun q ok h _ => laws.modern c.session q ok h) prior step

structure RefinesOutside (m : Meaning) (v : Validators Id) : Prop where
  historical : ∀ session, Branch.Refines (primitives m) (v.historical session)
  modern : ∀ session q ok, v.modern session q = .ok ok → ¬ TranscriptBad ok.batch → ModernStep m q ok.after

private theorem Issued.batch_mono {c x i} (step : Issued v c x i) :
    c.active.image.batch ⊆ i.batch := by
  cases step with
  | historical proof lane checked =>
    simp [Image.batch,(route_old lane).1]
  | modern ready lane empty checked =>
    exact fun _ found => List.mem_append_right _ found

theorem Valid.certified_outside {p} (h : Valid v root session p)
    (base : Branch.Certified (primitives m) root) (laws : RefinesOutside m v)
    (safe : ¬ TranscriptBad p.image.batch) : Certified m root p.image := by
  induction h with
  | start => exact Certified.initial base
  | @next prior generation x trace ok checked ih =>
    have step := issued checked
    have before : ¬ TranscriptBad prior.image.batch := by
      rintro ⟨o,found,bad⟩
      exact safe ⟨o,step.batch_mono found,bad⟩
    exact (advanceWith (laws.historical session) (fun q out h sub =>
      laws.modern session q out h (fun ⟨o,present,bad⟩ => safe ⟨o,sub present,bad⟩)) (ih before) step).1

theorem Valid.certified {p} (h : Valid v root session p)
    (base : Branch.Certified (primitives m) root) (laws : Refines m v) : Certified m root p.image := by
  induction h with
  | start => exact Certified.initial base
  | next _ _ success ih => exact (advance laws ih (issued success)).1

/-- The journal and the two checked spines contain exactly the same ordered
original occurrences, not just equal height, hashes, or packet counts. -/
def imageInputs (i : Image) : List Branch.Input :=
  Zcash.Chain.Historical.Selection.originals i.past ++ i.recent.reverse.map RetainedCore.Edge.source

theorem Valid.inputs {p} (h : Valid v root session p) :
    imageInputs p.image = Zcash.Chain.Historical.Selection.originals root ++ (sequence p).map Prod.snd := by
  induction h with
  | start => simp [imageInputs,sequence]
  | @next p g x _ ok checked ih =>
    have one : imageInputs ok.image = imageInputs p.image ++ [x.block.source] := by
      generalize eq : ok.image = after
      have step := issued checked
      rw [eq] at step
      cases step with
      | historical old lane _ =>
        have empty : p.image.recent = [] := (route_old lane).1
        simp [imageInputs,Zcash.Chain.Historical.Selection.originals,Branch.install,historicalParent,empty]
      | modern ready _ _ _ => simp [imageInputs,extend]
    simp only [sequence,install,before,List.reverse_cons,List.map_append,List.map_singleton,one]
    unfold sequence at ih
    rw [ih,List.append_assoc]

end Zcash.Experimental.NU8.Selection
