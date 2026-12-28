module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8RedJubjubPublication
public import Zcash.Runtime.NU8ScriptInstalled
public import Zcash.Runtime.NU8ScriptInstalledHistorical
public import Zcash.Runtime.NU8RedJubjubPublication
public import Zcash.Experimental.NU8.Selection.Registry
public import Zcash.Experimental.NU8.Selection.Work

public section

namespace Zcash.Runtime.NU8ScriptInstalled

open Zcash.Experimental.NU8 Acceptance Selection
open Zcash.Experimental.NU8.Authorization.ScriptLocal
open Zcash.Experimental.NU8.Acceptance.ScriptLocal
open Zcash.Chain.Historical
open NU8RedJubjub (productionAttempt productionValidators)

/-- The witness-carrying form of `Replayed`. Keeping the returned data in
Type lets a consumer state its laws for this replay's witnesses only. -/
inductive CheckedReplay {C X : Type} {ReadyAt : C → X → Type}
    (install : {c : C} → {x : X} → ReadyAt c x → C)
    (witness : ∀ c x, ReadyAt c x → Type) : C → List X → C → Type
  | nil : CheckedReplay install witness c [] c
  | cons {c x xs child} (checked : ReadyAt c x) : witness c x checked →
      CheckedReplay install witness (install checked) xs child → CheckedReplay install witness c (x :: xs) child

namespace CheckedReplay

private theorem of_replayed {C X : Type} {ReadyAt : C → X → Type}
    {install : {c : C} → {x : X} → ReadyAt c x → C} {p : ∀ c x, ReadyAt c x → Prop}
    {witness : ∀ c x, ReadyAt c x → Type} {c xs child}
    (h : Replayed install p c xs child)
    (read : ∀ c x r, p c x r → Nonempty (witness c x r)) :
    Nonempty (CheckedReplay install witness c xs child) := by
  induction h with
  | nil => exact ⟨.nil⟩
  | cons ready effect _ ih =>
    obtain ⟨entered⟩ := read _ _ _ effect
    obtain ⟨rest⟩ := ih
    exact ⟨.cons ready entered rest⟩

/-- A property of each stored witness, not of all possible witnesses for the
same parent, source and child. -/
@[expose] def Along {C X : Type} {ReadyAt : C → X → Type}
    {install : {c : C} → {x : X} → ReadyAt c x → C} {witness : ∀ c x, ReadyAt c x → Type}
    (P : ∀ c x r, witness c x r → Prop) {c xs child} : CheckedReplay install witness c xs child → Prop
  | .nil => True
  | .cons ready entered rest => P _ _ ready entered ∧ Along P rest

theorem consequence {C X : Type} {ReadyAt : C → X → Type}
    {install : {c : C} → {x : X} → ReadyAt c x → C} {witness : ∀ c x, ReadyAt c x → Type}
    {P : ∀ c x r, witness c x r → Prop} {Q : ∀ c x, ReadyAt c x → Prop} {c xs child}
    (replayed : CheckedReplay install witness c xs child) (laws : replayed.Along P)
    (rule : ∀ c x r entered, P c x r entered → Q c x r) : Replayed install Q c xs child := by
  induction replayed with
  | nil => exact .nil
  | cons ready entered _ ih =>
    exact .cons ready (rule _ _ _ entered laws.1) (ih laws.2)

end CheckedReplay

/-- Read modern edges of an explicit replacement, in the order actually
checked against their evolving private parents. This does not start a new
simulation or infer the result from a supplied path. -/
theorem retained_checked {mode p session traces c keys xs out}
    (production : Production p) (profile : p.scripts.legacy.script = mode.profile)
    (ran : Returned (Retained.switchM (productionAttempt p session traces) c keys xs) out)
    (success : out.failure = none) :
    ∃ base next, Retained.rewind c keys = .ok base ∧
      Nonempty (CheckedReplay (@RetainedCore.install)
        (fun c x ok => Checked mode p session traces (scope c.active.state.view c.generation x) ok)
        ⟨base,c.generation,c.session⟩ xs next) ∧
      out.published = (if xs.isEmpty then RetainedCore.retire next else next) ∧ out.progress = xs.length := by
  obtain ⟨s,t,ran⟩ := ran
  unfold Retained.switchM RetainedCore.switchM Zcash.Chain.Retained.switchM at ran
  cases cut : Retained.rewind c keys with
  | error e =>
    unfold Retained.rewind at cut
    simp only [cut] at ran
    cases ran; cases success
  | ok base =>
    have cut' := cut
    unfold Retained.rewind at cut'
    simp only [cut'] at ran
    obtain ⟨result,u,rebuilt,ret⟩ := returned_bind ran
    cases result with
    | error e => cases ret; cases success
    | ok next =>
      have steps := rebuildIO (show RetainedCore.rebuildM (productionAttempt p session traces)
        ⟨base,c.generation,c.session⟩ 0 xs s = .ok (.ok next) u from rebuilt)
      cases ret
      exact ⟨base,next,rfl,CheckedReplay.of_replayed steps (fun _ _ _ entered => attempt_checked production profile entered),
        by cases xs <;> rfl,rfl⟩

private theorem modern_checked {mode old p traces memo book budget session q ok}
    (production : Production p) (profile : p.scripts.legacy.script = mode.profile)
    (ran : Returned ((productionValidators old p traces memo book budget).modern session q) (.ok ok)) :
    Nonempty (Checked mode p session traces q ok) := by
  obtain ⟨s,t,ran⟩ := ran
  unfold productionValidators NU8Selection.validators at ran
  dsimp only at ran
  by_cases cap : q.input.job ≥ book.current.generation + budget
  · simp only [cap,↓reduceIte] at ran; cases ran
  · simp only [cap,↓reduceIte] at ran
    have entered := NU8RedJubjub.default_tree ran
    exact attempt_checked (p := {p with sapling := p.sapling}) (session := session) (traces := traces)
      production profile entered

/-- Preactivation and NU8 have separate owners. For a modern edge the
observed validation and selected readback are attached to precisely the
`Ready` from which the selector installs its child. -/
inductive PublishedEdge (mode : Mode) (p : NU8Acceptance.Providers) (v : Validators IO)
    (traces : IO.Ref (Array Lean.Json)) (c : Controller) (x : Selection.Request) : Image → Type
  | historical (ok : Branch.Checked (historicalParent c) x.block)
      (lane : route c.active.image = .ok .historical)
      (observed : Returned (v.historical c.session (historicalParent c) x.block) (.ok ok)) :
      PublishedEdge mode p v traces c x ⟨(Branch.install ok).active,[]⟩
  | modern (ok : Ready (modernScope c x))
      (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true)
      (observed : Returned (v.modern c.session (modernScope c x)) (.ok ok))
      (checked : Checked mode p c.session traces (modernScope c x) ok) :
      PublishedEdge mode p v traces c x (extend c.active.image c.generation x.block.source ok)

/-- The selected replacement is replayed through the real production checkers
before the single publication barrier. Prefix certificates, where needed,
remain independent; success gives no new claim about a retained prefix's IO. -/
theorem publication_checked {mode old p traces memo book budget key out}
    (production : Production p) (profile : p.scripts.legacy.script = mode.profile)
    (ran : Returned (publishM (productionValidators old p traces memo book budget) book key) out)
    (success : out.status = .published) :
    ∃ tip base next, winner book = some tip ∧ key = ticket book tip ∧
      rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base ∧
      Nonempty (CheckedReplay (@install) (fun c x ok =>
        PublishedEdge mode p (productionValidators old p traces memo book budget) traces c x ok.image)
        ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) next) ∧
      out.book.current = (if (replacement book.current.active tip.path).isEmpty then retire next else next) ∧
      Matches out.book.current.active tip.path ∧ out.progress = (replacement book.current.active tip.path).length := by
  obtain ⟨_,_,executed⟩ := ran
  obtain ⟨tip,base,next,winning,owner,cut,replayed,installed,whole,count⟩ := publishIO executed success
  have selected : winner book = some tip := by
    unfold nominate at winning
    split at winning
    · split at winning <;> cases winning
    · rename_i candidate eq
      split at winning <;> cases winning
      exact eq
  refine ⟨tip,base,next,selected,owner,cut,CheckedReplay.of_replayed replayed ?_,installed,whole,count⟩
  intro c x ok edge
  generalize ok.image = reached at edge ⊢
  cases edge with
  | historical h lane observed => exact ⟨.historical h lane observed⟩
  | modern h lane empty observed =>
    obtain ⟨checked⟩ := modern_checked production profile observed
    exact ⟨.modern h lane empty observed checked⟩

/-- Stored work is not a trusted number. A source certification of the
eligible registry promotes the actual nominated winner to greatest work. -/
theorem greatest_of_checked_winner {mode m root book tip}
    (registry : ∀ t ∈ eligible book, Certified (meaning mode m) root t.path.image)
    (selected : winner book = some tip) : Greatest (roster book) tip := by
  have best := Zcash.Chain.Historical.Selection.choose_best
    (work := score) (rank := Tip.rank) (xs := eligible book) selected
  obtain ⟨known,allowed⟩ := Registry.eligible_iff.mp best.1
  refine ⟨known,allowed,score tip,(registry tip best.1).total,?_⟩
  intro u member permit w total
  have candidate := Registry.eligible_iff.mpr ⟨member,permit⟩
  have same := SourceTotal.unique total (registry u candidate).total
  rw [same]
  exact best.2 u candidate

/-- Recover a supplied replacement index, not just membership of equal
bytes. The returned constructor records both the entering parent and the
private checked image installed at this index. -/
theorem replayed_at {mode p v traces first xs next x} {n : Nat}
    {P : ∀ c x (ok : Selection.Checked c x), PublishedEdge mode p v traces c x ok.image → Prop}
    (replayed : CheckedReplay (@install) (fun c x ok => PublishedEdge mode p v traces c x ok.image) first xs next)
    (found : xs[n]? = some x) (laws : replayed.Along P) :
    ∃ (c : Controller) (ok : Selection.Checked c x) (edge : PublishedEdge mode p v traces c x ok.image),
      c.session = first.session ∧ c.generation = first.generation + n ∧ P c x ok edge := by
  induction replayed generalizing n with
  | nil => simp at found
  | @cons c y ys child ok entered rest ih =>
    cases n with
    | zero =>
      simp at found; subst x
      exact ⟨c,ok,entered,rfl,by simp,laws.1⟩
    | succ n =>
      obtain ⟨parent,checked,source,session,generation,law⟩ := ih found laws.2
      exact ⟨parent,checked,source,session,by simpa [install,Nat.add_assoc,Nat.add_comm 1 n] using generation,law⟩

@[expose] def PublishedEdge.Parent {mode p v traces c x image}
    (edge : PublishedEdge mode p v traces c x image) (m : Meaning) : Prop :=
  match edge with
  | .historical .. => True
  | .modern .. => Fidelity (meaning mode m) (modernScope c x).before

@[expose] def PublishedEdge.Residual {mode p v traces c x image}
    (edge : PublishedEdge mode p v traces c x image) (m : Meaning) : Prop :=
  match edge with
  | .historical .. => True
  | .modern _ _ _ _ h => OtherLaws m h

/-- A modern edge selected by `replayed_at` yields the conventional indexed
transition for the *actual* published child. The `OtherLaws` do not assume any
meaning for the reached Script hashes or ECDSA answers. -/
theorem PublishedEdge.installed_combined {m p v traces c x image child}
    (edge : PublishedEdge .combined p v traces c x image) (phase : image.phase = .modern child)
    (prior : Fidelity (meaning .combined m) (modernScope c x).before)
    (other : edge.Residual m) :
    ∃ (ok : Ready (modernScope c x)) (h : Checked .combined p c.session traces (modernScope c x) ok),
      image = extend c.active.image c.generation x.block.source ok ∧
      Transition (meaning .combined m) (modernScope c x) child p.scripts.pq.identity
        h.candidate h.work h.answers h.auth h.trees h.mmr := by
  cases edge with
  | historical ok _ _ => cases phase
  | modern ok _ _ _ h =>
    have same : ok.after = child := RetainedCore.Phase.modern.inj phase
    exact ⟨ok,h,rfl,same ▸ h.installed_combined prior other⟩

/-- Local Script meaning across the *fresh* mixed replacement, not a claim
that already-retained preactivation edges were rerun. The historical branch
keeps its existing interpretation and the modern branch carries its precise
installed state and both modern Script transcript families. -/
inductive CombinedEdge (m : Meaning) (p : NU8Acceptance.Providers)
    (traces : IO.Ref (Array Lean.Json)) (c : Controller) (x : Selection.Request) : Image → Prop
  | historical (ok : Branch.Checked (historicalParent c) x.block)
      (truth : Zcash.Validation.Historical.ScriptExecution.Truthful
        Zcash.Validation.Historical.ScriptLocal.primitives ok.result.receipts) :
      CombinedEdge m p traces c x ⟨(Branch.install ok).active,[]⟩
  | modern (ok : Ready (modernScope c x)) (h : Checked .combined p c.session traces (modernScope c x) ok)
      (step : Transition (meaning .combined m) (modernScope c x) ok.after p.scripts.pq.identity
        h.candidate h.work h.answers h.auth h.trees h.mmr) :
      CombinedEdge m p traces c x (extend c.active.image c.generation x.block.source ok)

private theorem PublishedEdge.combined {m old p traces memo book budget c x image}
    (edge : PublishedEdge .combined p (productionValidators old p traces memo book budget) traces c x image)
    (historical : old.script = Zcash.Validation.Historical.ScriptLocal.combined)
    (parent : edge.Parent m) (other : edge.Residual m) : CombinedEdge m p traces c x image := by
  cases edge with
  | historical checked _ ran => exact .historical checked (historical_publication_truth historical ran)
  | modern checked _ _ _ h => exact .modern checked h (h.installed_combined parent other)

/-- Compose the two operations owners on the actual ordered IO replay.
Parent and non-Script meanings remain required only on the entered edge. -/
theorem replay_combined_meaning {m old p traces memo book budget first xs next}
    (replayed : CheckedReplay (@install) (fun c x ok => PublishedEdge .combined p
      (productionValidators old p traces memo book budget) traces c x ok.image) first xs next)
    (historical : old.script = Zcash.Validation.Historical.ScriptLocal.combined)
    (parent : replayed.Along (fun _ _ _ edge => edge.Parent m))
    (other : replayed.Along (fun _ _ _ edge => edge.Residual m)) :
    Replayed (@install) (fun c x ok => CombinedEdge m p traces c x ok.image) first xs next := by
  induction replayed with
  | nil => exact .nil
  | cons ok edge _ ih =>
    exact .cons ok (edge.combined historical parent.1 other.1) (ih parent.2 other.2)

end Zcash.Runtime.NU8ScriptInstalled
