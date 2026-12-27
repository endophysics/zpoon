module

public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Meaning
public import Zcash.Experimental.NU8.Selection.Proofs
import all Zcash.Experimental.NU8.Acceptance.RedJubjub.Check

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.RedJubjub
open Zcash.Validation.Historical
open Zcash.Transaction.V7.Shielded.Laws (bind_ok map_ok pure_ok)

/-- The non-staged gate uses the same resolved plan and same individual
signature computation as the canonical collector. -/
def validate (m : Meaning) (build : Authorization.PQ.Build) (q : Scope) (header : Header.Reply)
    (r : Answers) : Except Failure (Ready q) :=
  validateGuarded (fun p => (inspect p r.shielded).result) m.sha m.pedersen m.sinsemilla build q header r

theorem collect_iff {native : Economics.Candidate → MixedShielded.Plan → Id (Except Failure Answers)}
    {c plan a} (log : List Observation → Id Unit) :
    collect log native c plan = .ok a ↔ native c plan = .ok a ∧ (inspect plan a.shielded).result = .ok () := by
  cases hn : native c plan with
  | error e => simp [collect,hn,bind,pure]
  | ok r =>
    cases hr : (inspect plan r.shielded).result with
    | error e =>
      simp only [collect,hn,bind,pure,hr,Except.map,reduceCtorEq,false_iff]
      rintro ⟨eq,h⟩
      cases Except.ok.inj eq
      cases h.symm.trans hr
    | ok u =>
      cases u
      simp only [collect,hn,bind,pure,hr,Except.map]
      exact ⟨fun h => ⟨h,Except.ok.inj h ▸ hr⟩,And.left⟩

structure Providers (m : Meaning) (q : Scope) (b : Backend Id) : Prop where
  hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job b.send)
  header : ∀ request owner, b.header request = Header.Reply.result owner true → m.equihash owner
  observations : ∀ c plan r, b.collect c plan = .ok r → Residual m b.build plan r
  sapling : SaplingTreeStaged.Truthful m.pedersen b.sapling
  action : NoteTreeStaged.Truthful m.sinsemilla b.action

theorem Providers.faithful {m q b} (h : Providers m q b) : Faithful (meaning m) q (withConcrete b) := by
  refine ⟨h.hashes,h.header,?_,h.sapling,h.action⟩
  intro c plan a ran
  obtain ⟨native,passed⟩ := (collect_iff (native := b.collect) (fun _ => ())).mp ran
  exact (h.observations c plan a native).checked passed

/-- The complete child and ledger effects are those of this exact transition;
there is no independently supplied signature plan, resolver, or child. -/
def Installed (m : Meaning) (q : Scope) (s : State) : Prop :=
  ∃ build c w r a trees mmr, Transition (meaning m) q s build c w r a trees mmr ∧
    Economics.PreparedFrom m.sha q c ∧ MixedShielded.prepare c.prepared = .ok w.plan ∧
    (inspect w.plan r.shielded).result = .ok () ∧ Residual m build w.plan r

theorem Installed.source {m q s} (h : Installed m q s) : Source (meaning m) q s := by
  obtain ⟨build,c,w,r,a,trees,mmr,transition,_⟩ := h
  exact ⟨build,c,w,r,a,trees,mmr,transition⟩

private theorem install {m : Meaning} {q : Scope} {header r build out c} {w : Work} {a trees mmr}
    (prior : Fidelity (meaning m) q.before)
    (honest : ∀ owner, header = Header.Reply.result owner true → m.equihash owner)
    (obs : Residual m build w.plan r) (passed : (inspect w.plan r.shielded).result = .ok ())
    (ran : Execution m.sha m.pedersen m.sinsemilla build q header r out c w a trees mmr) :
    Installed m q out.after := by
  have checked := ran.checked
  simp only [beginChecks,beginWithHeader,bind_ok,map_ok,pure_ok] at checked
  obtain ⟨_,_,_,_,_,planned,rfl⟩ := checked
  exact ⟨build,c,_,r,a,trees,mmr,Execution.sound (m := meaning m) ran prior honest
    (obs.checked passed),ran.prepared,planned,passed,obs⟩

theorem validate_installed {m : Meaning} {q : Scope} {header r build out}
    (prior : Fidelity (meaning m) q.before)
    (honest : ∀ owner, header = Header.Reply.result owner true → m.equihash owner)
    (obs : ∀ c w, Economics.PreparedFrom m.sha q c → beginChecks q c header = .ok w → Residual m build w.plan r)
    (ok : validate m build q header r = .ok out) : Installed m q out.after := by
  unfold validate at ok
  obtain ⟨c,w,_,_,_,passed,ran⟩ := validateGuarded_steps ok
  exact install prior honest (obs c w ran.prepared ran.checked) passed ran

theorem validateM_installed {m : Meaning} {q : Scope} {native : Backend Id} {out}
    (prior : Fidelity (meaning m) q.before) (providers : Providers m q native)
    (ok : validateM (withConcrete native) q = .ok out) : Installed m q out.after := by
  obtain ⟨c,w,_,_,_,r,collected,ran⟩ := validateM_steps (b := withConcrete native)
    providers.hashes providers.sapling providers.action ok
  obtain ⟨original,passed⟩ := (collect_iff (native := native.collect) (fun _ => ())).mp collected
  exact install prior (providers.header _) (providers.observations c w.plan r original) passed ran

theorem Installed.recorded {m q child} (h : Installed m q child) :
    Recorded m.sha Zcash.Primitives.Blake2b256.Model.hash q.before q.stop q.input.cursor child :=
  h.source.recorded

open Zcash.Chain.Historical Zcash.Primitives.Historical

theorem switch_history {m path pr} {c : Retained.Controller} {keys blocks} {b : Scope → Backend Id}
    (providers : ∀ q, Providers m q (b q)) (origin : Origin (meaning m) pr path)
    (active : Active (meaning m) path c.active) :
    let tip := (Retained.switchM (m := Id) (fun q => validateM (withConcrete (b q)) q)
      c keys blocks).published.active
    ∃ xs, Chain (meaning m) (embed path.state) xs tip.state.view ∧
      xs.map Occurrence.request = tip.records.map (fun edge => scope edge.before.view edge.issued edge.source) :=
  accept_history origin (switch_active (b := fun q => withConcrete (b q)) (fun q =>
    (providers q).faithful) active)

/-- Publication changes neither the selector's comparison nor the historical
prefix assumptions. Only the staged modern shielded meaning is refined. -/
theorem publication {m : Meaning} {pr : HistoricalPrimitives} {root : Branch.Path}
    {s : Selection.Book} {key : Selection.Ticket}
    (old : Nat → Branch.Controller → Branch.Candidate → Branch.Backend Id)
    (new : Nat → Scope → Backend Id) (a : Selection.Authority (meaning m) pr root)
    (hist : ∀ session, Branch.Refines (Selection.primitives (meaning m))
      ((Selection.staged old new).historical session))
    (providers : ∀ session q, Providers m q (new session q))
    (registry : Selection.Registry.Sound (Selection.staged old fun s q => withConcrete (new s q))
      (Selection.primitives (meaning m)) root s)
    (current : Selection.Valid (Selection.staged old fun s q => withConcrete (new s q))
      root s.current.session s.current.active)
    (residual : ∀ u ∈ Selection.eligible s, Selection.Residual pr root u.path.image)
    (ok : (Selection.publishM (Selection.staged old fun s q => withConcrete (new s q)) s key).status = .published)
    (fresh : Selection.Residual pr root (Selection.publishM (Selection.staged old fun s q =>
      withConcrete (new s q)) s key).book.current.active.image) :
    let next := (Selection.publishM (Selection.staged old fun s q => withConcrete (new s q)) s key).book
    ∃ u, Selection.Greatest (Selection.roster s) u ∧ key = Selection.ticket s u ∧
      Selection.Matches next.current.active u.path ∧
      Selection.imageInputs next.current.active.image = Selection.imageInputs u.path.image ∧
      Selection.Provenance (meaning m) pr root next.current.active.image ∧
      ∀ contender ∈ Selection.eligible s, Selection.Provenance (meaning m) pr root contender.path.image :=
  Selection.checked_publication old (fun s q => withConcrete (new s q)) a hist
    (fun s q => (providers s q).faithful) registry current residual ok fresh

end Zcash.Experimental.NU8.Acceptance.RedJubjub
