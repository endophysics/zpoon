module

public import Zcash.Experimental.NU8.Acceptance.Lifecycle.Scope
public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemillaHistory
import all Zcash.Experimental.NU8.Acceptance.Lifecycle.Path

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Lifecycle

open Zcash.Chain.Historical Zcash.Primitives.Historical

private theorem parent_chain {m : Meaning} {image : Selection.Image} {edge : RetainedCore.Edge} {xs}
    (trace : Chain m (embed image.past.state) xs image.phase.view)
    (requests : xs.map Occurrence.request = image.recent.map
      (fun e => scope e.before.view e.issued e.source))
    {n : Nat} (found : image.recent[n]? = some edge) :
    ∃ recent, Chain m (embed image.past.state) recent edge.before.view ∧
      recent.map Occurrence.request = (image.recent.drop (n+1)).map
        (fun e => scope e.before.view e.issued e.source) := by
  have scopeAt : (xs.map Occurrence.request)[n]? = some (scope edge.before.view edge.issued edge.source) := by
    simp only [requests, List.getElem?_map, found, Option.map_some]
  obtain ⟨e,earlier,after,_,parent⟩ := parent_at trace scopeAt
  have tail := congrArg (List.drop (n+1)) requests
  rw [← List.map_drop, ← List.map_drop, ← List.drop_drop, after] at tail
  exact ⟨earlier,parent,tail⟩

/-- The original source and issued scope come from the same edge. -/
theorem parentOf {m pr root image edge} (across : ProtocolSinsemilla.Across m pr root image)
    {n : Nat} (found : image.recent[n]? = some edge) :
    ∃ recent, Parent (ProtocolSinsemilla.meaning m) image.past recent edge.before.view ∧
      recent.map Occurrence.request = (image.recent.drop (n+1)).map
        (fun e => scope e.before.view e.issued e.source) := by
  have active : image.recent ≠ [] := by intro nil; simp [nil] at found
  obtain ⟨_,trace,requests⟩ := across.chain
  obtain ⟨earlier,parent,tail⟩ := parent_chain trace requests found
  exact ⟨earlier,⟨across.fixed,ProtocolSinsemilla.initial_root m,(across.activation active).2.2,parent⟩,tail⟩

/-- The selected observer uses the existing live retained handle contract.
Advancing the generation retires that handle even when exact bytes are reapplied. -/
def handleController (b : Selection.Book) : RetainedCore.Controller :=
  ⟨b.current.active.image.suffix,b.current.generation,b.current.session⟩

theorem currentTipHandle (b : Selection.Book) {edge}
    (found : b.current.active.image.recent.head? = some edge) :
    RetainedCore.applicable (handleController b) edge (RetainedCore.handle (handleController b) edge) = true := by
  apply RetainedCore.applicable_self
  change b.current.active.image.phase = edge.after
  unfold Selection.Image.phase
  cases h : b.current.active.image.recent with
  | nil => simp [h] at found
  | cons first tail => exact congrArg RetainedCore.Edge.after (Option.some.inj (by simpa only [h, List.head?_cons] using found))

theorem retiredHandle {before after : Selection.Book} {edge edge' : RetainedCore.Edge}
    (retired : before.current.generation < after.current.generation) :
    RetainedCore.applicable (handleController after) edge'
      (RetainedCore.handle (handleController before) edge) = false := by
  have ne := Nat.ne_of_lt retired
  simp [RetainedCore.applicable,RetainedCore.handle,handleController,ne]

/-- A direct accepted result gives the structural scope on the independently
checked parent through the same provider/installation theorem. -/
theorem direct {m past recent q b out observeAction observeRedPallas}
    (parent : Parent (ProtocolSinsemilla.meaning m) past recent q.before)
    (providers : ProtocolSinsemilla.Providers m q b)
    (ok : ProtocolSinsemilla.validateM b q observeAction observeRedPallas = .ok out) :
    ProtocolSinsemilla.Installed m q out.after :=
  ProtocolSinsemilla.validateM_installed (parent.chain.fidelity parent.start) providers ok

/-- A reapplication can retain mathematical evidence for an *identical cut*.
It must independently justify eligibility on its target branch. A matching
root, work score, or block height cannot supply that source proof. -/
theorem AnchorCut.transport {m past past' recent recent' pool key old old' suffix suffix'}
    (cut : AnchorCut m past recent pool key old suffix)
    (target : AnchorSource m past' pool key recent' old' suffix')
    (sameOld : old = old') (sameSuffix : suffix = suffix') :
    AnchorCut m past' recent' pool key old' suffix' := by
  subst old'; subst suffix'
  exact ⟨target,cut.tree⟩

/-- A published replacement carries exactly the selected original operation
and the connected cut. No result from a refused or merely checked suffix
can introduce a certificate at an index in the current branch. -/
theorem publishedParent {m pr root} {s : Selection.Book} {key : Selection.Ticket}
    (old : Nat → Branch.Controller → Branch.Candidate → Branch.Backend Id)
    (new : Nat → Scope → Backend Id) (a : ProtocolSinsemilla.Authority m pr root)
    (oldProviders : ∀ session, ProtocolSinsemilla.HistoricalProviders m (old session))
    (newProviders : ∀ session q, ProtocolSinsemilla.Providers m q (new session q))
    (registry : Selection.Registry.Sound (ProtocolSinsemilla.validators old new)
      (Selection.primitives (ProtocolSinsemilla.meaning m)) root s)
    (current : Selection.Valid (ProtocolSinsemilla.validators old new) root s.current.session s.current.active)
    (residual : ∀ u ∈ Selection.eligible s, ProtocolSinsemilla.Residual pr root u.path.image)
    (ok : (Selection.publishM (ProtocolSinsemilla.validators old new) s key).status = .published)
    (fresh : ProtocolSinsemilla.Residual pr root
      (Selection.publishM (ProtocolSinsemilla.validators old new) s key).book.current.active.image) :
    let next := (Selection.publishM (ProtocolSinsemilla.validators old new) s key).book
    (∀ edge edge' : RetainedCore.Edge, RetainedCore.applicable (handleController next) edge'
      (RetainedCore.handle (handleController s) edge) = false) ∧
    ∀ (n : Nat) edge, next.current.active.image.recent[n]? = some edge →
      ∃ recent, Parent (ProtocolSinsemilla.meaning m) next.current.active.image.past recent edge.before.view ∧
        recent.map Occurrence.request = (next.current.active.image.recent.drop (n+1)).map
          (fun e => scope e.before.view e.issued e.source) := by
  obtain ⟨_,_,_,_,_,generation,across,_⟩ := ProtocolSinsemilla.publication old new a oldProviders newProviders
    registry current residual ok fresh
  exact ⟨fun _ _ => retiredHandle generation, fun _ _ hit => parentOf across hit⟩

private theorem issuedAt {v root session path} (valid : Selection.Valid v root session path)
    {edge : RetainedCore.Edge} (member : edge ∈ path.image.recent) :
    v.modern session (scope edge.before.view edge.issued edge.source) = .ok edge.checked := by
  induction valid with
  | start => simp at member
  | next prior result checked ih =>
    change edge ∈ result.image.recent at member
    have issued := Selection.issued checked
    generalize result.image = image at issued member
    cases issued with
    | historical => simp at member
    | modern _ _ _ success =>
      rcases List.mem_cons.mp member with rfl | earlier
      · exact success
      · exact ih earlier

/-- Select the actual installed child, including non-tip positions in the
published suffix. The successful validator call comes from the issued edge of
the new live path, not the contender's earlier ticket or a separate replay. -/
theorem publishedInstalled {m pr root} {s : Selection.Book} {key : Selection.Ticket}
    (old : Nat → Branch.Controller → Branch.Candidate → Branch.Backend Id)
    (new : Nat → Scope → Backend Id) (a : ProtocolSinsemilla.Authority m pr root)
    (oldProviders : ∀ session, ProtocolSinsemilla.HistoricalProviders m (old session))
    (newProviders : ∀ session q, ProtocolSinsemilla.Providers m q (new session q))
    (registry : Selection.Registry.Sound (ProtocolSinsemilla.validators old new)
      (Selection.primitives (ProtocolSinsemilla.meaning m)) root s)
    (current : Selection.Valid (ProtocolSinsemilla.validators old new) root s.current.session s.current.active)
    (residual : ∀ u ∈ Selection.eligible s, ProtocolSinsemilla.Residual pr root u.path.image)
    (ok : (Selection.publishM (ProtocolSinsemilla.validators old new) s key).status = .published)
    (fresh : ProtocolSinsemilla.Residual pr root
      (Selection.publishM (ProtocolSinsemilla.validators old new) s key).book.current.active.image) :
    let next := (Selection.publishM (ProtocolSinsemilla.validators old new) s key).book
    ∀ (n : Nat) edge, next.current.active.image.recent[n]? = some edge →
      ProtocolSinsemilla.Installed m (scope edge.before.view edge.issued edge.source) edge.checked.after ∧
      ∃ recent, Parent (ProtocolSinsemilla.meaning m) next.current.active.image.past recent edge.before.view ∧
        recent.map Occurrence.request = (next.current.active.image.recent.drop (n+1)).map
          (fun e => scope e.before.view e.issued e.source) := by
  let laws : Selection.Refines (ProtocolSinsemilla.meaning m) (ProtocolSinsemilla.validators old new) :=
    ⟨fun session => (oldProviders session).refines,
      fun session q _ h => Selection.staged_step (newProviders session q).faithful h⟩
  obtain ⟨_,_,_,_,valid,_⟩ := Selection.publication registry laws current ok
  intro next n edge hit
  obtain ⟨recent,parent,tail⟩ := (publishedParent old new a oldProviders newProviders
    registry current residual ok fresh).2 n edge hit
  have ran := issuedAt valid (List.mem_of_getElem? hit)
  exact ⟨ProtocolSinsemilla.validateM_installed (parent.chain.fidelity parent.start)
    (newProviders next.current.session _) ran, recent, parent, tail⟩

end Zcash.Experimental.NU8.Acceptance.Lifecycle
