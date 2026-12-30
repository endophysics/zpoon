module

public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.SpendState
public import Zcash.Experimental.NU8.Selection.Proofs
public import Zcash.Chain.Historical.SaplingLocalRetained

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingLifecycle

open Zcash.Chain.Historical Zcash.Primitives.Historical Zcash.Validation.Historical

def issuedScope (edge : RetainedCore.Edge) : Scope :=
  scope edge.before.view edge.issued edge.source

/-- Read the scope and the installed child together. Just equating lists of
requests would not identify the accepted child at a non-tip position. -/
private theorem pairedHistory {m past tip} (start : Fidelity m (embed past.state))
    (active : Active m past tip) :
    ∃ xs, SuffixChain m (embed past.state) xs tip.state.view ∧
      xs.map (fun x => (x.request,x.child)) = tip.records.map (fun e => (issuedScope e,e.checked.after)) := by
  induction active with
  | root atStart =>
    unfold Root at atStart
    subst_vars
    exact ⟨[],.origin,rfl⟩
  | next _ _ sound ih =>
    obtain ⟨xs,trace,order⟩ := ih
    obtain ⟨_,_,_,_,_,_,_,step⟩ := sound (trace.project.fidelity start)
    exact ⟨_,.next trace step,congrArg (_ :: ·) order⟩

/-- Reopen one exact retained edge. Its state maps, only the history before
its block, and every original witness of its verification can all be used
without re-running the validator. A live handle is not manufactured. -/
structure RetainedEdge (m : Meaning) (past : Branch.Path) (records : List RetainedCore.Edge)
    (n : Nat) (edge : RetainedCore.Edge) : Prop where
  selected : records[n]? = some edge
  accepted : ∃ earlier, Parent m past earlier (issuedScope edge).before ∧
    earlier.map (fun x => (x.request,x.child)) = (records.drop (n+1)).map (fun e => (issuedScope e,e.checked.after)) ∧
    Source (ProtocolPedersen.meaning m) (issuedScope edge) edge.checked.after

theorem retainedEdge {m past tip n edge}
    (fixed : HistoricalPrefix m (Branch.occurrences past) past.state)
    (initial : SaplingTreeValidation.InitialRootAgreement Zcash.Primitives.Pedersen.Protocol.tree past.state.profile)
    (start : Fidelity (ProtocolPedersen.meaning m) (embed past.state))
    (active : Active (ProtocolPedersen.meaning m) past tip) (hit : tip.records[n]? = some edge) :
    RetainedEdge m past tip.records n edge := by
  obtain ⟨xs,trace,pairs⟩ := pairedHistory start active
  have atPair : (xs.map (fun x => (x.request,x.child)))[n]? = some (issuedScope edge,edge.checked.after) := by
    rw [pairs,List.getElem?_map,hit,Option.map_some]
  rw [List.getElem?_map] at atPair
  cases found : xs[n]? with
  | none => simp [found] at atPair
  | some e =>
    have eq : (e.request,e.child) = (issuedScope edge,edge.checked.after) := by simpa [found] using atPair
    obtain ⟨qEq,sEq⟩ := Prod.mk.inj eq
    obtain ⟨within,read⟩ := List.getElem?_eq_some_iff.mp found
    have drop : xs.drop n = e :: xs.drop (n+1) := by rw [List.drop_eq_getElem_cons within,read]
    obtain ⟨prior,build,c,w,r,a,trees,mmr,step,_⟩ := SuffixChain.edge trace n drop
    have tail := congrArg (List.drop (n+1)) pairs
    rw [← List.map_drop,← List.map_drop] at tail
    exact ⟨hit,_,qEq ▸ (show Parent m past _ e.request.before from ⟨fixed,initial,start,prior⟩),tail,
      qEq ▸ sEq ▸ (show Source (ProtocolPedersen.meaning m) e.request e.child from ⟨_,_,_,_,_,_,_,step⟩)⟩

/-- Select an edge of the same accepted image whose historical records were
interpreted by the fixed protocol Pedersen implementation. -/
theorem acrossEdge {m pr root image n edge}
    (across : ProtocolPedersen.Across m pr root image)
    (profile : ConcretePedersen.checkProfile root.state.profile = true)
    (hit : image.recent[n]? = some edge) : RetainedEdge m image.past image.recent n edge := by
  have active : image.recent ≠ [] := by intro nil; simp [nil] at hit
  have base : ConcretePedersen.checkProfile image.past.state.profile = true := across.certified.deployment ▸ profile
  exact retainedEdge (m := m) (.native across.certified.past.sapling) ((ConcretePedersen.profile_iff _).mp base)
    (across.activation active).2.2 across.certified.suffix hit

/-- At a local activation cut the same indexed modern trace is reopened
using the checked historical path, without requiring native certification
of those historical Sapling authorization jobs. -/
theorem retainedLocalEdge {m past tip n edge localKeys}
    (historical : Branch.RetainedLocal (Selection.primitives (ProtocolPedersen.meaning m)) localKeys past)
    (initial : SaplingTreeValidation.InitialRootAgreement Zcash.Primitives.Pedersen.Protocol.tree past.state.profile)
    (start : Fidelity (ProtocolPedersen.meaning m) (embed past.state))
    (active : Active (ProtocolPedersen.meaning m) past tip) (hit : tip.records[n]? = some edge) :
    RetainedEdge m past tip.records n edge :=
  retainedEdge (.localOnly historical.sapling) initial start active hit

/-- The selected replacement is the actual atomic switch, including the
rechecked original suffix; a refused switch retains its old mathematical
history, while a live old-generation handle is always retired. -/
theorem replacementEdge {m past c hs inputs n edge} {check : RetainedCore.Checker Id}
    (fixed : Branch.BranchHistory m.sha Zcash.Primitives.Blake2b256.Model.hash m.sinsemilla
      Zcash.Primitives.Pedersen.Protocol.tree past)
    (initial : SaplingTreeValidation.InitialRootAgreement Zcash.Primitives.Pedersen.Protocol.tree past.state.profile)
    (start : Fidelity (ProtocolPedersen.meaning m) (embed past.state))
    (active : Active (ProtocolPedersen.meaning m) past c.active)
    (sound : ∀ q out, check q = .ok out → Preserves (ProtocolPedersen.meaning m) q out.after)
    (hit : (RetainedCore.switchM check c hs inputs).published.active.records[n]? = some edge) :
    RetainedEdge m past (RetainedCore.switchM check c hs inputs).published.active.records n edge ∧
    (∀ e e', RetainedCore.applicable (RetainedCore.switchM check c hs inputs).published e'
      (RetainedCore.handle c e) = false) ∧
    ((RetainedCore.switchM check c hs inputs).failure ≠ none →
      (RetainedCore.switchM check c hs inputs).published.active = c.active) := by
  have switched : Active (ProtocolPedersen.meaning m) past (RetainedCore.switchM check c hs inputs).published.active :=
    RetainedCore.switch_history (check := check) sound active
  have newGeneration := RetainedCore.switch_fresh check c hs inputs
  exact ⟨retainedEdge (.native fixed.sapling) initial start switched hit,
    fun _ _ => by simp [RetainedCore.applicable,RetainedCore.handle,Nat.ne_of_lt newGeneration],
    RetainedCore.atomic_failure (check := check)⟩

/-- The selected staging route uses the existing profile and local Sapling
tree checks. Other proof, signature and recovery boundaries are unchanged. -/
def staged (old : Nat → Branch.Checker Id) (new : Nat → Scope → Backend Id) : Selection.Validators Id :=
  ⟨old,fun session q => ProtocolPedersen.validateM (new session q) q⟩

theorem stagedRefines {m : Meaning} {old : Nat → Branch.Checker Id} {new : Nat → Scope → Backend Id}
    (historical : ∀ session, Branch.Refines (Selection.primitives (ProtocolPedersen.meaning m)) (old session))
    (modern : ∀ session q, ProtocolPedersen.Providers m q (new session q)) :
    Selection.Refines (ProtocolPedersen.meaning m) (staged old new) := by
  refine ⟨historical,?_⟩
  intro session q ready ok
  obtain ⟨_,ran⟩ := ProtocolPedersen.checked ok
  exact Selection.staged_step ((modern session q).realizes _) ran

/-- Greatest-work publication selects only installed occurrences of the
fresh live branch. The historical comparison truth comes from the fixed
profile and checked ancestry, not an external Sapling compression callback. -/
theorem publishedEdges {m pr root v s key}
    (authority : ProtocolPedersen.HistoricalAuthority m pr root)
    (laws : Selection.Refines (ProtocolPedersen.meaning m) v)
    (registry : Selection.Registry.Sound v (Selection.primitives (ProtocolPedersen.meaning m)) root s)
    (current : Selection.Valid v root s.current.session s.current.active)
    (ok : (Selection.publishM v s key).status = .published)
    (fresh : ProtocolPedersen.HistoricalResidual pr root (Selection.publishM v s key).book.current.active.image) :
    let next := (Selection.publishM v s key).book
    ∃ winner, Selection.Greatest (Selection.roster s) winner ∧ key = Selection.ticket s winner ∧
      Selection.Matches next.current.active winner.path ∧
      s.current.generation < next.current.generation ∧
      ∀ n edge, next.current.active.image.recent[n]? = some edge →
        RetainedEdge m next.current.active.image.past next.current.active.image.recent n edge := by
  obtain ⟨winner,_,ticket,greatest,valid,matched,_,_,generation,_⟩ := Selection.publication registry laws current ok
  have across := ProtocolPedersen.across (valid.certified authority.execution laws) authority fresh
  exact ⟨winner,greatest,ticket,matched,generation,fun _ _ hit => acrossEdge across authority.profile hit⟩

end Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
