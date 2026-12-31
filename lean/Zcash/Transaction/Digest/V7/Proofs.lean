module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V7.Exec
public import Zcash.Transaction.Digest.V7.ReconstructionProofs
public import Zcash.Transaction.Digest.V7.SpentProofs

@[expose] public section

namespace Zcash.Transaction.Digest.V7
open Zcash.Primitives.Blake2b256 Zcash.Transaction.V7.Shielded.Laws

/-- Independent eligibility, indexed by the very occurrence and both complete
spent lists retained by this call. No received leaf, root or site list. -/
def Requested (view : Joined) (occurrence : Nat) : Operation → Work → Prop
  | .roots, work => work = none
  | .sign coins selection, work =>
      ∃ rows, Eligible view occurrence coins selection rows ∧ work = some (coins, rows)

theorem resolve_iff (view occurrence op work) :
    resolve view occurrence op = .ok work ↔ Requested view occurrence op work := by
  cases op with
  | roots => simp [resolve, Requested, eq_comm]
  | sign coins selection =>
    cases h : select view occurrence coins selection <;>
      simp [resolve, Requested, ← select_iff, h, Except.map, eq_comm]

/-- Canonical plan used only to state the required budget and exact trace.
The executable builder does not import these source equations. -/
def Meaning.plan (f : Fields) (work : Work) : Plan :=
  ⟨identityTree f.effects, authTree f.effects.header.branch f.auths,
    work.map fun w => signing w.1 w.2⟩

theorem Build.to_source (f work) : Build.plan f work = Meaning.plan f work := by
  have t := Build.plan_fields f work
  unfold Meaning.plan
  rw [← t.txid, ← t.auth, ← t.signatures]

structure Ready (q : Query) (v : Joined) (work : Work) : Prop where
  original : Source q.cursor v
  capacity : Allowed q.budget v
  branch : Agrees q.branch v.envelope.header.branch
  requested : Requested v q.scope.occurrence q.operation work
  messages : Fits (Meaning.plan (fields v) work) (q.messageBudget (Meaning.plan (fields v) work))

structure Computation (hash : Interpretation) (q : Query) (out : Computed) : Prop where
  query : out.query = q
  ready : Ready q out.view out.work
  messages : Digests hash (fields out.view) out.work out.result
  observed : out.result = purePlan hash q.scope (Meaning.plan (fields out.view) out.work)

/-- Association alone does not establish a provider's mathematical meaning. -/
inductive Provider : Route → Interpretation → Prop
  | direct (hash) : Provider (.direct hash) hash
  | checked (hash exchange) (truth : ∀ requests, ∃ replies, exchange requests = .ok replies ∧
      Batch.Truthful hash requests replies) : Provider (.checked exchange) hash
  | localHash : Provider .localHash Model.hash

private theorem evaluate_iff {route hash} (provider : Provider route hash) (q plan result) :
    evaluate route q plan = .ok result ↔
      Fits plan (q.messageBudget plan) ∧ purePlan hash q.scope plan = result := by
  by_cases within : Fits plan (q.messageBudget plan)
  · cases provider with
    | direct => simp [evaluate, within]
    | checked _ exchange truth => simp [evaluate, runPlan_truthful hash exchange truth _ _ _ within, within]
    | localHash => simp [evaluate, concretePlan_model _ _ _ within, within]
  · cases provider <;> simp [evaluate, concretePlan, runPlan, within]

private theorem construct_components {route hash} (provider : Provider route hash) (q out) :
    construct route q = .ok out ↔ ∃ view work, Ready q view work ∧
      (⟨q, view, work, purePlan hash q.scope (Meaning.plan (fields view) work)⟩ : Computed) = out := by
  simp only [construct, bind_ok, map_ok, decode_iff, guard_ok, resolve_iff, pure_ok,
    Build.to_source, evaluate_iff provider]
  constructor
  · rintro ⟨v, ⟨source, allowed⟩, agrees, work, requested, _, ⟨fitsPlan, rfl⟩, rfl⟩
    exact ⟨v, work, ⟨source, allowed, agrees, requested, fitsPlan⟩, rfl⟩
  · rintro ⟨v, work, ready, rfl⟩
    exact ⟨v, ⟨ready.original, ready.capacity⟩, ready.branch, work, ready.requested, _,
      ⟨ready.messages, rfl⟩, rfl⟩

/-- Constructive completeness from original data and eligible requests. -/
theorem Ready.constructs {q v work} (ready : Ready q v work) {route hash} (provider : Provider route hash) :
    construct route q = .ok ⟨q, v, work, purePlan hash q.scope (Meaning.plan (fields v) work)⟩ :=
  (construct_components provider _ _).mpr ⟨v, work, ready, rfl⟩

/-- Success and completeness at the same cursor, operation, provider,
transaction occurrence, supplied outputs, signing rows and result. -/
theorem construct_iff {route hash} (provider : Provider route hash) (q out) :
    construct route q = .ok out ↔ Computation hash q out := by
  rw [construct_components provider]
  constructor
  · rintro ⟨v, work, ready, rfl⟩
    have trees : Meaning.Trees (fields v) work (Meaning.plan (fields v) work) := ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, ready, trees.realize hash q.scope, rfl⟩
  · intro h
    refine ⟨out.view, out.work, h.ready, ?_⟩
    rw [← h.observed, ← h.query]

/-- A successful checked byte execution is source-computed under primitive
truth of successful replies alone. No unrelated batch must be available. -/
theorem construct_checked_sound (hash : Interpretation) (exchange : Staged.Exchange)
    (truth : Staged.TruthfulOnSuccess hash exchange) (q : Query) (out : Computed)
    (success : construct (.checked exchange) q = .ok out) :
    Computation hash q out := by
  simp only [construct, bind_ok, map_ok, decode_iff, guard_ok, resolve_iff, pure_ok,
    Build.to_source, evaluate] at success
  obtain ⟨v, ⟨source, allowed⟩, agrees, work, requested, result, execution, same⟩ := success
  obtain ⟨fitsPlan, resultEq⟩ := runPlan_success_sound hash exchange truth q.scope
    (Meaning.plan (fields v) work) (q.messageBudget (Meaning.plan (fields v) work)) result execution
  subst out
  have ready : Ready q v work := ⟨source, allowed, agrees, requested, fitsPlan⟩
  have trees : Meaning.Trees (fields v) work (Meaning.plan (fields v) work) := ⟨rfl, rfl, rfl⟩
  cases resultEq
  exact ⟨rfl, ready, trees.realize hash q.scope, rfl⟩

/-- No external primitive premise on the checked in-process realization. -/
theorem concrete_iff (q out) : concrete q = .ok out ↔ Computation Model.hash q out :=
  construct_iff .localHash q out

/-- Both personalized roots use the independently supplied component word.
This conclusion does not assert that a particular network selected it. -/
theorem Computation.epoch {hash q out} (h : Computation hash q out) {epoch}
    (context : q.branch = some epoch) : epoch ≠ 0 ∧ out.view.envelope.header.branch = epoch ∧
    (Meaning.identityTree (fields out.view).effects).person = V5.branchDomain "ZcashTxHash_" epoch.toUInt32 ∧
    (Meaning.authTree (fields out.view).effects.header.branch (fields out.view).auths).person =
      V5.branchDomain "ZTxAuthHash_" epoch.toUInt32 := by
  obtain ⟨nonzero, eq⟩ := h.ready.branch epoch context
  exact ⟨nonzero, eq, by rw [← eq]; rfl, by rw [← eq]; rfl⟩

/-- No site-specific shortcut for shielded transactions, even with no inputs. -/
theorem Computation.signature_at {hash q out} (h : Computation hash q out) {coins rows}
    (selected : out.work = some (coins, rows)) {i : Nat} {s} (atSite : rows[i]? = some s) :
    out.result.signatures[i]? = some (hash (V5.domain "ZcashSigHash_v7_")
      (Meaning.preimage hash out.result.txid coins s)) := by
  rw [h.messages.signatures, selected]
  simp [atSite]

theorem SigningRows.at_index {v coins sites rows} (h : SigningRows v coins sites rows)
    {i : Nat} {site} (atSite : sites[i]? = some site) :
    site.info = ByteArray.mk #[0] ∧ ∃ bytes,
      rows[i]? = some ⟨site, bytes⟩ ∧ ContextBytes v coins site bytes := by
  induction h generalizing i with
  | nil => simp at atSite
  | cons metadata bytes _ ih =>
    cases i with
    | zero =>
      simp at atSite
      subst site
      exact ⟨metadata, _, rfl, bytes⟩
    | succ i => exact ih atSite

/-- All-site results align at every physical index, even for equal records.
There is no list-length or caller-projected-site premise. -/
theorem Computation.all_sites {hash q out} (h : Computation hash q out) {coins}
    (operation : q.operation = .sign coins .all) :
    CoinsMatch out.view q.scope.occurrence coins ∧
    out.result.signatures.length = (inventory out.view).length ∧
    ∀ (i : Nat) site, (inventory out.view)[i]? = some site →
      site.info = ByteArray.mk #[0] ∧ ∃ bytes, ContextBytes out.view coins site bytes ∧
        out.result.signatures[i]? = some (hash (V5.domain "ZcashSigHash_v7_")
          (Meaning.preimage hash out.result.txid coins ⟨site, bytes⟩)) := by
  have req := h.ready.requested
  rw [operation, Requested] at req
  obtain ⟨rows, ⟨matched, sites, chosen, exactRows⟩, work⟩ := req
  change sites = inventory out.view at chosen
  subst sites
  refine ⟨matched, ?_, ?_⟩
  · rw [h.messages.signatures, work, ← exactRows.sites]
    simp only [List.length_map]
  · intro i site atSite
    obtain ⟨metadata, b, row, bytes⟩ := exactRows.at_index atSite
    exact ⟨metadata, b, bytes, h.signature_at work row⟩

/-- A future resolver supplies the *two output lists*, not an expected hash.
Substitution binds its outpoints, aggregates and selected bytes together. -/
theorem Computation.resolved {hash q out} (h : Computation hash q out) {coins selection legacy pq}
    (operation : q.operation = .sign coins selection) (faithful : Fidelity coins legacy pq) :
    let resolved : Coins := ⟨q.scope.occurrence, legacy, pq⟩
    ∃ rows, Eligible out.view q.scope.occurrence resolved selection rows ∧
      out.result.signatures = rows.map (fun s => hash (V5.domain "ZcashSigHash_v7_")
        (Meaning.preimage hash out.result.txid resolved s)) := by
  have req := h.ready.requested
  rw [operation, Requested] at req
  obtain ⟨rows, eligible, work⟩ := req
  have eq : (⟨q.scope.occurrence, legacy, pq⟩ : Coins) = coins := by
    rw [← faithful.1, ← faithful.2, ← eligible.1.1]
  dsimp only
  rw [eq, h.messages.signatures, work]
  exact ⟨rows, eligible, rfl⟩

/-- Fixed selected metadata, owner, role and index, not fixed context bytes
or fixed results. The located input lists are the transparent effect fields
at their original coordinates, not the authorization or the backing buffer. -/
theorem Computation.authorization_change {hash q p a b coins left right sites}
    (x : Computation hash q a) (y : Computation hash p b)
    (effects : (fields a.view).effects = (fields b.view).effects)
    (inputs : inputLists a.view = inputLists b.view)
    (wa : a.work = some (coins, left)) (wb : b.work = some (coins, right))
    (sa : left.map Signing.site = sites) (sb : right.map Signing.site = sites) :
    left = right ∧ a.result.txid = b.result.txid ∧
      a.result.signatures = b.result.signatures := by
  have derive : ∀ {query v work rows}, Ready query v work → work = some (coins, rows) →
      rows.map Signing.site = sites → signSites v coins sites = .ok rows := by
    intro query v work rows ready selected exactSites
    have req := ready.requested
    cases h : query.operation with
    | roots => rw [h, Requested, selected] at req; contradiction
    | sign c sel =>
      rw [h, Requested] at req
      obtain ⟨r, ⟨_, ss, _, bound⟩, hw⟩ := req
      rw [selected] at hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
      rw [← exactSites, bound.sites]
      exact (rows_iff ..).mpr bound
  have l := derive x.ready wa sa
  have r := derive y.ready wb sb
  simp only [signSites, contextIndex, inputs] at l r
  have equal := Except.ok.inj (l.symm.trans r)
  have dx := x.messages
  have dy := y.messages
  rw [wa, equal] at dx
  rw [wb] at dy
  exact ⟨equal, dx.same_txid dy effects, dx.same_signatures dy effects⟩

/-- Request discriminators are collision-free on the supported tag/index
domain. Unknown bundle variants are refused, not aliases of variant zero. -/
theorem Meaning.request_injective (s t : SiteId)
    (sv : s.key.variant = 0) (tv : t.key.variant = 0)
    (si : s.index.elim 0 Nat.succ ≤ 65536) (ti : t.index.elim 0 Nat.succ ≤ 65536)
    (same : Meaning.request s = Meaning.request t) : s = t := by
  have small : ∀ k, Meaning.ordinal k < 5 := by intro k; cases k <;> decide
  have inj : Function.Injective Meaning.ordinal := by
    intro i j
    cases i <;> cases j <;> simp [Meaning.ordinal]
  have ls := small s.kind
  have lt := small t.kind
  unfold Meaning.request at same
  have typ : s.key.typeId = t.key.typeId := by omega
  have role : s.kind = t.kind := inj (by omega)
  have idx : s.index.elim 0 Nat.succ = t.index.elim 0 Nat.succ := by omega
  have index : s.index = t.index := by
    cases a : s.index <;> cases b : t.index <;> simp [a, b] at idx ⊢
    exact idx
  rcases s with ⟨⟨_, _⟩, _, _⟩
  rcases t with ⟨⟨_, _⟩, _, _⟩
  simp_all

end Zcash.Transaction.Digest.V7
