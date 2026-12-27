module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8RedJubjubProofs
public import Zcash.Runtime.NU8RedJubjubProofs
public import Zcash.Runtime.NU8Acceptance

public section
namespace Zcash.Runtime.NU8RedJubjub

open Lean Zcash.Experimental.NU8 Acceptance

private abbrev World := ST.Internal.Void IO.RealWorld

private def Returns (x : IO α) (s : World) (P : α → Prop) : Prop :=
  ∀ a t, x s = .ok a t → P a

private theorem ret {v : α} {s : World} {P : α → Prop} (h : P v) : Returns (pure v) s P := by
  intro a t eq
  cases eq
  exact h

private theorem pureIO {v : α} {s : World} {f : α → IO β} {P : β → Prop}
    (k : Returns (f v) s P) : Returns (pure v >>= f) s P := k

private theorem bindIO {x : IO α} {s : World} {f : α → IO β} {P : β → Prop}
    (k : ∀ a t, Returns (f a) t P) : Returns (x >>= f) s P := by
  intro r t ok
  obtain ⟨a,u,_,next⟩ := entered ok
  exact k a u r t next

abbrev Bundles := NU8MixedShieldedWire.Limits → String → MixedShielded.Plan → IO.Ref (List Json) →
  IO (Except String (List MixedShielded.Evidence × List Json))

/-- The returned `Answers` refer to this actual successful invocation of the
selected shields engine, not another call with the same arguments. -/
def EnteredBundles (b : Bundles) (p : NU8Acceptance.Providers) (plan : MixedShielded.Plan)
    (result : Except Failure Answers) : Prop :=
  ∀ a, result = .ok a → ∃ limits ref s t rows,
    b limits p.shielded plan ref s = .ok (.ok (a.shielded,rows)) t

private theorem failed {b p plan e} : EnteredBundles b p plan (.error e) := by
  intro a impossible
  cases impossible

private theorem reached {α : Type} {x : IO α} {f : α → IO β} {s : World} {P : β → Prop}
    (k : ∀ a t, (∃ u, x s = .ok a u) → Returns (f a) t P) : Returns (x >>= f) s P := by
  intro r t ok
  obtain ⟨a,u,io,rest⟩ := entered ok
  exact k a u ⟨u,io⟩ r t rest

/-- The production stages may report a transparent refusal, a bounded provider
failure or a recovery failure. A returned success necessarily used the exact
bundles returned by the one scheduled engine call in `collectWith`. -/
private theorem collectWith_reached {run : NU8Acceptance.Engines} {p session log c plan s result t}
    (ran : NU8Acceptance.collectWith run p session log c plan s = .ok result t) :
    EnteredBundles run.bundles p plan result := by
  revert result t
  change Returns (NU8Acceptance.collectWith run p session log c plan) s _
  unfold NU8Acceptance.collectWith
  dsimp only
  split
  · rename_i coins decoded
    refine bindIO ?_; intro _ _
    refine bindIO ?_; intro cap _
    refine bindIO ?_; intro a _
    cases a with
    | error e =>
      cases e
      case' oldResource => refine bindIO ?_; intro _ _
      all_goals exact ret failed
    | ok t =>
      dsimp only
      split
      case' isFalse => refine bindIO ?_; intro _ _
      all_goals
        refine bindIO ?_; intro _ _
        refine bindIO ?_; intro _ _
        split
        · exact ret failed
        refine bindIO ?_; intro trace _
        refine bindIO ?_; intro limits _
        split
        case' isFalse => refine bindIO ?_; intro _ _
      all_goals
        refine reached ?_; intro bundle _ ranBundle
        refine bindIO ?_; intro rs _
        by_cases empty : rs.isEmpty = true <;> simp only [empty,↓reduceIte]
        case' neg => refine bindIO ?_; intro _ _
      all_goals
        cases bundle with
        | error f => split <;> first | exact ret failed | contradiction
        | ok pair =>
          obtain ⟨es,rows⟩ := pair
          refine pureIO ?_
          by_cases empty : rows.isEmpty = true <;> simp only [empty,↓reduceIte]
          case' pos => refine bindIO ?_; intro _ _
          all_goals
            refine bindIO ?_; intro rec _
            refine bindIO ?_; intro values _
            refine bindIO ?_; intro _ _
            refine bindIO ?_; intro _ _
            apply ret
            intro ans ok
            cases values with
            | error f => cases ok
            | ok replies => cases ok; obtain ⟨u,ran⟩ := ranBundle; exact ⟨limits,trace,_,u,rows,ran⟩
  · exact ret failed

/-- Strengthening discharged by the production concrete serial or bounded
parallel engine. No premise asserts local signature validity or presence. -/
@[expose] def CheckedAnswers (observe : Observers) (plan : MixedShielded.Plan) (a : Answers) : Prop :=
  ∃ rows, Writes observe 0 (MixedShielded.jobs plan) a.shielded rows ∧
    RedJubjub.inspect plan a.shielded = ⟨.ok (),rows⟩

private theorem serial_answers {p session log c plan observe s a t}
    (ran : NU8Acceptance.collectWith
      ⟨@NU8Transparent.collect,run session none observe,NU8Recovery.collect⟩ p session log c plan s = .ok (.ok a) t) :
    CheckedAnswers observe plan a := by
  obtain ⟨_,_,_,_,_,actual⟩ := collectWith_reached ran a rfl
  exact collected (session := session) (pool := none) (observe := observe) actual

private theorem after_cleanup {x : IO α} {cleanup : IO Unit} {s out t}
    (h : tryFinally x cleanup s = .ok out t) : ∃ w, x s = .ok out w ∧ cleanup w = .ok () t := by
  change EST.bind (tryFinally' x (fun _ => cleanup)) (EST.pure ∘ Prod.fst) s = _ at h
  simp only [EST.bind,tryFinally',Function.comp_apply,EST.pure] at h
  cases hx : x s with
  | error e w => cases hc : cleanup w <;> simp only [hx,hc] at h <;> cases h
  | ok a w =>
    cases hc : cleanup w
    case error => simp only [hx,hc] at h; cases h
    case ok u v =>
      cases u
      simp only [hx,hc] at h
      cases h
      exact ⟨w,rfl,hc⟩

private theorem parallel_answers {p session width log c plan observe s a t}
    (ran : NU8Acceptance.schedule p session width log c plan (some observe) s = .ok (.ok a) t) :
    CheckedAnswers observe plan a := by
  unfold NU8Acceptance.schedule at ran
  obtain ⟨_,_,_,ran⟩ := entered ran
  obtain ⟨_,_,_,ran⟩ := entered ran
  obtain ⟨pool,_,_,ran⟩ := entered ran
  obtain ⟨_,body,_⟩ := after_cleanup ran
  obtain ⟨_,_,_,_,_,actual⟩ := collectWith_reached body a rfl
  exact collected (session := session) (pool := some pool) (observe := observe) actual

/-- The concrete branch of the production attempt's collector: dispatch
depends solely on the configured worker mode. -/
def configuredCollect (p : NU8Acceptance.Providers) (session : Nat)
    (log : IO.Ref (List (String × Json))) (observe : Observers)
    (c : Economics.Candidate) (plan : MixedShielded.Plan) : IO (Except Failure Answers) :=
  match p.workers with
  | none => NU8Acceptance.collectWith
    ⟨@NU8Transparent.collect,run session none observe,NU8Recovery.collect⟩ p session log c plan
  | some workers => NU8Acceptance.schedule p session workers log c plan (some observe)

theorem configured_answers {p session log observe c plan s a t}
    (ran : configuredCollect p session log observe c plan s = .ok (.ok a) t) :
    CheckedAnswers observe plan a := by
  cases workers : p.workers with
  | none => exact serial_answers (by simpa only [configuredCollect,workers] using ran)
  | some width => exact parallel_answers (by simpa only [configuredCollect,workers] using ran)

end Zcash.Runtime.NU8RedJubjub
