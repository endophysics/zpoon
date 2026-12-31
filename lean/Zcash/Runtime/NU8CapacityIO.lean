module

public import Init.System.IO
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8Capacity

abbrev World := ST.Internal.Void IO.RealWorld

/-- Availability at a particular world. Consecutive calls thread the exact
post-world, rather than choosing a new provider, quota owner, or random source. -/
def At (act : IO α) (s : World) (post : α → World → Prop) : Prop :=
  ∃ result t, act s = .ok result t ∧ post result t

theorem At.pure {s : World} {a : α} {post : α → World → Prop} (h : post a s) :
    At (pure a : IO α) s post := ⟨a,s,rfl,h⟩

theorem bind_run {act : IO α} {next : α → IO β} {s t : World} {a : α}
    {out : EST.Out IO.Error IO.RealWorld β}
    (first : act s = .ok a t) (after : next a t = out) : (act >>= next) s = out := by
  change EST.bind act next s = _
  simpa only [EST.bind,first] using after

theorem At.bind {act : IO α} {next : α → IO β} {s : World} {p : α → World → Prop}
    {q : β → World → Prop} (h : At act s p) (k : ∀ a t, p a t → At (next a) t q) :
    At (act >>= next) s q := by
  obtain ⟨a,t,ran,ha⟩ := h
  obtain ⟨b,u,done,hb⟩ := k a t ha
  exact ⟨b,u,bind_run ran done,hb⟩

theorem At.weaken {act : IO α} {s : World} {p q : α → World → Prop}
    (h : At act s p) (k : ∀ a t, p a t → q a t) : At act s q := by
  obtain ⟨a,t,ran,ha⟩ := h
  exact ⟨a,t,ran,k a t ha⟩

/-- Two consequences of the same serialized action share its exact result
and world. In particular no second provider invocation is needed. -/
theorem At.unique {α : Type} {act : IO α} {p q : α → World → Prop} {s : World}
    (first : At act s p) (next : At act s q) : At act s (fun a t => p a t ∧ q a t) := by
  obtain ⟨a,t,eq,pred⟩ := first
  obtain ⟨b,u,other,post⟩ := next
  obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj (eq.symm.trans other)
  exact ⟨a,t,eq,pred,post⟩

/-- The state invariant is passed through actual effects, including native
calls which can change their provider's transport state. No equality of
worlds, reset of owner state, or existential choice of a new backend. -/
def Service (live : World → Prop) (act : IO α) (expected : α) : Prop :=
  ∀ s, live s → At act s (fun a t => a = expected ∧ live t)

theorem Service.pure (live : World → Prop) (a : α) : Service live (pure a : IO α) a :=
  fun _ h => At.pure ⟨rfl,h⟩

theorem Service.bind {live : World → Prop} {act : IO α} {next : α → IO β} {a b}
    (first : Service live act a) (rest : Service live (next a) b) : Service live (act >>= next) b :=
  fun s hs => (first s hs).bind (fun _ _ ⟨rfl,h⟩ => rest _ h)

end Zcash.Runtime.NU8Capacity
