module

import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerReplay

abbrev World := ST.Internal.Void IO.RealWorld

/-- The actual return from this entry world, together with the live suffix
of the IO environment. -/
def At (act : IO α) (s : World) (post : α → World → Prop) : Prop :=
  ∃ a t, act s = .ok a t ∧ post a t

theorem At.weaken {act : IO α} {s post} {next : α → World → Prop}
    (h : At act s post) (f : ∀ a t, post a t → next a t) : At act s next := by
  obtain ⟨a,t,ran,h⟩ := h
  exact ⟨a,t,ran,f a t h⟩

theorem At.pure {s : World} {a : α} {post : α → World → Prop}
    (h : post a s) : At (pure a : IO α) s post := ⟨a,s,rfl,h⟩

theorem bind_at {act : IO α} {f : α → IO β} {a s t} (first : act s = .ok a t)
    {post : β → World → Prop} (next : At (f a) t post) : At (act >>= f) s post := by
  obtain ⟨b,u,ran,h⟩ := next
  refine ⟨b,u,?_,h⟩
  change EST.bind act f s = _
  simpa only [EST.bind, first] using ran

theorem At.bind {act : IO α} {s post} {next : α → IO β} {result : β → World → Prop}
    (h : At act s post) (f : ∀ a t, post a t → At (next a) t result) :
    At (act >>= next) s result := by
  obtain ⟨a, t, ran, ha⟩ := h
  exact bind_at ran (f a t ha)

end Zcash.Runtime.Historical.BranchProbe.WorkerReplay
