module

import Zcash.Runtime.NU8EquihashPublication

open Zcash.Experimental.NU8 Acceptance Selection Authorization
open Zcash.Runtime Zcash.Chain.Historical
open Zcash.Primitives.Equihash (Profile)

-- A serial or parallel IO success needs no native law for Equihash, even
-- when both local signature and tree backends are selected.
example {m p session traces q out} (localMode : p.headerMode = .lean)
    (sapling : p.localPedersen = true) (action : p.localSinsemilla = true)
    (jubjub : p.localRedJubjub = true)
    (ran : Returned (NU8RedJubjub.productionAttempt p session traces q) (.ok out))
    (prior : Fidelity (NU8EquihashPublication.model m) q.before)
    (sha : m.sha = Digest.sha)
    (selected : PQ.Refines m.transparent.pq p.scripts.pq.identity m.transparent.bonsai m.sha)
    (other : ∀ q (out : Ready q) (a : NU8RedJubjub.Admitted q out), NU8RedJubjub.Modes p session a →
      NU8PedersenPublication.Residual m p a) :
    Source (NU8EquihashPublication.model m) q out.after :=
  (NU8EquihashPublication.attempt_installed sapling action jubjub
    ⟨Or.inl localMode,sha,selected,other⟩ prior ran).source

example {m p traces memo old root book budget key out} (localMode : p.headerMode = .lean)
    (sapling : p.localPedersen = true) (action : p.localSinsemilla = true)
    (jubjub : p.localRedJubjub = true)
    (sha : m.sha = Digest.sha)
    (selected : PQ.Refines m.transparent.pq p.scripts.pq.identity m.transparent.bonsai m.sha)
    (other : ∀ q (out : Ready q) (a : NU8RedJubjub.Admitted q out),
      NU8RedJubjub.Modes p book.current.session a → NU8PedersenPublication.Residual m p a)
    (historical : NU8PedersenHistorical.Providers m.sha old) (comparison : p.localSapling = none)
    (registry : ∀ tip ∈ eligible book, Certified (NU8EquihashPublication.model m) root tip.path.image)
    (retained : ∀ tip base, winner book = some tip →
      rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base →
      Certified (NU8EquihashPublication.model m) root base.image)
    (ran : Returned (publishM (NU8RedJubjub.productionValidators old p traces (some memo) book budget) book key) out)
    (success : out.status = .published) :
    ∃ tip, Greatest (roster book) tip ∧ key = ticket book tip ∧ Matches out.book.current.active tip.path ∧
      Certified (NU8EquihashPublication.model m) root out.book.current.active.image :=
  NU8EquihashPublication.publication_certified sapling action jubjub
    ⟨Or.inl localMode,sha,selected,other⟩ historical comparison registry retained ran success
-- Association is part of the local theorem, not an extra caller premise.
example {observe : ProtocolEquihash.Observer IO} {r other : Header.Request} (foreign : other ≠ r)
    (ran : Returned (ProtocolEquihash.exchange observe r) (.result other true)) : False :=
  foreign (ProtocolEquihash.exchange_io_sound ran).1

-- On a supported exact request the same normal observer return yields an
-- associated negative, and acceptance classifies it as a candidate rejection.
example {observe : ProtocolEquihash.Observer IO} {r : Header.Request}
    {p : Profile} {v : Zcash.Header.Wire.View} {budget : Option Nat}
    (record : Zcash.Validation.Historical.HeaderRecord)
    (selected : Profile.select r.n r.k = some p) (adequate : p.count ≤ budget.getD p.count)
    (framed : Zcash.Header.Wire.decodeExact (ProtocolEquihash.cursor r) = .ok v)
    (observed : Returned (observe r (ProtocolEquihash.evaluate r budget)) ())
    (invalid : ¬ ProtocolEquihash.Valid r) :
    Returned (ProtocolEquihash.exchange observe r budget) (.result r false) ∧
      Header.complete r record (.result r false) = .error (.rejected (.header .equihash)) := by
  have ran : Returned (ProtocolEquihash.exchange observe r budget) (.result r false) :=
    (ProtocolEquihash.exchange_io_result_iff selected adequate framed).mpr
      ⟨observed, rfl, by simpa using invalid⟩
  exact ⟨ran, (ProtocolEquihash.header_complete_io record selected adequate framed ran).2.mpr invalid⟩

example {p : NU8Acceptance.Providers} {session q out} {a : NU8RedJubjub.Admitted q out}
    (actual : NU8RedJubjub.Modes p session a) (leanMode : p.headerMode = .lean) :
    ¬ NU8RedJubjub.Modes {p with headerMode := .native} session a := by
  intro native
  have same := native.headerMode.symm.trans (actual.headerMode.trans leanMode)
  cases same
