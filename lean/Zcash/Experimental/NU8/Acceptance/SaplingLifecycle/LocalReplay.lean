module

public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
public import Zcash.Experimental.NU8.Selection.BatchPublication
import all Zcash.Experimental.NU8.Selection.BatchPublication

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingLifecycle

open Zcash.Chain.Historical Zcash.Validation.Historical
open Zcash.Primitives.Pedersen.Protocol (tree)
open Parallel.SpendBatch

/-- The selected image's actual historical path and modern acceptance spine.
The embedding has separate tree and history requirements at activation. -/
structure LocalReplay (m : Meaning) (localKeys : SaplingGroth16.Keys) (image : Selection.Image) : Prop where
  historical : Branch.RetainedLocal (Selection.primitives (ProtocolPedersen.meaning m)) localKeys image.past
  activation : image.recent ≠ [] → Fidelity (ProtocolPedersen.meaning m) (embed image.past.state)
  modern : Active (ProtocolPedersen.meaning m) image.past image.suffix

theorem LocalReplay.historicalStart {m localKeys past}
    (historical : Branch.RetainedLocal (Selection.primitives (ProtocolPedersen.meaning m)) localKeys past) :
    LocalReplay m localKeys ⟨past, []⟩ :=
  ⟨historical, by simp, .root rfl⟩

/-- The historical readback is for the checker result received by the
selector. The activation premise is scoped to the freshly selected path
at the first successful modern issue, not a sibling's cached embedding. -/
structure LocalReplayBoundary (m : Meaning) (localKeys : SaplingGroth16.Keys) (v : Selection.Validators IO) : Prop where
  historical : ∀ session c x (out : Branch.Checked c x), Returned (v.historical session c x) (.ok out) →
    Branch.LocalObserved (Selection.primitives (ProtocolPedersen.meaning m)) localKeys (Branch.recorded out)
  activation : ∀ {c x} (out : Ready (Selection.modernScope c x)),
    Selection.route c.active.image = .ok .activation →
    Returned (v.modern c.session (Selection.modernScope c x)) (.ok out) →
    Branch.RetainedLocal (Selection.primitives (ProtocolPedersen.meaning m)) localKeys c.active.image.past →
    Fidelity (ProtocolPedersen.meaning m) (embed c.active.image.past.state)

/-- Replay the original inputs, extending only the history actually reached
by the checker; the per-edge source implication may be conditional or strict. -/
theorem LocalReplay.replayed {m localKeys v first xs next}
    (boundary : LocalReplayBoundary m localKeys v)
    (before : LocalReplay m localKeys first.active.image)
    (replayed : Selection.Replayed (@Selection.install)
      (fun c x out => Selection.BatchSourceEdge (ProtocolPedersen.meaning m) v c x out.image) first xs next) :
    LocalReplay m localKeys next.active.image := by
  induction replayed with
  | nil => exact before
  | @cons c x xs child ok checked tail ih =>
    apply ih
    change LocalReplay m localKeys ok.image
    generalize eq : ok.image = after at checked ⊢
    cases checked with
    | historical old lane checked =>
      exact ⟨.step before.historical (boundary.historical _ _ _ old checked), by simp, .root rfl⟩
    | modern out lane checked sound =>
      refine ⟨before.historical, fun _ => ?_, .next before.modern out sound⟩
      by_cases empty : c.active.image.recent = []
      · obtain ⟨_, _, _, alternatives⟩ := Selection.route_new lane
        rcases alternatives with ⟨_, _, activate⟩ | ⟨nonempty, _⟩
        · exact boundary.activation out activate checked before.historical
        · exact (nonempty empty).elim
      · exact before.activation empty

theorem LocalReplay.edge {m localKeys image n edge} (h : LocalReplay m localKeys image)
    (initial : SaplingTreeValidation.InitialRootAgreement tree image.past.state.profile)
    (hit : image.recent[n]? = some edge) : RetainedEdge m image.past image.recent n edge := by
  have active : image.recent ≠ [] := by intro nil; simp [nil] at hit
  exact retainedLocalEdge h.historical initial (h.activation active) h.modern hit

private theorem greatestOfNomination {book tip} (selected : Selection.nominate book = .ok tip)
    (totals : ∀ t ∈ Selection.eligible book, Selection.SourceTotal t.path.image.past
      (t.path.image.recent.map RetainedCore.Edge.source) (Selection.score t)) :
    Selection.Greatest (Selection.roster book) tip := by
  have best := Selection.Registry.winner_best (Selection.Registry.nomination selected).1
  obtain ⟨known, allowed⟩ := Selection.Registry.eligible_iff.mp best.1
  refine ⟨known, allowed, Selection.score tip, totals tip best.1, ?_⟩
  intro u known policy work total
  have eligible := Selection.Registry.eligible_iff.mpr ⟨known, policy⟩
  rw [Selection.SourceTotal.unique total (totals u eligible)]
  exact best.2 u eligible

/-- Deterministic/strict IO publication reopens only the returned replayed
image. The check readback is for the exact validator that returned `out`. -/
theorem publishIO_localReplay {m localKeys v book key result}
    (ran : Returned (Selection.publishM v book key) result) (success : result.status = .published)
    (boundary : LocalReplayBoundary m localKeys v)
    (modern : ∀ session q out, Returned (v.modern session q) (.ok out) →
      Preserves (ProtocolPedersen.meaning m) q out.after)
    (totals : ∀ t ∈ Selection.eligible book, Selection.SourceTotal t.path.image.past
      (t.path.image.recent.map RetainedCore.Edge.source) (Selection.score t))
    (rewound : ∀ tip base, Selection.nominate book = .ok tip →
      Selection.rewind book.current.session book.current.generation book.current.active
        (Selection.handles book.current.active tip.path) = .ok base → LocalReplay m localKeys base.image) :
    ∃ tip, Selection.Greatest (Selection.roster book) tip ∧ Selection.nominate book = .ok tip ∧
      key = Selection.ticket book tip ∧ Selection.Matches result.book.current.active tip.path ∧
      LocalReplay m localKeys result.book.current.active.image := by
  obtain ⟨_,_,executed⟩ := ran
  obtain ⟨tip,base,next,selected,keyEq,cut,replayed,installed,agrees,_⟩ := Selection.publishIO executed success
  have same : result.book.current.active = next.active := by rw [installed]; split <;> rfl
  have source := replayed.consequence (q := fun c x ok =>
    Selection.BatchSourceEdge (ProtocolPedersen.meaning m) v c x ok.image) (by
    intro c x ok observed
    generalize eq : ok.image = after at observed ⊢
    cases observed with
    | historical checked lane returned => exact .historical checked lane returned
    | modern checked lane _ returned => exact .modern checked lane returned (modern _ _ _ returned))
  exact ⟨tip, greatestOfNomination selected totals, selected, keyEq, agrees,
    same ▸ LocalReplay.replayed boundary (rewound tip base selected cut) source⟩

private theorem replayedOutside {m v first xs next}
    (ran : Selection.Replayed (@Selection.install)
      (fun c x out => Selection.ObservedEdge v c x out.image) first xs next)
    (readback : ∀ session q out, Returned (v.modern session q) (.ok out) →
      ¬ TranscriptBad out.batch → Preserves m q out.after)
    (safe : ¬ TranscriptBad next.active.image.batch) :
    Selection.Replayed (@Selection.install)
      (fun c x out => Selection.BatchSourceEdge m v c x out.image) first xs next := by
  induction ran with
  | nil => exact .nil
  | @cons c x xs child ok checked rest ih =>
    refine .cons ok ?_ (ih safe)
    have safeEdge : ¬ TranscriptBad ok.image.batch := by
      rintro ⟨o, seen, bad⟩
      exact safe ⟨o, rest.batch_mono seen, bad⟩
    generalize eq : ok.image = after at checked safeEdge ⊢
    cases checked with
    | historical out lane checked => exact .historical out lane checked
    | modern out lane _ checked =>
      refine .modern out lane checked (readback _ _ _ checked ?_)
      rintro ⟨o, seen, bad⟩
      exact safeEdge ⟨o, List.mem_append_left _ seen, bad⟩

/-- The conditional route uses the existing bad-event premise about the
actual published image. No successful batch is promoted to individual
Ironwood authorization without it. -/
theorem publishIO_batchLocalReplay {m localKeys v book key result}
    (ran : Returned (Selection.publishM v book key) result) (success : result.status = .published)
    (boundary : LocalReplayBoundary m localKeys v)
    (readback : ∀ session q out, Returned (v.modern session q) (.ok out) →
      ¬ TranscriptBad out.batch → Preserves (ProtocolPedersen.meaning m) q out.after)
    (safe : ¬ TranscriptBad result.book.current.active.image.batch)
    (totals : ∀ t ∈ Selection.eligible book, Selection.SourceTotal t.path.image.past
      (t.path.image.recent.map RetainedCore.Edge.source) (Selection.score t))
    (rewound : ∀ tip base, Selection.nominate book = .ok tip →
      Selection.rewind book.current.session book.current.generation book.current.active
        (Selection.handles book.current.active tip.path) = .ok base → LocalReplay m localKeys base.image) :
    ∃ tip, Selection.Greatest (Selection.roster book) tip ∧ Selection.nominate book = .ok tip ∧
      key = Selection.ticket book tip ∧ Selection.Matches result.book.current.active tip.path ∧
      LocalReplay m localKeys result.book.current.active.image := by
  obtain ⟨_,_,executed⟩ := ran
  obtain ⟨tip,base,next,selected,keyEq,cut,replayed,installed,agrees,_⟩ := Selection.publishIO executed success
  have same : result.book.current.active = next.active := by rw [installed]; split <;> rfl
  have source := replayedOutside replayed readback (by simpa only [same] using safe)
  exact ⟨tip, greatestOfNomination selected totals, selected, keyEq, agrees,
    same ▸ LocalReplay.replayed boundary (rewound tip base selected cut) source⟩

end Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
