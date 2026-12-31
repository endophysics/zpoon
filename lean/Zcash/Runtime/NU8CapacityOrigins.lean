module

public import Zcash.Experimental.NU8.Acceptance.SourceHistory
public import Zcash.Experimental.NU8.Selection.LiveBook
public import Zcash.Runtime.NU8HistoricalFinishModel
import Zcash.Experimental.NU8.Selection.Atomic
import all Zcash.Experimental.NU8.Selection.Exec
import all Zcash.Experimental.NU8.Selection.Path

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Selection
open Zcash.Experimental.NU8 Acceptance
open Zcash.Experimental.NU8.Selection hiding sequence
open Zcash.Chain.Historical
open Zcash.Chain.Historical.Selection (Notice)

local notation "selectedSequence" => Zcash.Experimental.NU8.Selection.sequence

/-- A historical occurrence runs its selected receipt schedule with the
fixed tree and history meanings. Receipt association alone does not determine
its tree roots. The selected case records the result of the deterministic
primitive interpretation, not a second IO validation or an admitted status. -/
inductive HistoricalSource (m : Meaning) (edge : Branch.Edge) : Prop where
  | native (seen : Branch.Observed m.sha Zcash.Primitives.Blake2b256.Model.hash m.sinsemilla m.pedersen edge)
  | selected (mode : Zcash.Validation.Historical.MixedBlockValidation.ReceiptMode) {job noteJob}
      (source : Zcash.Validation.Historical.MixedBlockValidation.SourceWith mode m.sha
        Zcash.Primitives.Blake2b256.Model.hash edge.before ⟨edge.source.raw,0,edge.source.raw.size⟩
        edge.source.receivedAt edge.result)
      (computed : HistoricalFinish.model m mode job noteJob edge.result.checked.scope edge.result.receipts =
        .ok edge.result)

/-- The state-writing part of an original occurrence. In particular the modern
case is usable for retained conditional certificates: it needs canonical
construction, not a claim that the conditional authorization was true. -/
inductive SourceStep (m : Meaning) : RetainedCore.Phase → Nat → Branch.Input → RetainedCore.Phase → Prop where
  | historical {parent g x result} (source : HistoricalSource m ⟨g+1,x,parent,result⟩) :
      SourceStep m (.historical parent) g x (.historical result.after)
  | modern {parent g x i trees mmr}
      (source : SourceHistory.Facts m parent.view g x i)
      (canonical : SourceHistory.Canonical m parent.view g x i trees mmr) :
      SourceStep m parent g x (.modern ((i.fill trees mmr).after parent.view))

/-- The semantic uniqueness law need only relate single source transitions.
It compares complete consensus coordinates, independently of issuance and
balanced-map representation. It neither names a winner nor runs a checker. -/
def SourceStep.Unique (m : Meaning) : Prop :=
  ∀ {parent other : RetainedCore.Phase} {g h x child next}, parent.ConsensusEq other →
    SourceStep m parent g x child → SourceStep m other h x next → child.ConsensusEq next

/-- Source annotations on the retained stack, not a replay or an authorization
certificate. Each frame links the input and the actual before-image. -/
inductive SourceSpine (m : Meaning) (root : Branch.Path) : Path → Prop where
  | start : SourceSpine m root ⟨⟨root,[]⟩,[]⟩
  | next {p f image} (prior : SourceSpine m root p) (before : f.before = p.image)
      (source : SourceStep m p.image.phase f.generation f.request.block.source image.phase) :
      SourceSpine m root ⟨image,f :: p.frames⟩

/-- A historical frame's source action follows from the observation for the
actual indexed check, with the old phase preserved by historical dispatch. -/
theorem SourceSpine.historical {m root c x}
    (prior : SourceSpine m root c.active) (lane : route c.active.image = .ok .historical)
    (ok : Branch.Checked (historicalParent c) x.block)
    (seen : HistoricalSource m (Branch.recorded ok)) :
    SourceSpine m root ⟨⟨(Branch.install ok).active,[]⟩,before c x :: c.active.frames⟩ := by
  apply SourceSpine.next prior rfl
  change SourceStep m c.active.image.phase c.generation x.block.source (.historical ok.result.after)
  have old := (route_old lane).1
  rw [Image.phase,old]
  exact .historical seen

/-- The existing retained history already contains historical source actions.
Only the canonical state construction proof for each retained modern edge
needs supplementing; it does not depend on a batch good-event claim. -/
theorem SourceSpine.ofHistory {m root paid session p}
    (history : LiveBook.PathHistory m root paid session p)
    (modern : ∀ e ∈ p.image.recent, SourceStep m e.before e.issued e.source e.after) :
    SourceSpine m root p := by
  induction history with
  | start => exact .start
  | @next p g x _ ok checked ih =>
    change (∀ e ∈ ok.image.recent, SourceStep m e.before e.issued e.source e.after) at modern
    change SourceSpine m root ⟨ok.image,before ⟨p,g,session⟩ x :: p.frames⟩
    generalize ok.image = image at checked modern ⊢
    cases checked with
    | historical old lane seen =>
      have noModern : ∀ e ∈ p.image.recent, SourceStep m e.before e.issued e.source e.after := by
        intro e mem
        exact (List.not_mem_nil ((route_old lane).1 ▸ mem)).elim
      have prior := ih noModern
      exact prior.historical lane old (.native seen)
    | modern ready lane empty seen =>
      have prior : SourceSpine m root p := ih (fun e mem => modern e (List.mem_cons_of_mem _ mem))
      exact .next prior rfl (modern _ List.mem_cons_self)

theorem SourceSpine.rewind {m root session generation p base keys} (source : SourceSpine m root p)
    (cut : rewind session generation p keys = .ok base) : SourceSpine m root base := by
  induction keys generalizing p with
  | nil => cases cut; exact source
  | cons key keys ih =>
    cases source with
    | start => simp [Selection.rewind, Zcash.Chain.Retained.rewind, pop] at cut
    | @next p f image prior before step =>
      by_cases good : f.session = session ∧ f.generation < generation ∧ f.request.rank = key
      · apply ih prior
        simpa [Selection.rewind, Zcash.Chain.Retained.rewind, pop, good, before] using cut
      · simp [Selection.rewind, Zcash.Chain.Retained.rewind, pop, good] at cut

def requestOriginal (x : Request) : Nat × Branch.Input := (x.rank,x.block.source)

theorem sequence_install {c x} (ok : Checked c x) :
    selectedSequence (install ok).active = selectedSequence c.active ++ [requestOriginal x] := by
  simp [Selection.sequence,install,before,requestOriginal]

private theorem sequence_next (p : Path) (f : Frame) (image : Image) :
    selectedSequence ⟨image,f :: p.frames⟩ = selectedSequence p ++ [requestOriginal f.request] := by
  simp [Selection.sequence,requestOriginal]

theorem SourceSpine.consensus {m root a b} (left : SourceSpine m root a)
    (right : SourceSpine m root b) (unique : SourceStep.Unique m)
    (same : selectedSequence a = selectedSequence b) : a.image.phase.ConsensusEq b.image.phase := by
  induction left generalizing b with
  | start =>
    cases right with
    | start => exact .refl _
    | next _ _ _ => simp [Selection.sequence] at same
  | @next p f image prior before step ih =>
    cases right with
    | start => simp [Selection.sequence] at same
    | @next q k next earlier before' step' =>
      have eq := congrArg List.reverse same
      simp only [sequence_next,List.reverse_append,List.reverse_singleton,List.singleton_append,
        List.cons.injEq,requestOriginal,Prod.mk.injEq] at eq
      exact unique (ih earlier (List.reverse_inj.mp eq.2)) step (eq.1.2.symm ▸ step')

/-- A position names the immutable notice and the original check of the
retained ordinal. Its replay may have a different generation, never a
different clock or rank. This is purely about input identity. -/
def RegisteredInput (book : Book) (parent : Nat) (item : Nat × Branch.Input) : Prop :=
  ∃ notice tip top, (item.1,notice) ∈ book.journal.notices ∧ notice.parent = parent ∧
    item.2.raw = notice.source.raw ∧ tip ∈ book.tips ∧ tip.rank = item.1 ∧
    tip.path.frames.head? = some top ∧ item.2 = top.request.block.source

inductive RegisteredInputs (book : Book) : Nat → List (Nat × Branch.Input) → Prop where
  | nil : RegisteredInputs book parent []
  | cons : RegisteredInput book parent item → RegisteredInputs book item.1 rest →
      RegisteredInputs book parent (item :: rest)

private theorem RegisteredInputs.snoc {book parent xs item} (used : RegisteredInputs book parent xs)
    (next : RegisteredInput book ((xs.getLast?).map Prod.fst |>.getD parent) item) :
    RegisteredInputs book parent (xs ++ [item]) := by
  induction used with
  | nil => exact .cons next .nil
  | @cons parent first xs found entered ih =>
    apply RegisteredInputs.cons found
    apply ih
    cases xs with
    | nil => exact next
    | cons => exact next

private theorem RegisteredInputs.take {book parent xs} (used : RegisteredInputs book parent xs) (n : Nat) :
    RegisteredInputs book parent (xs.take n) := by
  induction used generalizing n with
  | nil => simpa only [List.take_nil] using (RegisteredInputs.nil (book := book))
  | cons found entered ih => cases n with
    | zero => exact .nil
    | succ n => exact .cons found (ih n)

private theorem RegisteredInput.unique {m root paid book parent a b} (sound : LiveBook.Sound m root paid book)
    (left : RegisteredInput book parent a) (right : RegisteredInput book parent b)
    (raw : a.2.raw = b.2.raw) : a = b := by
  obtain ⟨notice,tip,top,seen,atParent,bytes,mem,rank,head,source⟩ := left
  obtain ⟨other,t,first,also,atParent',buffer,known,ordinal,start,input⟩ := right
  have sameRank := sound.journal.keyUnique _ _ _ _ seen also
    (show notice.key = other.key by exact Prod.ext (atParent.trans atParent'.symm) (bytes.symm.trans (raw.trans buffer)))
  have tips := sound.unique tip mem t known (rank.trans (sameRank.trans ordinal.symm))
  subst t
  have sameTop := Option.some.inj (head.symm.trans start)
  subst first
  exact Prod.ext sameRank (source.trans input.symm)

private def erased (item : Nat × Branch.Input) : Branch.Input := ⟨item.2.raw,0⟩

private theorem RegisteredInputs.unique {m root paid book parent a b} (sound : LiveBook.Sound m root paid book)
    (left : RegisteredInputs book parent a) (right : RegisteredInputs book parent b)
    (raws : a.map erased = b.map erased) : a = b := by
  induction left generalizing b with
  | nil => simpa using raws
  | @cons parent item rest found entered ih =>
    cases right with
    | nil => simp at raws
    | @cons _ other rest' known after =>
      simp only [List.map_cons,List.cons.injEq] at raws
      have same := found.unique sound known (show (erased item).raw = (erased other).raw from
        congrArg Branch.Input.raw raws.1)
      subst other
      rw [ih after raws.2]

private theorem winner_registered {m root paid book} (sound : LiveBook.Sound m root paid book)
    (tip : Tip) (mem : tip ∈ book.tips) : RegisteredInputs book 0 (selectedSequence tip.path) := by
  by_cases zero : tip.rank = 0
  · have eq := sound.unique tip mem ⟨0,⟨⟨root,[]⟩,[]⟩⟩ sound.rootMember zero
    rw [eq]
    exact .nil
  · obtain ⟨notice,parent,observed,known,rank,g,x,ok,xRank,attempt,_,installed⟩ := sound.origin tip mem zero
    rw [installed,sequence_install]
    apply (winner_registered sound parent known).snoc
    have last : ((selectedSequence parent.path).getLast?.map Prod.fst).getD 0 = parent.rank := by
      by_cases parentRoot : parent.rank = 0
      · have eq := sound.unique parent known ⟨0,⟨⟨root,[]⟩,[]⟩⟩ sound.rootMember parentRoot
        rw [eq]; rfl
      · obtain ⟨_,_,_,_,_,_,y,r,yRank,_,_,child⟩ := sound.origin parent known parentRoot
        rw [child,sequence_install,List.getLast?_append]
        simpa [requestOriginal] using yRank
    rw [last,rank]
    exact ⟨notice,tip,before ⟨parent.path,g,book.current.session⟩ x,
      by simpa only [requestOriginal,xRank] using observed,rfl,attempt.1,
      mem,xRank.symm,by rw [installed]; rfl,rfl⟩
termination_by tip.path.frames.length
decreasing_by rw [installed]; simp [install]

/-- Prior book and source conditions, independent of any replay run. The
active registration witness preserves rank and check-time identity across
replays; the selected tip's registration follows from the actual book. -/
structure RetainedSettlement (m : Meaning) (root : Branch.Path) (book : Book) (tip : Tip) : Prop where
  current : SourceSpine m root book.current.active
  selected : SourceSpine m root tip.path
  registered : RegisteredInputs book 0 (selectedSequence book.current.active)
  unique : SourceStep.Unique m

private theorem nominee_in_tips {book tip} (nominated : nominate book = .ok tip) : tip ∈ book.tips :=
  (Registry.eligible_iff.mp (Zcash.Chain.Historical.Selection.choose_best
    (work := score) (rank := Tip.rank) (xs := eligible book) (Registry.nomination nominated).1).1).1

/-- Only the modern suffix of each retained path needs extra canonical
construction evidence beyond the existing live-book model. -/
theorem RetainedSettlement.ofHistory {m root paid book tip}
    (sound : LiveBook.Sound m root paid book) (nominated : nominate book = .ok tip)
    (current : ∀ e ∈ book.current.active.image.recent, SourceStep m e.before e.issued e.source e.after)
    (selected : ∀ e ∈ tip.path.image.recent, SourceStep m e.before e.issued e.source e.after)
    (registered : RegisteredInputs book 0 (selectedSequence book.current.active))
    (unique : SourceStep.Unique m) : RetainedSettlement m root book tip :=
  ⟨SourceSpine.ofHistory sound.current current,
    SourceSpine.ofHistory (sound.valid tip (nominee_in_tips nominated)) selected,registered,unique⟩

private theorem RegisteredInputs.rebook {book next parent inputs} (history : RegisteredInputs book parent inputs)
    (journal : next.journal = book.journal) (tips : next.tips = book.tips) :
    RegisteredInputs next parent inputs := by
  induction history with
  | nil => exact .nil
  | cons head _ ih =>
    obtain ⟨n,tip,top,seen,parent,bytes,mem,rank,request,source⟩ := head
    exact .cons ⟨n,tip,top,by rwa [journal],parent,bytes,by rwa [tips],rank,request,source⟩ ih

/-- Another publication can reuse the newly installed sequence's registration.
No replay writes or replaces a notice, a first-check clock or a retained tip. -/
theorem RegisteredInputs.installed {m root paid book tip next}
    (sound : LiveBook.Sound m root paid book) (nominated : nominate book = .ok tip)
    (agrees : Matches next.current.active tip.path)
    (journal : next.journal = book.journal) (tips : next.tips = book.tips) :
    RegisteredInputs next 0 (selectedSequence next.current.active) :=
  agrees.1.symm ▸ (winner_registered sound tip (nominee_in_tips nominated)).rebook journal tips

private theorem take_sequence_eq {m root paid book tip} (sound : LiveBook.Sound m root paid book)
    (nominated : nominate book = .ok tip) (current : RegisteredInputs book 0 (selectedSequence book.current.active)) :
    (selectedSequence book.current.active).take (cut book.current.active tip.path) =
      (selectedSequence tip.path).take (cut book.current.active tip.path) := by
  have selected := winner_registered sound tip (nominee_in_tips nominated)
  apply (current.take _).unique sound (selected.take _)
  simpa only [List.map_take,Selection.sequence,originals,List.map_map,Function.comp_def,erased] using
    Atomic.cut_prefix book.current.active tip.path

/-- Successful rewind takes the exact common original sequence. The key list
contains only ranks; the result follows from the retained frames and the
journal identifying the original occurrence and clock at every shared byte. -/
theorem RetainedSettlement.rewind {m root paid book tip base}
    (source : RetainedSettlement m root book tip) (sound : LiveBook.Sound m root paid book)
    (nominated : nominate book = .ok tip)
    (rewound : rewind book.current.session book.current.generation book.current.active
      (handles book.current.active tip.path) = .ok base) :
    SourceSpine m root base ∧ selectedSequence base = (selectedSequence tip.path).take (cut book.current.active tip.path) := by
  refine ⟨source.current.rewind rewound,?_⟩
  have frames := (sound.current.rewind rewound).2
  have bound := (Atomic.cut_bounds book.current.active tip.path).1
  have common : selectedSequence base = (selectedSequence book.current.active).take (cut book.current.active tip.path) := by
    simp [Selection.sequence,frames,handles,List.reverse_drop,Nat.sub_sub_self bound]
  exact common.trans (take_sequence_eq sound nominated source.registered)

/-- The replay's fresh chronological requests complete the retained original
sequence, while the two independently source-indexed spines determine the
same consensus image. -/
theorem RetainedSettlement.matches {m root book tip base result}
    (source : RetainedSettlement m root book tip)
    (common : selectedSequence base = (selectedSequence tip.path).take (cut book.current.active tip.path))
    (replayed : selectedSequence result = selectedSequence base ++
      (replacement book.current.active tip.path).map requestOriginal)
    (actual : SourceSpine m root result) : Matches result tip.path := by
  have suffix : (replacement book.current.active tip.path).map requestOriginal =
      (selectedSequence tip.path).drop (cut book.current.active tip.path) := by
    simp [replacement,Selection.sequence,requestOriginal,List.map_drop,List.map_map,Function.comp_def]
  have same : selectedSequence result = selectedSequence tip.path := by
    rw [replayed,common,suffix,List.take_append_drop]
  exact ⟨same,actual.consensus source.selected source.unique same⟩

end Zcash.Runtime.NU8Capacity.Selection
