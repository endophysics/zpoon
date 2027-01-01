module

public import Zcash.Runtime.NU8Reissue
public import Zcash.Runtime.NU8HistoricalPrefixCapacity
public import Zcash.Experimental.NU8.Selection.LiveBook
public import Zcash.Runtime.NU8HistoricalFinishModel
public import Zcash.Validation.Historical.MixedBlockValidationProofs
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

open Zcash.Validation.Historical.MixedBlockValidation (Prepared ReceiptMode Accepted)
open Zcash.Primitives.Historical (Receipt)

/-- The selected schedule matters: local Sapling and Action checks consume
only the residual jobs. A native observation is not substituted for them. -/
inductive HistoricalSource (mode : ReceiptMode) (m : Meaning) (edge : Branch.Edge)
    (localSprout : Bool := false) : Prop where
  | selected {job noteJob sprout}
      (source : Zcash.Validation.Historical.MixedBlockValidation.SourceWith mode m.sha
        Zcash.Primitives.Blake2b256.Model.hash edge.before ⟨edge.source.raw,0,edge.source.raw.size⟩
        edge.source.receivedAt edge.result)
      (picked : HistoricalFinish.sproutFor localSprout edge.result.checked.scope = .ok sprout)
      (computed : HistoricalFinish.model m mode job noteJob edge.result.checked.scope edge.result.receipts sprout =
        .ok edge.result)

/-- Coordinates that must be held fixed on reissuance, not an expected
child or the response to a validator. In particular historical append
receipts are not determined by the block's bytes or timestamp. -/
inductive Recipe where
  | historical (mode : ReceiptMode) (scope : Prepared) (rows : List Receipt) (localSprout : Bool := false)
  | modern (input : ModernSource)

abbrev SourcePlan := Nat → Recipe

/-- A rank designates the original source coordinates, not an issue number.
The operational source supplies the same coordinates on each fresh attempt. -/
inductive SourceStep (m : Meaning) : Recipe → RetainedCore.Phase → Nat → Branch.Input → RetainedCore.Phase → Prop where
  | historical {parent g x result mode localSprout}
      (source : HistoricalSource mode m ⟨g+1,x,parent,result⟩ localSprout) :
      SourceStep m (.historical mode result.checked.scope result.receipts localSprout)
        (.historical parent) g x (.historical result.after)
  | modern {parent g x i trees mmr}
      (source : SourceHistory.Facts m parent.view g x i)
      (canonical : SourceHistory.Canonical m parent.view g x i trees mmr)
      (construction : ConstructibleState m (scope parent.view g x) (i.fill trees mmr)) :
      SourceStep m (.modern (coordinates i)) parent g x (.modern ((i.fill trees mmr).after parent.view))

open Zcash.Validation.Historical Zcash.Primitives in
theorem HistoricalSource.finishSteps {mode m edge localSprout}
    (source : HistoricalSource mode m edge localSprout) :
    ∃ sprout, HistoricalFinish.sproutFor localSprout edge.result.checked.scope = .ok sprout ∧
      MixedBlockValidation.finishFor mode Blake2b256.Model.hash m.sinsemilla m.pedersen
        edge.result.checked.scope edge.result.receipts sprout = .ok edge.result := by
  cases source with
  | selected source picked computed =>
    have note : NoteTreeStaged.Truthful m.sinsemilla (NoteTreeStaged.idealExchange m.sinsemilla) := by
      intro request replies same row mem echo
      cases Except.ok.inj same
      simp only [List.mem_singleton] at mem
      cases mem
      rfl
    have sapling : SaplingTreeStaged.Truthful m.pedersen (SaplingTreeStaged.idealExchange m.pedersen) := by
      intro request replies same row mem echo
      cases Except.ok.inj same
      simp only [List.mem_singleton] at mem
      cases mem
      rfl
    exact ⟨_, picked, MixedBlockValidation.finishForM_success_truthful mode Blake2b256.Model.hash
      ConcreteBlake.exchange ConcreteBlake.exchange_truth ConcreteBlake.historyExchange ConcreteBlake.history_truth
      _ note _ sapling _ _ _ _ _ computed⟩

open Zcash.Validation.Historical Zcash.Primitives in
theorem HistoricalSource.finish {mode m edge localSprout}
    (source : HistoricalSource mode m edge localSprout) :
    (HistoricalFinish.sproutFor localSprout edge.result.checked.scope >>= fun sprout =>
      MixedBlockValidation.finishFor mode Blake2b256.Model.hash m.sinsemilla m.pedersen
        edge.result.checked.scope edge.result.receipts sprout) = .ok edge.result := by
  obtain ⟨sprout, picked, done⟩ := source.finishSteps
  simpa only [picked, bind, Except.bind] using done

/-- Fresh transport jobs need not agree. The rank fixes the actual ordered
receipt vector in the old phase. In the new phase, the prescription is
an input only: derive tree and history equality at the common parent. -/
theorem SourceStep.determined {m parent g h x a b left right}
    (first : SourceStep m left parent g x a) (second : SourceStep m right parent h x b)
    (same : left = right) : a = b := by
  cases first with
  | @historical _ _ _ result mode localSprout old =>
    cases second with
    | historical other =>
      obtain ⟨rfl,scopeEq,rows,rfl⟩ := Recipe.historical.inj same
      have check := old.finish
      dsimp only at scopeEq rows check
      rw [scopeEq,rows] at check
      exact congrArg (fun r : Accepted => RetainedCore.Phase.historical r.after)
        (Except.ok.inj (check.symm.trans other.finish))
    | modern => cases same
  | @modern parent _ _ i trees mmr source canonical constructed =>
    cases second with
    | historical => cases same
    | @modern _ _ _ j otherTrees otherMmr source' canonical' constructed' =>
      exact congrArg RetainedCore.Phase.modern
        (after_reissue (Recipe.modern.inj same) canonical constructed constructed')

/-- Changing only a frontier changes the ranked source even when the
original raw block and both receipt job lists are identical. -/
theorem Recipe.frontier_separates {mode mode' scope scope'} {rows rows' : List Receipt} {i : Nat}
    (different : (rows[i]? : Option Receipt).bind (·.sproutFrontier) ≠
      (rows'[i]? : Option Receipt).bind (·.sproutFrontier)) :
    Recipe.historical mode scope rows ≠ .historical mode' scope' rows' := by
  intro eq
  exact different (congrArg (fun rs : List Receipt => rs[i]?.bind (·.sproutFrontier))
    (Recipe.historical.inj eq).2.2.1)

/-- Source annotations on the retained stack, not a replay or an authorization
certificate. Each frame links the input and the actual before-image. -/
inductive SourceSpine (m : Meaning) (recipes : SourcePlan) (root : Branch.Path) : Path → Prop where
  | start : SourceSpine m recipes root ⟨⟨root,[]⟩,[]⟩
  | next {p f image} (prior : SourceSpine m recipes root p) (before : f.before = p.image)
      (source : SourceStep m (recipes f.request.rank) p.image.phase f.generation f.request.block.source image.phase) :
      SourceSpine m recipes root ⟨image,f :: p.frames⟩

/-- Read the newest modern install at its original ranked occurrence and
actual before-image. The stated assessment is the independent source
relation, not another successful run or an output supplied by the book. -/
theorem SourceSpine.latestLedger {m recipes root path child} (spine : SourceSpine m recipes root path)
    (phase : path.image.phase = .modern child) :
    ∃ (frame : Frame) (earlier : List Frame) (i : SourceHistory.Input),
      path.frames = frame :: earlier ∧ recipes frame.request.rank = .modern (coordinates i) ∧
      SourceHistory.Facts m frame.before.phase.view frame.generation frame.request.block.source i ∧
      Coins.AssessmentSource frame.before.phase.view.profile frame.before.phase.view.parent.economics
        i.proposal.economics.funding i.proposal.rows i.proposal.economics ∧
      child.balances = i.proposal.economics.after ∧
      child.nsmValueBalance = i.proposal.economics.change.child := by
  cases spine with
  | start => simp [Image.phase] at phase
  | @next prior frame image old before step =>
    rw [phase] at step
    generalize rankEq : recipes frame.request.rank = recipe at step
    generalize parentEq : prior.image.phase = parent at step
    cases step with
    | @modern _ _ _ i trees mmr source _ _ =>
      refine ⟨frame,prior.frames,i,rfl,rankEq,?_,?_,source.resolution.ledger (x := i.fill trees mmr)⟩
      · simpa only [before,parentEq] using source
      · rw [before,parentEq]
        simpa only [Authorization.normalize, resolutionRequest, source.resolution.profile, scope] using
          source.resolution.coins.assessment

/-- A historical frame's source action follows from the observation for the
actual indexed check, with the old phase preserved by historical dispatch. -/
theorem SourceSpine.historical {m recipes root c x mode localSprout}
    (prior : SourceSpine m recipes root c.active) (lane : route c.active.image = .ok .historical)
    (ok : Branch.Checked (historicalParent c) x.block)
    (seen : HistoricalSource mode m (Branch.recorded ok) localSprout)
    (indexed : recipes x.rank = .historical mode ok.result.checked.scope ok.result.receipts localSprout) :
    SourceSpine m recipes root ⟨⟨(Branch.install ok).active,[]⟩,before c x :: c.active.frames⟩ := by
  apply SourceSpine.next prior rfl
  change SourceStep m (recipes x.rank) c.active.image.phase c.generation x.block.source (.historical ok.result.after)
  have old := (route_old lane).1
  rw [Image.phase,old,indexed]
  exact .historical seen

theorem SourceSpine.rewind {m recipes root session generation p base keys} (source : SourceSpine m recipes root p)
    (cut : rewind session generation p keys = .ok base) : SourceSpine m recipes root base ∧ base.frames = p.frames.drop keys.length := by
  induction keys generalizing p with
  | nil => cases cut; exact ⟨source,rfl⟩
  | cons key keys ih =>
    cases source with
    | start => simp [Selection.rewind, Zcash.Chain.Retained.rewind, pop] at cut
    | @next p f image prior before step =>
      by_cases good : f.session = session ∧ f.generation < generation ∧ f.request.rank = key
      · have step := ih prior (by simpa [Selection.rewind, Zcash.Chain.Retained.rewind, pop, good, before] using cut)
        exact step
      · simp [Selection.rewind, Zcash.Chain.Retained.rewind, pop, good] at cut

def requestOriginal (x : Request) : Nat × Branch.Input := (x.rank,x.block.source)

theorem sequence_install {c x} (ok : Checked c x) :
    selectedSequence (install ok).active = selectedSequence c.active ++ [requestOriginal x] := by
  simp [Selection.sequence,install,before,requestOriginal]

private theorem sequence_next (p : Path) (f : Frame) (image : Image) :
    selectedSequence ⟨image,f :: p.frames⟩ = selectedSequence p ++ [requestOriginal f.request] := by
  simp [Selection.sequence,requestOriginal]

theorem SourceSpine.consensus {m recipes root a b} (left : SourceSpine m recipes root a)
    (right : SourceSpine m recipes root b)
    (same : selectedSequence a = selectedSequence b) : a.image.phase = b.image.phase := by
  induction left generalizing b with
  | start =>
    cases right with
    | start => rfl
    | next _ _ _ => simp [Selection.sequence] at same
  | @next p f image prior before step ih =>
    cases right with
    | start => simp [Selection.sequence] at same
    | @next q k next earlier before' step' =>
      have eq := congrArg List.reverse same
      simp only [sequence_next,List.reverse_append,List.reverse_singleton,List.singleton_append,
        List.cons.injEq,requestOriginal,Prod.mk.injEq] at eq
      have parent := ih earlier (List.reverse_inj.mp eq.2)
      rw [← parent, ← eq.1.2] at step'
      exact step.determined step' (congrArg recipes eq.1.1)

open Zcash.Experimental.NU8.Parallel.SpendBatch (OwnedEntry)

/-- The retained occurrence is checked at its own schedule. Neither the
native full job list nor any future replay is required of prior local tips. -/
inductive RetainedPath (m : Meaning) (recipes : SourcePlan) (root : Branch.Path) (paid : OwnedEntry → Prop)
    (session : Nat) : Path → Prop where
  | start : RetainedPath m recipes root paid session ⟨⟨root,[]⟩,[]⟩
  | historical {p g x mode localSprout} (prior : RetainedPath m recipes root paid session p)
      (ok : Checked ⟨p,g,session⟩ x) (old : Branch.Checked (historicalParent ⟨p,g,session⟩) x.block)
      (lane : route p.image = .ok .historical) (image : ok.image = ⟨(Branch.install old).active,[]⟩)
      (seen : HistoricalSource mode m (Branch.recorded old) localSprout)
      (indexed : recipes x.rank = .historical mode old.result.checked.scope old.result.receipts localSprout) :
      RetainedPath m recipes root paid session (install ok).active
  | modern {p g x} (prior : RetainedPath m recipes root paid session p)
      (ok : Checked ⟨p,g,session⟩ x) (next : Ready (modernScope ⟨p,g,session⟩ x))
      (lane : route p.image = .ok .activation ∨ route p.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true) (image : ok.image = extend p.image g x.block.source next)
      (charge : ∀ entry ∈ next.assurance.entries, paid entry)
      (source : SourceStep m (recipes x.rank) p.image.phase g x.block.source (.modern next.after)) :
      RetainedPath m recipes root paid session (install ok).active

theorem RetainedPath.spine {m recipes root paid session p} (h : RetainedPath m recipes root paid session p) :
    SourceSpine m recipes root p := by
  induction h with
  | start => exact .start
  | historical _ ok old lane image seen indexed ih =>
    change SourceSpine m recipes root ⟨ok.image,_⟩
    rw [image]
    exact ih.historical lane old seen indexed
  | modern _ ok next lane empty image charge source ih =>
    exact .next ih rfl (by change SourceStep m _ _ _ _ ok.image.phase; rw [image]; exact source)

theorem RetainedPath.paid {m recipes root paid session p} (h : RetainedPath m recipes root paid session p) :
    ∀ entry ∈ p.image.batchEntries, paid entry := by
  induction h with
  | start => simp [Image.batchEntries]
  | historical _ ok old lane image seen indexed ih =>
    change ∀ entry ∈ ok.image.batchEntries, paid entry
    simp [image,Image.batchEntries]
  | modern _ ok next lane empty image charge source ih =>
    change ∀ entry ∈ ok.image.batchEntries, paid entry
    rw [image]
    intro entry mem
    exact (List.mem_append.mp mem).elim (charge entry) (ih entry)

/-- The append-only reception journal supplies keys, not a second proof
of the immutable prefix using a different authorization schedule. -/
structure JournalKeys (s : Zcash.Chain.Historical.Selection.Book) : Prop where
  rankUnique : ∀ r a b, (r,a) ∈ s.notices → (r,b) ∈ s.notices → a = b
  keyUnique : ∀ r a q b, (r,a) ∈ s.notices → (q,b) ∈ s.notices → a.key = b.key → r = q
  ranksNodup : (s.notices.map Prod.fst).Nodup
  keysNodup : (s.notices.map (fun entry => entry.2.key)).Nodup

/-- The immutable prefix is the one returned by selected startup. This
also admits a prefix containing locally checked, omitted receipt slots. -/
structure RetainedBook (m : Meaning) (recipes : SourcePlan) (root : Branch.Path) (paid : OwnedEntry → Prop)
    (book : Book) : Prop where
  rootHistory : ∃ mode setup lines replay, HistoricalReplay m mode setup lines replay ∧ replay.controller.active = root
  journal : JournalKeys book.journal
  current : RetainedPath m recipes root paid book.current.session book.current.active
  rootMember : (⟨0,⟨⟨root,[]⟩,[]⟩⟩ : Tip) ∈ book.tips
  valid : ∀ tip ∈ book.tips, RetainedPath m recipes root paid book.current.session tip.path
  unique : ∀ a ∈ book.tips, ∀ b ∈ book.tips, a.rank = b.rank → a = b
  origin : ∀ tip ∈ book.tips, tip.rank ≠ 0 → ∃ n parent,
    (tip.rank,n) ∈ book.journal.notices ∧ parent ∈ book.tips ∧ parent.rank = n.parent ∧
    ∃ (g : Nat) (x : Request) (ok : Checked ⟨parent.path,g,book.current.session⟩ x),
      x.rank = tip.rank ∧ Zcash.Chain.Historical.Selection.AttemptFor n x.block.source ∧ tip.path = (install ok).active

/-- Initialization uses the selected replay itself. It does not reinterpret
its receipt vectors as native or request any new authorization. -/
theorem RetainedBook.started {m mode setup lines replay} (recipes : SourcePlan) (paid : OwnedEntry → Prop)
    (session : Nat) (limits : Zcash.Chain.Historical.Selection.Limits)
    (checked : HistoricalReplay m mode setup lines replay) :
    RetainedBook m recipes replay.controller.active paid (start replay.controller session limits) := by
  refine ⟨⟨mode,setup,lines,replay,checked,rfl⟩,⟨?_,?_,?_,?_⟩,.start,?_,?_,?_,?_⟩
  · simp [start,Zcash.Chain.Historical.Selection.start]
  · simp [start,Zcash.Chain.Historical.Selection.start]
  · simp [start,Zcash.Chain.Historical.Selection.start]
  · simp [start,Zcash.Chain.Historical.Selection.start]
  · exact .head _
  · intro tip member
    simp only [start,List.mem_singleton] at member
    subst tip
    exact .start
  · simp [start]
  · simp [start]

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

private theorem RegisteredInput.unique {m recipes root paid book parent a b} (sound : RetainedBook m recipes root paid book)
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

private theorem RegisteredInputs.unique {m recipes root paid book parent a b} (sound : RetainedBook m recipes root paid book)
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

private theorem winner_registered {m recipes root paid book} (sound : RetainedBook m recipes root paid book)
    (tip : Tip) (mem : tip ∈ book.tips) : RegisteredInputs book 0 (selectedSequence tip.path) := by
  by_cases zero : tip.rank = 0
  · have eq := sound.unique tip mem ⟨0,⟨⟨root,[]⟩,[]⟩⟩ sound.rootMember zero
    rw [eq]
    exact .nil
  · obtain ⟨notice,parent,observed,known,rank,g,x,ok,xRank,attempt,installed⟩ := sound.origin tip mem zero
    rw [installed,sequence_install]
    apply (winner_registered sound parent known).snoc
    have last : ((selectedSequence parent.path).getLast?.map Prod.fst).getD 0 = parent.rank := by
      by_cases parentRoot : parent.rank = 0
      · have eq := sound.unique parent known ⟨0,⟨⟨root,[]⟩,[]⟩⟩ sound.rootMember parentRoot
        rw [eq]; rfl
      · obtain ⟨_,_,_,_,_,_,y,r,yRank,_,child⟩ := sound.origin parent known parentRoot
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
structure RetainedSettlement (m : Meaning) (recipes : SourcePlan) (root : Branch.Path) (book : Book) (tip : Tip) : Prop where
  current : SourceSpine m recipes root book.current.active
  selected : SourceSpine m recipes root tip.path
  registered : RegisteredInputs book 0 (selectedSequence book.current.active)

private theorem nominee_in_tips {book tip} (nominated : nominate book = .ok tip) : tip ∈ book.tips :=
  (Registry.eligible_iff.mp (Zcash.Chain.Historical.Selection.choose_best
    (work := score) (rank := Tip.rank) (xs := eligible book) (Registry.nomination nominated).1).1).1

/-- The selected and current spines follow the retained registry without
assuming global determinism of any historical receipt provider. -/
theorem RetainedSettlement.ofHistory {m recipes root paid book tip}
    (sound : RetainedBook m recipes root paid book) (nominated : nominate book = .ok tip)
    (registered : RegisteredInputs book 0 (selectedSequence book.current.active)) :
    RetainedSettlement m recipes root book tip :=
  ⟨sound.current.spine, (sound.valid tip (nominee_in_tips nominated)).spine, registered⟩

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
theorem RegisteredInputs.installed {m recipes root paid book tip next}
    (sound : RetainedBook m recipes root paid book) (nominated : nominate book = .ok tip)
    (agrees : Matches next.current.active tip.path)
    (journal : next.journal = book.journal) (tips : next.tips = book.tips) :
    RegisteredInputs next 0 (selectedSequence next.current.active) :=
  agrees.1.symm ▸ (winner_registered sound tip (nominee_in_tips nominated)).rebook journal tips

private theorem take_sequence_eq {m recipes root paid book tip} (sound : RetainedBook m recipes root paid book)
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
theorem RetainedSettlement.rewind {m recipes root paid book tip base}
    (source : RetainedSettlement m recipes root book tip) (sound : RetainedBook m recipes root paid book)
    (nominated : nominate book = .ok tip)
    (rewound : rewind book.current.session book.current.generation book.current.active
      (handles book.current.active tip.path) = .ok base) :
    SourceSpine m recipes root base ∧ selectedSequence base = (selectedSequence tip.path).take (cut book.current.active tip.path) := by
  obtain ⟨prior,frames⟩ := source.current.rewind rewound
  refine ⟨prior,?_⟩
  have bound := (Atomic.cut_bounds book.current.active tip.path).1
  have common : selectedSequence base = (selectedSequence book.current.active).take (cut book.current.active tip.path) := by
    simp [Selection.sequence,frames,handles,List.reverse_drop,Nat.sub_sub_self bound]
  exact common.trans (take_sequence_eq sound nominated source.registered)

/-- The replay's fresh chronological requests complete the retained original
sequence, while the two independently source-indexed spines determine the
same consensus image. -/
theorem RetainedSettlement.matches {m recipes root book tip base result}
    (source : RetainedSettlement m recipes root book tip)
    (common : selectedSequence base = (selectedSequence tip.path).take (cut book.current.active tip.path))
    (replayed : selectedSequence result = selectedSequence base ++
      (replacement book.current.active tip.path).map requestOriginal)
    (actual : SourceSpine m recipes root result) : Matches result tip.path := by
  have suffix : (replacement book.current.active tip.path).map requestOriginal =
      (selectedSequence tip.path).drop (cut book.current.active tip.path) := by
    simp [replacement,Selection.sequence,requestOriginal,List.map_drop,List.map_map,Function.comp_def]
  have same : selectedSequence result = selectedSequence tip.path := by
    rw [replayed,common,suffix,List.take_append_drop]
  refine ⟨same,?_⟩
  rw [actual.consensus source.selected same]
  exact .refl _

end Zcash.Runtime.NU8Capacity.Selection
