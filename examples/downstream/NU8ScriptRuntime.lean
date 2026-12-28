module

public import Zcash.Runtime.NU8ScriptInstalledPublication

namespace NU8ScriptRuntime

open Zcash.Experimental.NU8 Acceptance Authorization ShieldedState
open Zcash.Experimental.NU8.Selection hiding Checked
open Zcash.Experimental.NU8.Acceptance.ScriptLocal
open Zcash.Experimental.NU8.Authorization.ScriptLocal
open Zcash.Pools.Transparent.Script hiding Mode
open Zcash.Runtime.NU8ScriptInstalled
open Zcash.Runtime.NU8RedJubjub (productionAttempt productionValidators)
open Zcash.Validation.Historical

/-- Supply unrelated meanings for the precise header, trees and collector
return of this attempt. There is no law over other answers for the child. -/
public theorem attempt {m p session traces q out s t} (production : Production p)
    (profile : p.scripts.legacy.script = Mode.combined.profile)
    (ran : productionAttempt p session traces q s = .ok (.ok out) t)
    (before : Fidelity (meaning .combined m) q.before)
    (sha : m.sha = Zcash.Primitives.Sha256.Model.hash)
    (laws : let h := returnedChecked production profile ran
      (∀ owner, h.reply = .result owner true → m.equihash owner) ∧
      Trees.construct m.pedersen m.sinsemilla h.work.effects.inputs = .ok h.trees ∧
      (Returned (h.collector.run p session h.candidate h.work.plan) (.ok h.answers) →
        OtherEvidence m p.scripts.pq.identity h.work.plan h.answers)) :
    let h := returnedChecked production profile ran
    Transition (meaning .combined m) q out.after p.scripts.pq.identity
      h.candidate h.work h.answers h.auth h.trees h.mmr := by
  obtain ⟨header,trees,collect⟩ := laws
  exact attempt_installed_combined production profile ran before
    ⟨sha,header,fun _ => trees,collect (returnedChecked production profile ran).collector_returned⟩

/-- Laws along the fresh replay suffice both to certify the replacement and
to inspect the private child installed at one selected original occurrence. -/
public theorem replacement {m old p traces memo book budget first xs next x n}
    (replayed : CheckedReplay (@install) (fun c x ok => PublishedEdge .combined p
      (productionValidators old p traces memo book budget) traces c x ok.image) first xs next)
    (historical : old.script = Zcash.Validation.Historical.ScriptLocal.combined)
    (laws : replayed.Along (fun _ _ _ edge => edge.Parent m ∧ edge.Residual m))
    (found : xs[n]? = some x) :
    Replayed (@install) (fun c x ok => CombinedEdge m p traces c x ok.image) first xs next ∧
    ∃ (c : Controller) (ok : Selection.Checked c x)
      (edge : PublishedEdge .combined p (productionValidators old p traces memo book budget) traces c x ok.image),
      c.session = first.session ∧ c.generation = first.generation + n ∧ edge.Parent m ∧ edge.Residual m := by
  refine ⟨replay_combined_meaning replayed historical ?_ ?_,replayed_at replayed found laws⟩
  · clear found
    induction replayed with
    | nil => trivial
    | cons _ _ _ ih => exact ⟨laws.1.1, ih laws.2⟩
  · clear found
    induction replayed with
    | nil => trivial
    | cons _ _ _ ih => exact ⟨laws.1.2, ih laws.2⟩

/-- A successful publication exposes its fresh replay before the caller
supplies laws. Prefix and registry certificates are not inferred from IO. -/
public theorem publication {m old p traces memo book budget key out} (production : Production p)
    (profile : p.scripts.legacy.script = Mode.combined.profile)
    (ran : Returned (publishM (productionValidators old p traces memo book budget) book key) out)
    (success : out.status = .published) (historical : old.script = ScriptLocal.combined) :
    ∃ tip base next, ∃ (replayed : CheckedReplay (@install) (fun c x ok => PublishedEdge .combined p
        (productionValidators old p traces memo book budget) traces c x ok.image)
      ⟨base,book.current.generation,book.current.session⟩ (Selection.replacement book.current.active tip.path) next),
      winner book = some tip ∧ key = ticket book tip ∧ Matches out.book.current.active tip.path ∧
      (replayed.Along (fun _ _ _ edge => edge.Parent m) →
        replayed.Along (fun _ _ _ edge => edge.Residual m) →
        Replayed (@install) (fun c x ok => CombinedEdge m p traces c x ok.image)
          ⟨base,book.current.generation,book.current.session⟩ (Selection.replacement book.current.active tip.path) next) := by
  obtain ⟨tip,base,next,selected,owner,_,⟨replayed⟩,_,matched,_⟩ := publication_checked production profile ran success
  exact ⟨tip,base,next,replayed,selected,owner,matched,replay_combined_meaning replayed historical⟩

/-- Likewise, on an explicit retained replacement, only the returned modern
edges need residual meaning, in order against their own entering parents. -/
public theorem retained {m p session traces c keys xs out} (production : Production p)
    (profile : p.scripts.legacy.script = Mode.combined.profile)
    (ran : Returned (Retained.switchM (productionAttempt p session traces) c keys xs) out)
    (success : out.failure = none) :
    ∃ base next, ∃ (replayed : CheckedReplay (@RetainedCore.install)
        (fun c x ok => Checked .combined p session traces (scope c.active.state.view c.generation x) ok)
        ⟨base,c.generation,c.session⟩ xs next),
      Retained.rewind c keys = .ok base ∧
      out.published = (if xs.isEmpty then RetainedCore.retire next else next) ∧
      (replayed.Along (fun c x _ h =>
          Fidelity (meaning .combined m) (scope c.active.state.view c.generation x).before ∧ OtherLaws m h) →
        Replayed (@RetainedCore.install)
          (fun c x ok => ∃ h : Checked .combined p session traces (scope c.active.state.view c.generation x) ok,
            Transition (meaning .combined m) (scope c.active.state.view c.generation x) ok.after p.scripts.pq.identity
              h.candidate h.work h.answers h.auth h.trees h.mmr)
          ⟨base,c.generation,c.session⟩ xs next) := by
  obtain ⟨base,next,cut,⟨replayed⟩,published,_⟩ := retained_checked production profile ran success
  exact ⟨base,next,replayed,cut,published,fun laws =>
    replayed.consequence laws (fun _ _ _ h localLaws => ⟨h,h.installed_combined localLaws.1 localLaws.2⟩)⟩

/-- On the selected modern child, inspect a reached V7 hash at its original
transaction and input indices, keeping the resolved coin's provenance. -/
public theorem selectedHash {m p v traces c x image child} (edge : PublishedEdge .combined p v traces c x image)
    (phase : image.phase = .modern child) (parent : Fidelity (meaning .combined m) (modernScope c x).before)
    (other : edge.Residual m) :
    ∃ (ok : Ready (modernScope c x)) (h : Checked .combined p c.session traces (modernScope c x) ok),
      image = extend c.active.image c.generation x.block.source ok ∧
      ∀ {j i n : Nat} {tx row view roots bundle input site bytes output},
        h.candidate.prepared.block.view.transactions[j]? = some (.v7 tx) →
        h.candidate.prepared.proposal.rows[j]? = some row → row.frame.body = .modern view roots →
        view.transparent = some bundle → bundle.body.effects.inputs[i]? = some input →
        ∃ record spent, h.answers.scripts.legacy.records[Legacy.offset h.candidate.prepared.proposal j + i]? = some record ∧
          SpentFrom (modernScope c x) h.candidate row spent ∧
          (record.events[n]? = some (VM.Event.hash site .hash160 bytes output) →
            output = ScriptHashes.model .hash160 bytes ∧ bytes.size ≤ 520) := by
  obtain ⟨ok,h,extended,step⟩ := edge.installed_combined phase parent other
  refine ⟨ok,h,extended,?_⟩
  intro j i n tx row view roots bundle input site bytes output atTx atRow body present atInput
  obtain ⟨_,_,record,_,spent,_,_,atRecord,source,_,_,_,_,origin⟩ := v7_input step atTx atRow body present atInput
  exact ⟨record,spent,atRecord,origin,fun hit =>
    let readback := source.hash (by decide) hit
    ⟨readback.1,readback.2.1⟩⟩

end NU8ScriptRuntime
