import Zcash.Validator.Historical.Session
import Zcash.Runtime.Historical.CanonicalKeys

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical
open WorkerReplay WorkerPublication

local macro "historical%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)

local macro "unfoldHistorical " n:ident : tactic => do
  let id := Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
  `(tactic| unfold $id:ident)

/-- A successful public opening at *every* entry world, before making any
assumption about the host store. In particular a subsequent lock, read,
identity comparison or close is not used to justify the returned handle. -/
theorem openGenesis_returns {sdk cfg raw} (source : Opening sdk cfg.profile raw)
    (execution : cfg.execution = .local sdk) (s : World) :
    At (openGenesis cfg raw) s (fun out _ => ∃ h, out = .ok h) := by
  obtain ⟨p,root,u,opened,_⟩ := RawLocalOpening.startLocal_returns_for s Ironwood.LocalDecision.check
    source RawLocalOpening.canonicalKeys
  let c : Controller := ⟨⟨root,[]⟩,0⟩
  let actor : Actor := {controller := c, selection := some ⟨Selection.start c cfg.limits,none⟩}
  let live := RawLive.mk p actor 0 1 0 cfg.sink none
  have total {α : Type} (op : BaseIO α) (w : World) : ∃ a t, op w = .mk a t :=
    ⟨(op w).val, (op w).state, rfl⟩
  obtain ⟨key,v,token⟩ := total (IO.mkRef ()) u
  obtain ⟨cell,t,allocated⟩ := total (Std.Mutex.new (some live)) v
  let h := (historical% Handle.mk) key cell
  have new : (historical% newHandle) live u = .ok h t := by
    unfoldHistorical newHandle
    simp only [bindIO, EST.bind, lifted token, lifted allocated, pureIO, h]
  have started : (liftM (BranchProbe.startLocal Ironwood.LocalDecision.check (.local sdk) cfg.profile raw).toBaseIO :
      IO (Except IO.Error (Except LocalStartupError (Providers × Controller)))) s = .ok (.ok (.ok (p,c))) u := by
    apply lifted
    unfold EIO.toBaseIO
    rw [opened]
  refine ⟨.ok h,t,?_,h,rfl⟩
  unfold openGenesis
  simp only [Nat.not_lt_of_ge source.genesis.size, ↓reduceIte, execution, bindIO, EST.bind, started]
  change (match (historical% newHandle) live u with
    | .ok a w => (pure (.ok a) : IO (Except Error Handle)) w
    | .error e w => EST.Out.error e w) = _
  simp only [new, pureIO]

/-- Real local genesis opening at the selected artifact pins. The caller still
supplies the original bytes, genesis meaning and primitive reference services. -/
theorem openGenesis_canonical {memory : Memory} {sdk cfg raw s}
    (source : Opening sdk cfg.profile raw) (execution : cfg.execution = .local sdk)
    (refs : StartHost) (physical : refs.live 9 s)
    (allocation : ∀ p root t, RawLocalOpening.Opened refs RawLocalOpening.canonicalKeys sdk cfg.profile raw p root t → ReadyToOpen memory cfg p root t) :
    At (openGenesis cfg raw) s (fun out t => ∃ h i root,
      out = .ok h ∧ i.state = root ∧ i.rank = 0 ∧ i.generation = 0 ∧
      LocalHeader.GenesisSource cfg.profile raw root ∧ GenesisDerived cfg.profile root ∧
      Selection.findTip i.book 0 = some ⟨0,⟨root,[]⟩⟩ ∧ (∀ input, i.fresh 0 input) ∧
      i.sink = cfg.sink ∧ i.book.limits = cfg.limits ∧ LiveAt memory sdk root h i t) :=
  (openGenesis_complete_coordinates source execution RawLocalOpening.canonicalKeys refs physical allocation).weaken
    (by rintro _ _ ⟨h,i,root,out,state,rank,gen,opened,derived,hit,fresh,sink,limits,live,_⟩
        exact ⟨h,i,root,out,state,rank,gen,opened,derived,hit,fresh,sink,limits,live⟩)

namespace Session

/-- The initial step of a mixed session does not require the caller to
reconstruct immutable key material. -/
theorem Supply.openGenesis_canonical {memory : Memory} {sdk cfg raw s}
    (source : Opening sdk cfg.profile raw)
    (execution : cfg.execution = .local sdk)
    (refs : StartHost)
    (physical : refs.live 9 s)
    (allocation : ∀ p root t, RawLocalOpening.Opened refs RawLocalOpening.canonicalKeys sdk cfg.profile raw p root t → ReadyToOpen memory cfg p root t) :
    Supply memory sdk s .start (openGenesis cfg raw)
      (fun out next _ => ∃ h i root,
        out = .ok h ∧ i.state = root ∧ i.rank = 0 ∧ i.generation = 0 ∧
        LocalHeader.GenesisSource cfg.profile raw root ∧ GenesisDerived cfg.profile root ∧
        Selection.findTip i.book 0 = some ⟨0,⟨root,[]⟩⟩ ∧
        (∀ input, i.fresh 0 input) ∧ i.sink = cfg.sink ∧ i.book.limits = cfg.limits ∧
        next = .live root h i ∧ RankCoordinates i ∧ i.run.saved = none) :=
  .openGenesis_complete source execution RawLocalOpening.canonicalKeys refs physical allocation

end Session
end Zcash.Validator.Historical.Proofs
