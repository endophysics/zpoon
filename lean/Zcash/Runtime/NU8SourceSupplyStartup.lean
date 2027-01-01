module

public import Zcash.Runtime.NU8SourceSupply
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8PolicyProviders
import all Zcash.Runtime.V7PQDriver
import all Zcash.Runtime.Historical.NoteTree
import all Zcash.Runtime.Historical.ScriptBackend
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8SourceSupply
open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity
open Zcash.Runtime.Historical

private theorem createdTree {s u b} (made : NoteTree.Backend.createLocal s = .ok b u) :
    b.supervision = none := by
  unfold NoteTree.Backend.createLocal at made
  obtain ⟨_,_,_,made⟩ := returned_bind made
  obtain ⟨_,_,_,made⟩ := returned_bind made
  obtain ⟨_,_,_,made⟩ := returned_bind made
  cases made
  rfl

private theorem pqInstalled {s u b} (made : NU8PolicyProviders.setupLocal s = .ok b u) :
    ∃ build, b.legacy.script = Zcash.Validation.Historical.ScriptLocal.combined ∧ b.pq.mode = .local build ∧
      ∃ scriptFile a path readAt bytes, IO.appPath a = .ok path readAt ∧
        IO.FS.readBinFile path readAt = .ok bytes scriptFile ∧
        build = ⟨"lean-bonsai-v1:" ++ WireV7.Transport.encodeHex (Zcash.Primitives.Sha256.hash bytes).val,
          "lean-sha256:" ++ WireV7.Transport.encodeHex (Zcash.Primitives.Sha256.hash bytes).val⟩ := by
  unfold NU8PolicyProviders.setupLocal at made
  obtain ⟨script,a,created,made⟩ := returned_bind made
  obtain ⟨mode,finished,opened,made⟩ := returned_bind made
  unfold V7PQ.fullLocalMode at opened
  obtain ⟨path,readAt,appAt,opened⟩ := returned_bind opened
  obtain ⟨bytes,scriptFile,read,opened⟩ := returned_bind opened
  cases opened
  cases made
  unfold ScriptBackend.Backend.create at created
  obtain ⟨_,_,_,created⟩ := returned_bind created
  obtain ⟨_,_,_,created⟩ := returned_bind created
  cases created
  exact ⟨_,rfl,rfl,_,a,path,readAt,bytes,appAt,read,rfl⟩

/-- The selected profile is produced by opening the *actual* local provider
record, not by guessing a build name, substituting a comparison checker,
or allocating a second owner. In particular both PQ identifiers use the
same executable bytes read by startup. -/
theorem LocalProfile.installed
    {startup check workers frames batchOptions legacy paths keys monitor batch command deadline limits old s p t}
    (made : NU8Acceptance.setupProviders
      (NU8Acceptance.localWorkerOptions startup check workers frames batchOptions legacy)
      paths (some keys) monitor batch command deadline limits old s = .ok p t) :
    ∃ profile : LocalProfile p check, profile.keys = keys ∧ p.workers = workers ∧ p.batch = batch ∧
      ∃ start readAt finish path bytes, IO.appPath start = .ok path readAt ∧
        IO.FS.readBinFile path readAt = .ok bytes finish ∧
        profile.pqBuild = ⟨"lean-bonsai-v1:" ++ WireV7.Transport.encodeHex (Zcash.Primitives.Sha256.hash bytes).val,
          "lean-sha256:" ++ WireV7.Transport.encodeHex (Zcash.Primitives.Sha256.hash bytes).val⟩ := by
  simp only [NU8Acceptance.setupProviders, NU8Acceptance.localWorkerOptions,Option.isSome_some,↓reduceIte] at made
  obtain ⟨scripts,_,opened,made⟩ := returned_bind made
  obtain ⟨sapling,_,allocated,made⟩ := returned_bind made
  obtain ⟨action,_,_,made⟩ := returned_bind made
  obtain ⟨deadlineRef,_,_,made⟩ := returned_bind made
  obtain ⟨shieldedLimits,_,_,made⟩ := returned_bind made
  obtain ⟨oldLimit,_,_,made⟩ := returned_bind made
  obtain ⟨build,script,pq,finish,start,path,readAt,bytes,app,read,identity⟩ := pqInstalled opened
  have noMonitor := createdTree allocated
  cases made
  refine ⟨⟨keys,rfl,script,build,pq,rfl,rfl,rfl,rfl,?_,rfl,noMonitor⟩,rfl,rfl,rfl,
    start,readAt,finish,path,bytes,app,read,identity⟩
  cases startup.config <;> rfl

end Zcash.Runtime.NU8SourceSupply
