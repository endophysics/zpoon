import Zcash.Validator.Historical

open Zcash.Validator.Historical

private def expect (what : String) (run : IO (Except Error α)) : IO α := do
  let .ok x ← run | throw (IO.userError what)
  return x

private def require (condition : Bool) (what : String) : IO Unit :=
  unless condition do throw (IO.userError what)

private def stopped (h : Handle) (x : Submission) (before : Observation) (what : String) : IO Unit := do
  let after ← expect "observe refused attempt" (observe h)
  require (after.state.tip == before.state.tip && after.state.height == before.state.height &&
    after.rank == before.rank && after.generation == before.generation + 1 &&
    after.revision == before.revision + 1) s!"{what}: wrong returned state"
  require (after.last.any fun d => !d.committed && d.generation == after.generation &&
    d.progress == 0 && d.delivery == .notRequested) s!"{what}: wrong report"
  let .error .stale ← validate h x | throw (IO.userError s!"{what}: consumed submission remained usable")

/-- Compare original H1/H2 with an otherwise unchanged version-3 H1,
clock-deferred H2, and H2 checked against an actual but wrong parent. -/
def main (args : List String) : IO Unit := do
  let [profile, blocks] := args | throw (IO.userError "expected original Sprout profile and blocks directory")
  let raw := fun name => IO.FS.readBinFile (System.FilePath.mk blocks / name)
  let .ok cfg := Config.ofProfile (← IO.FS.readBinFile profile) (.local .legacy)
    | throw (IO.userError "profile")
  let h ← expect "open" (openGenesis {cfg with limits := ⟨.research,0,none⟩} (← raw "0000000000.raw"))
  let root ← expect "root" (current h)
  let one : Input := ⟨← raw "0000000001.raw", 1794911646⟩
  let two : Input := ⟨← raw "0000000002.raw", one.receivedAt⟩
  require ((one.raw.extract 0 4).data == #[4,0,0,0]) "H1 fixture does not have version 4"
  let version3 : Input := {one with raw := ⟨one.raw.data.set! 0 3⟩}
  let bad ← expect "receive wire-representable version-3 H1" (receive h root version3)
  let before ← expect "observe before version" (observe h)
  let .error (.rejected (.prepare (.prepare (.rejected .prepare .headerVersion)))) ← validate h bad
    | throw (IO.userError "version-3 H1 did not reject at header version")
  stopped h bad before "version-3"
  let wrong ← expect "receive H2 against retained H0" (receive h root two)
  let before ← expect "observe before wrong context" (observe h)
  let .error (.selection .wrongContext) ← validate h wrong
    | throw (IO.userError "H2 against H0 did not report wrong context")
  stopped h wrong before "wrong parent"
  let a ← expect "receive original H1" (receive h root one)
  let a ← expect "validate original H1" (validate h a)
  let .ok (header, _) := Zcash.Header.Wire.decodePrefix ⟨two.raw, 0, two.raw.size⟩
    | throw (IO.userError "H2 fixture header")
  let allowance := a.state.profile.consensus.exceptions.localFutureSeconds
  require (allowance < header.time.toNat) "H2 fixture cannot exercise a clock boundary"
  let eligible := {two with receivedAt := header.time.toNat - allowance}
  let early ← expect "receive H2 one second before eligibility"
    (receive h a {two with receivedAt := eligible.receivedAt - 1})
  let before ← expect "observe before clock" (observe h)
  let .error (.deferred .time) ← validate h early | throw (IO.userError "H2 did not defer by receipt time")
  stopped h early before "clock"
  let b ← expect "repeat H2 exactly at eligibility" (receive h a eligible)
  require (b.rank == early.rank) "receipt time retry changed original rank"
  let b ← expect "validate same original H2" (validate h b)
  require (a.source == some one && b.source == some eligible && b.parent == some a.rank && b.state.height == 2)
    "healthy continuation lost the original occurrence"
  let before ← expect "observe checked-but-unpublished H2" (observe h)
  require (before.state.tip == root.state.tip) "checking installed H2"
  let winner ← expect "nominate H2" (nominate h)
  let published ← expect "install H2" (install h winner)
  let after ← expect "observe installed H2" (observe h)
  require (published.committed && published.progress == 2 && published.delivery == .notRequested &&
    published.installed.state.tip == b.state.tip && after.state.tip == b.state.tip &&
    after.generation == published.installed.generation) "healthy H2 publication did not match observation"
  expect "close" (close h)
  IO.println s!"H1 version 3 rejected; H2 wrong context and receipt-time deferred; all three preserved incumbent and retired submissions; same-rank H2 retry published {after.state.tip.displayHex}"
