module

meta import Lean.Elab.Command

public section

namespace Zcash.Runtime.FeesProfile

/-- The base identity excludes the two request-selected research parameters. -/
@[expose] def baseSha256 := "f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e"

private def reviewed : String := include_str "../../../profiles/configured-regtest-nu7.json"

-- Check the literal itself, not a second read of its pathname. This uses the
-- qualification environment's Python standard library only at build time.
run_cmd do
  let digest ← IO.Process.output { cmd := "python3", args := #["-I", "-S", "-c",
    "import hashlib,sys; print(hashlib.sha256(sys.stdin.buffer.read()).hexdigest())"] } (some reviewed)
  unless digest.exitCode == 0 && digest.stdout == baseSha256 ++ "\n" do
    throwError "unreviewed configured-regtest-nu7 base"

/-- Reject even a well-formed replacement before processing requests. Decode
only the pinned literal, never a reopened file or a caller-supplied policy. -/
def loadAt (path : System.FilePath) : IO String := do
  let supplied ← IO.FS.readBinFile path
  unless supplied == reviewed.toUTF8 do
    throw (IO.userError "configured-regtest-nu7 profile identity mismatch")
  return reviewed

def load : IO String := loadAt "../profiles/configured-regtest-nu7.json"

end Zcash.Runtime.FeesProfile
