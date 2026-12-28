import Lean.Data.Lsp.Ipc
import Lean.Data.Lsp.CodeActions
import Lean.Data.Lsp.InitShutdown

/- Use the pinned server and Lean's own IPC. No editor or language-server installation is needed. -/
open Lean Lsp

private partial def collectVersion (id : Nat) (uri : DocumentUri) (version : Nat) :
    Ipc.IpcM (Array Diagnostic) := do
  Ipc.writeRequest ⟨id, "textDocument/waitForDiagnostics", WaitForDiagnosticsParams.mk uri version⟩
  loop none
where
  loop (current : Option PublishDiagnosticsParams) := do
    match ← Ipc.readMessage with
    | .response response _ =>
      if response == id then
        return current.map (·.diagnostics) |>.getD #[]
      else
        throw (IO.userError s!"unexpected response: {response}")
    | .responseError _ _ message _ => throw (IO.userError message)
    | .notification "textDocument/publishDiagnostics" (some json) =>
      let p : PublishDiagnosticsParams ← IO.ofExcept (fromJson? (toJson json))
      if p.uri == uri && p.version? == some (Int.ofNat version) then
        loop (some (Ipc.mergePublishDiagnosticsParams current p))
      else loop current
    | _ => loop current

private def diagnose (uri : DocumentUri) (version next : Nat) : Ipc.IpcM Nat := do
  let diagnostics ← collectVersion next uri version
  let mut id := next + 1
  -- Sample by severity and any available code/source; resolve on the same saved version.
  let mut seen : Array (Option DiagnosticSeverity × Option DiagnosticCode × Option String) := #[]
  for diagnostic in diagnostics do
    if diagnostic.isSilent?.getD false then continue
    let key := (diagnostic.severity?, diagnostic.code?, diagnostic.source?)
    if seen.contains key then continue
    seen := seen.push key
    let params : CodeActionParams := {
      textDocument := ⟨uri⟩
      range := diagnostic.range
      context := { diagnostics := #[diagnostic] }
    }
    Ipc.writeRequest ⟨id, "textDocument/codeAction", params⟩
    let actions ← Ipc.readResponseAs id (Array CodeAction)
    id := id + 1
    for action in actions.result do
      if action.data?.isNone then continue
      Ipc.writeRequest ⟨id, "codeAction/resolve", action⟩
      let _ ← Ipc.readResponseAs id CodeAction
      id := id + 1
  return id

private def inspect (lake : String) (logDir path : System.FilePath)
    (replacement : Option System.FilePath) : IO Unit := do
  let uri := System.Uri.pathToUri path
  let text ← IO.FS.readFile path
  Ipc.runWith lake #["serve"] do
    let init : InitializeParams := {
      rootUri? := some (System.Uri.pathToUri (← IO.currentDir))
      initializationOptions? := some ⟨none, some ⟨some logDir, none, none⟩⟩
      capabilities := { lean? := some { incrementalDiagnosticSupport? := some true } }
    }
    Ipc.writeRequest ⟨0, "initialize", init⟩
    let _ ← Ipc.readResponseAs 0 InitializeResult
    Ipc.writeNotification ⟨"initialized", InitializedParams.mk⟩
    let opened : LeanDidOpenTextDocumentParams := {
      textDocument := { uri, languageId := "lean", version := 1, text }
      dependencyBuildMode? := some .never
    }
    Ipc.writeNotification ⟨"textDocument/didOpen", opened⟩
    let mut id ← diagnose uri 1 1
    if let some replacement := replacement then
      let text ← IO.FS.readFile replacement
      IO.FS.writeFile path text
      let changed : DidChangeTextDocumentParams := {
        textDocument := { uri, version? := some 2 }
        contentChanges := #[.fullChange text]
      }
      Ipc.writeNotification ⟨"textDocument/didChange", changed⟩
      let saved : DidSaveTextDocumentParams := { textDocument := ⟨uri⟩, text? := some text }
      Ipc.writeNotification ⟨"textDocument/didSave", saved⟩
      id ← diagnose uri 2 id
    Ipc.shutdown id
    unless (← Ipc.waitForExit) == 0 do
      throw (IO.userError "language server failed to shut down")

def main : List String → IO Unit
  | [lake, logDir, source] => inspect lake logDir source none
  | [lake, logDir, source, replacement] => inspect lake logDir source (some replacement)
  | _ => throw (IO.userError "usage: LeanDiagnosticLsp LAKE LOG-DIR SOURCE [SAVED-REPLACEMENT]")
