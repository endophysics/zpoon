import Zcash.Validator.NU8
import Tests.NU8ValidatorOutcomes

/-! Typed runtime controls on the original campaign inputs. From `lean/`,
run `lake env lean --run ../tools/NU8ValidatorControls.lean MODE GENESIS INPUTS`.
`smoke`, `outcomes` and `activation` use the Wave 4 `v7-activation/inputs` directory;
`charged` uses `v7-local/inputs/legacy` and a fourth argument naming the
mined local Action controls directory. `GENESIS` is the Wave 9 raw genesis.
No captured receipts or consensus-verdict services are supplied. -/

open Lean Zcash.Validator.NU8

private def failAt (label detail : String) : IO α :=
  throw (IO.userError s!"{label}: {detail}")

private def ensure (label : String) (p : Prop) [Decidable p] : IO Unit :=
  unless p do failAt label "assertion failed"

private def describe (e : Error) : String := s!"{e.category.code}: {e.code}"

private def call (label : String) (action : IO (Except Error α)) : IO α := do
  match ← action with
  | .ok value => return value
  | .error e => failAt label (describe e)

private def refused (label : String) (test : Error → Bool) (action : IO (Except Error α)) : IO Unit := do
  match ← action with
  | .error e => unless test e do failAt label (describe e)
  | .ok _ => failAt label "unexpected success"

private def isStale : Error → Bool | .stale => true | _ => false
private def isClosed : Error → Bool | .closed => true | _ => false
private def isQuota : Error → Bool | .quota _ => true | _ => false
private def isUnknownRank : Error → Bool | .selection .unknownParent => true | _ => false

private def noCommit (label : String) (p : Publication) (test : Error → Bool) (progress := 0) : IO Unit := do
  ensure label (p.committed = false ∧ p.progress = progress)
  let some e := p.refusal | failAt label "missing refusal"
  unless test e do failAt label (describe e)

private def sameInstalled (label : String) (a b : Observation) : IO Unit :=
  ensure label (a.rank = b.rank ∧ a.state.ConsensusEq b.state)

private def phaseAt (p : Phase) (height : Nat) (modern : Bool) : Prop :=
  match p with
  | .historical s => s.height = height ∧ modern = false
  | .modern s => s.height = height ∧ modern = true

private instance (p : Phase) (height : Nat) (modern : Bool) : Decidable (phaseAt p height modern) := by
  cases p <;> unfold phaseAt <;> infer_instance

private def tipHex : Phase → String
  | .historical s => s.tip.displayHex
  | .modern s => s.tip.displayHex

private def release (h : Handle) : IO Unit := do
  match ← close h with
  | .ok () | .error .closed => pure ()
  | .error e => failAt "close" (describe e)

private def releaseCut (cut : CheckedCut) : IO Unit := do
  match ← cut.close with
  | .ok () | .error .stale => pure ()
  | .error e => failAt "dispose cut" (describe e)

private def withGenesis (config : Config) (raw : ByteArray) (use : Handle → IO α) : IO α := do
  let h ← call "open raw genesis" (openGenesis config raw)
  try use h finally release h

private structure Original where
  raw : ByteArray
  receivedAt : Nat

private def asciiNibble (x : UInt8) : Except String UInt8 := do
  if x ≥ 48 && x ≤ 57 then return x - 48
  if x ≥ 97 && x ≤ 102 then return x - 87
  throw "non-hex fixture byte"

private def hexBytes (s : String) : Except String ByteArray := do
  let hex := s.toUTF8
  unless hex.size % 2 = 0 do throw "odd sourceHex size"
  let mut raw := ByteArray.emptyWithCapacity (hex.size / 2)
  for i in [:hex.size / 2] do
    let hi ← asciiNibble hex[2*i]!
    let lo ← asciiNibble hex[2*i+1]!
    raw := raw.push (hi * 16 + lo)
  return raw

private def tapeRow (line : String) (generation : Nat) : Except String Original := do
  let row ← Json.parse line
  unless (← row.getObjValAs? String "op") = "advance" &&
      (← row.getObjValAs? Nat "generation") = generation do throw "out-of-order fixture row"
  let #[block] ← (← row.getObjVal? "blocks").getArr? | throw "expected one original per row"
  let request ← block.getObjVal? "request"
  return ⟨← hexBytes (← request.getObjValAs? String "sourceHex"), ← block.getObjValAs? Nat "receivedAt"⟩

private def readOriginal (file : IO.FS.Handle) (height : Nat) : IO Original := do
  let line ← file.getLine
  match tapeRow line (height - 1) with
  | .ok x => return x
  | .error why => failAt s!"fixture at H{height}" why

private def rawOriginal (path : System.FilePath) : IO Original := do
  let raw ← IO.FS.readBinFile path
  ensure s!"header in {path}" (104 ≤ raw.size)
  -- The raw-only modern fixture uses its original header time as receipt time.
  let mut time := 0
  for i in [:4] do
    time := time + (raw[100+i]!.toNat <<< (8*i))
  return ⟨raw, time⟩

private def submit (h : Handle) (parent : Retained) (x : Original) : IO Submission :=
  call "receive" (receive h parent ⟨x.raw, x.receivedAt⟩)

private def checkSource (label : String) (tip parent : Retained) (x : Original) : IO Unit := do
  ensure label (tip.parent = some parent.rank)
  let some source := tip.source | failAt label "missing retained original"
  ensure label (source.raw = x.raw ∧ source.receivedAt = x.receivedAt)

private def admit (h : Handle) (parent : Retained) (x : Original) (height : Nat)
    (modern : Bool := false) : IO Retained := do
  let label := s!"validate H{height}"
  let input ← submit h parent x
  let tip ← call label (validate h input)
  checkSource label tip parent x
  ensure label (phaseAt tip.state height modern)
  return tip

private def tape (h : Handle) (parent : Retained) (path : System.FilePath) (first last : Nat) : IO Retained :=
  IO.FS.withFile path .read fun file => do
    let mut tip := parent
    for height in [first:last+1] do
      tip ← admit h tip (← readOriginal file height) height
    return tip

private def nomination (h : Handle) (winner : Retained) (cut count : Nat) : IO Ticket := do
  let ticket ← call "nominate" (nominate h)
  ensure "nominated rank, cut, and replay length"
    (ticket.rank = winner.rank ∧ ticket.commonHeight = cut ∧ ticket.required = count)
  return ticket

private def published (h : Handle) (t : Ticket) (winner : Retained) : IO Observation := do
  let p ← call "install" (install h t)
  if let some e := p.refusal then failAt "install" (describe e)
  ensure "commit exact checked winner" (p.committed = true ∧ p.progress = t.required ∧
    p.installed.rank = winner.rank ∧ p.installed.state.ConsensusEq winner.state)
  return p.installed

private def smoke (config : Config) (raw : ByteArray) (root : System.FilePath) : IO Unit := do
  let project := Zcash.Runtime.NU8Acceptance.modernCause
  let wire := project (.malformed (.block (.transaction 3 (.v7 ⟨.field .nonCanonical, 25⟩))))
  let duplicate := project (.rejected (.inventory (.duplicate .ironwood)))
  let missing := project (.rejected (.resolver (.input 2 1 .missing)))
  let subsidy := project (.rejected (.resolver (.coinbase 0 .subsidy)))
  ensure "malformed transaction ordinal" ((wire.getObjValAs? Nat "txIndex").toOption = some 3)
  ensure "duplicate nullifier pool" ((duplicate.getObjValAs? String "pool").toOption = some "ironwood" ∧
    (duplicate.getObjVal? "revision").toOption.isNone)
  ensure "resolution site" ((missing.getObjValAs? String "code").toOption = some "missing-input" ∧
    (missing.getObjValAs? Nat "txIndex").toOption = some 2 ∧
    (missing.getObjValAs? Nat "itemIndex").toOption = some 1 ∧
    (subsidy.getObjValAs? String "code").toOption = some "subsidy")
  refused "malformed profile bytes" (fun | .malformed .transport _ => true | _ => false)
    (openGenesis {config with profile := ByteArray.empty} raw)
  let oversize := ByteArray.mk (Array.replicate (Zcash.Types.maxBlockBytes + 1) 0)
  refused "oversize genesis" (fun | .malformed .caller _ => true | _ => false) (openGenesis config oversize)
  refused "truncated genesis" (fun | .genesis _ => true | _ => false)
    (openGenesis config (raw.extract 0 (raw.size - 1)))
  let (x1, x2) ← IO.FS.withFile (root / "replay.jsonl") .read fun file =>
    return (← readOriginal file 1, ← readOriginal file 2)
  withGenesis config raw fun h => do
    let initial ← call "genesis observation" (observe h)
    let genesis ← call "genesis retained" (current h)
    ensure "cold start" (initial.rank = 0 ∧ phaseAt initial.state 0 false)
    refused "unrepresentable original H1 receipt time" (fun | .receivedAtOutOfRange => true | _ => false)
      (receive h genesis ⟨x1.raw, 2^64⟩)
    let unfunded ← submit h genesis x1
    refused "zero historical attempt budget" (fun
      | .quota ⟨.attemptBudget, some 1, some 0, _⟩ => true
      | _ => false) (validate h unfunded 0)
    let malformed ← submit h genesis {x1 with raw := x1.raw.extract 0 (x1.raw.size - 1)}
    refused "truncated historical transaction" (fun | .wire (.historical _) => true | _ => false) (validate h malformed)
    let wrongParent ← submit h genesis x2
    refused "original H2 at genesis" (fun | .selection .wrongContext => true | _ => false)
      (validate h wrongParent)
    sameInstalled "historical refusals preserve genesis" initial (← call "observe refusals" (observe h))
    let h1 ← admit h genesis x1 1
    let xh2 ← submit h h1 x2
    withGenesis config raw fun foreign => do
      refused "foreign retained parent" isStale (receive foreign genesis ⟨x1.raw, x1.receivedAt⟩)
      refused "foreign submission" isStale (validate foreign xh2)
      noCommit "foreign rewind" (← call "foreign rewind outcome" (rewind foreign genesis)) isStale
      let foreignPlan ← call "foreign nomination" (nominate foreign)
      noCommit "foreign ticket" (← call "foreign ticket outcome" (install h foreignPlan)) isStale
      call "close distinct owner" (close foreign)
      refused "observe closed distinct owner" isClosed (observe foreign)
    let h2 ← call "validate original H2" (validate h xh2)
    checkSource "H2 originals" h2 h1 x2
    ensure "historical continuation" (phaseAt h2.state 2 false)
    refused "old submission" isStale (validate h xh2)
    let checked ← call "observe checked path" (observe h)
    sameInstalled "validation is not publication" initial checked
    let superseded ← nomination h h2 0 2
    let plan ← nomination h h2 0 2
    noCommit "new nomination retired old ticket for same winner"
      (← call "superseded nomination outcome" (install h superseded)) isStale
    let capacity ← call "capacity refusal" (install h plan (capacity := some 1))
    noCommit "deliberate capacity stop before replay" capacity isQuota
    ensure "capacity preflight did not retire the owner" (capacity.installed.generation = checked.generation)
    let stopped ← call "budget refusal" (install h plan (budget := some 1))
    noCommit "private H1 reached but H2 over budget" stopped isQuota 1
    sameInstalled "private suffix did not publish" initial stopped.installed
    ensure "real private work retired the owner" (capacity.installed.generation < stopped.installed.generation)
    noCommit "retired ticket" (← call "retired ticket outcome" (install h plan)) isStale
    let retry ← nomination h h2 0 2
    let result ← call "fresh retry" (install h retry)
    ensure "retry committed H2" (result.committed = true ∧ result.progress = 2 ∧
      result.installed.rank = h2.rank ∧ result.installed.state.ConsensusEq h2.state)
    let delivered ← IO.mkRef false
    let report ← result.deliver fun p => do
      delivered.set (p.committed && p.installed.rank == h2.rank)
      throw (IO.userError "control sink refused after commit")
    match report.delivery with
    | .incomplete _ => ensure "sink received actual commitment" ((← delivered.get) = true)
    | _ => failAt "sink" "post-publication failure was not reported as incomplete"
    ensure "delivery did not relabel commitment" (report.committed = true)
    sameInstalled "sink failure did not roll back" result.installed (← call "observe sink failure" (observe h))
    let beforeCut ← nomination h h2 2 0
    let cut ← call "checkpoint" (checkpoint h)
    try
      refused "checkpoint consumed handle" isClosed (retained h h1.rank)
      let reopened ← call "open checked cut" (openCut cut)
      try
        refused "checked cut is single-use" isStale (openCut cut)
        sameInstalled "cut preserved installed occurrence" result.installed (← call "observe reopened cut" (observe reopened))
        noCommit "pre-cut ticket cannot be imported" (← call "pre-cut ticket outcome" (install reopened beforeCut)) isStale
        noCommit "pre-cut H1 capability cannot be imported" (← call "pre-cut H1 rewind" (rewind reopened h1)) isStale
        refused "pre-cut parent cannot be imported" isStale (receive reopened h2 ⟨x2.raw, x2.receivedAt⟩)
        refused "old submission cannot be imported" isStale (validate reopened xh2)
        refused "retained lookup cannot mint a rejected rank" isUnknownRank (retained reopened malformed.rank)
        let ancestor ← call "reacquire checked H1" (retained reopened h1.rank)
        checkSource "reopened H1 source" ancestor genesis x1
        ensure "reacquired H1 has exact rank and state" (ancestor.rank = h1.rank ∧ ancestor.state.ConsensusEq h1.state)
        let displaced ← nomination reopened h2 2 0
        let rewound ← call "post-cut rewind to retained H1" (rewind reopened ancestor)
        ensure "rewind installed H1" (rewound.committed = true ∧ rewound.installed.rank = ancestor.rank ∧
          rewound.installed.state.ConsensusEq ancestor.state ∧ result.installed.generation < rewound.installed.generation)
        noCommit "rewind invalidated existing ticket" (← call "displaced ticket outcome" (install reopened displaced)) isStale
        let detached ← call "reacquire detached H2" (retained reopened h2.rank)
        checkSource "reopened detached H2 source" detached ancestor x2
        let duplicate ← submit reopened ancestor x2
        ensure "reception still identifies the checked H2 occurrence" (duplicate.rank = h2.rank)
        refused "checked H2 is not validated again to get a capability"
          (fun | .selection .duplicate => true | _ => false) (validate reopened duplicate)
        let resumed ← published reopened (← nomination reopened detached 1 1) detached
        sameInstalled "continued from reopened and rewound H1" result.installed resumed
        noCommit "same state does not revive ticket" (← call "old retry outcome" (install reopened displaced)) isStale
        let abandoned ← call "checkpoint reopened handle" (checkpoint reopened)
        try
          call "dispose unclaimed cut" abandoned.close
          refused "disposed cut cannot be opened" isStale (openCut abandoned)
          refused "disposed owner cannot be observed" isClosed (observe reopened)
        finally releaseCut abandoned
      finally release reopened
    finally releaseCut cut
    IO.println s!"typed NU8 H1–H2 smoke: historical H2 {tipHex result.installed.state}; cut reopened, rewound to H1, and continued"

private def outcomes (config : Config) (raw : ByteArray) (root : System.FilePath) : IO Unit := do
  let (x1, x107) ← IO.FS.withFile (root / "replay.jsonl") .read fun file => do
    let x1 ← readOriginal file 1
    for _ in [2:107] do discard file.getLine
    return (x1, ← readOriginal file 107)
  withGenesis config raw fun h => do
    let genesis ← call "outcomes genesis" (current h)
    Tests.NU8ValidatorOutcomes.historical h genesis x107.raw
    let h1 ← admit h genesis x1 1
    let _ ← published h (← nomination h h1 0 1) h1
    IO.println "typed NU8 outcomes: historical Binding rejection differs from provider refusal; original H1 continued"

private def activation (config : Config) (raw : ByteArray) (root : System.FilePath) : IO Unit :=
  withGenesis config raw fun h => do
    let genesis ← call "current genesis" (current h)
    let cut ← tape h genesis (root / "replay.jsonl") 1 505
    let base ← published h (← nomination h cut 0 505) cut
    call "settle original H505" (configure h ⟨.settled 505 (tipHex base.state), 505, none⟩)
    IO.println s!"typed NU8 activation: installed original H505 {tipHex base.state}"
    let light ← tape h cut (root / "light.jsonl") 506 599
    let light ← admit h light (← rawOriginal (root / "live-h600.raw")) 600 true
    let light ← admit h light (← rawOriginal (root / "live-h601.raw")) 601 true
    let incumbent ← published h (← nomination h light 505 96) light
    let heavy ← tape h cut (root / "heavy.jsonl") 506 599
    -- This exact H600 original contains V5, V6 and V7 transactions.
    let mixed ← admit h heavy (← rawOriginal (root / "heavy600-mixed.raw")) 600 true
    let plan ← nomination h mixed 505 95
    let stopped ← call "activation replacement budget" (install h plan (budget := some 94))
    noCommit "private historical prefix stopped before mixed activation" stopped isQuota 94
    sameInstalled "failed heavy replacement retained light H601" incumbent stopped.installed
    noCommit "retired crossing ticket" (← call "retired crossing outcome" (install h plan)) isStale
    let selected ← published h (← nomination h mixed 505 95) mixed
    let hash := tipHex selected.state
    ensure "selected the original mixed H600 hash"
      (hash = "0062e5e36fc306db61afb48984e13435a4eaba1b5fe8a699977f3b3ea93707bd")
    IO.println s!"typed NU8 activation: mixed V5/V6/V7 H600 {hash}"

/-- The selected header and the preceding transactions are genuine. On a
rejected site only the owner retires; the attached charging owner survives. -/
private def invalid601 (h : Handle) (parent : Retained) (path : System.FilePath)
    (cause : Error → Bool) (issued : Nat) : IO Unit := do
  let x ← submit h parent (← rawOriginal path)
  let before ← call "observe validation owner" (observe h)
  refused s!"reject {path.fileName}" cause (validate h x)
  let after ← call "observe failed validation" (observe h)
  sameInstalled "rejected H601 did not publish" before after
  ensure "late validation retired the turn and settled reached work"
    (after.generation = before.generation + 1 ∧ after.accounting.issued = issued ∧ after.accounting.pending = 0)
  refused "cannot mint a retained failed candidate" isUnknownRank (retained h x.rank)
  refused "stale failed H601" isStale (validate h x)
  let stale ← call "observe stale validation" (observe h)
  ensure "no second debit, refund or retirement"
    (stale.generation = after.generation ∧ stale.accounting.issued = issued ∧ stale.accounting.pending = 0)

private def charged (config : Config) (raw : ByteArray) (root controls : System.FilePath) : IO Unit :=
  withGenesis {config with legacyH600 := true, batch := some ⟨9, 2, 2⟩} raw fun h => do
    let genesis ← call "charged genesis" (current h)
    let h599 ← tape h genesis (root / "advance.jsonl") 1 599
    let initial ← published h (← nomination h h599 0 599) h599
    IO.println s!"typed NU8 charged: installed original H599 {tipHex initial.state}"
    let h600 ← admit h h599 (← rawOriginal (root / "h600.raw")) 600 true
    invalid601 h h600 (root / "h601-bad-sapling-binding.raw")
      (fun | .rejected (.modern (.saplingBinding 4)) => true | _ => false) 0
    call "conditional negative controls" (setAuthorization h .conditional)
    invalid601 h h600 (controls / "h601-bad-action-spend.raw")
      (fun | .rejected (.modern (.actionSpend 3 .ironwood 0)) => true | _ => false) 1
    Tests.NU8ValidatorOutcomes.fallbackRows h 0 [([0, 1], [false, false])]
    invalid601 h h600 (controls / "h601-bad-action-proof.raw")
      (fun | .rejected (.modern (.actionProof 3 .ironwood)) => true | _ => false) 2
    IO.println "typed NU8 H601 refused: Sapling Binding tx4, Ironwood SpendAuth tx3:0 (fallback false/false), Ironwood proof tx3; issued 0/1/2"
    call "individual staging" (setAuthorization h .individual)
    let x601 ← rawOriginal (root / "h601.raw")
    let input601 ← submit h h600 x601
    Tests.NU8ValidatorOutcomes.strictQuota h input601
    IO.println "typed NU8 charged: H601 strict quota refused on separate underfunded owner (0 issued, 0 pending)"
    let h601 ← call "validate original H601" (validate h input601)
    checkSource "H601 originals" h601 h600 x601
    ensure "H601 modern continuation" (phaseAt h601.state 601 true)
    let h602 ← admit h h601 (← rawOriginal (root / "h602.raw")) 602 true
    let checked ← call "individual staging observation" (observe h)
    ensure "individual staging did not issue batch credits"
      (checked.accounting.authorization = .individual ∧ checked.accounting.issued = 2)
    call "conditional authorization" (setAuthorization h .conditional)
    let plan ← nomination h h602 599 3
    let stopped ← call "funded private suffix" (install h plan (budget := some 2))
    noCommit "budget refused H602 after funded H601" stopped isQuota 2
    sameInstalled "charged refusal preserves H599" initial stopped.installed
    let paid := stopped.installed.accounting
    ensure "failed private suffix consumed H601 charge"
      (paid.authorization = .conditional ∧ paid.cap = 9 ∧ paid.issued = 3 ∧ paid.pending = 0)
    let stale ← call "stale funded publication" (install h plan)
    noCommit "funded ticket retired" stale isStale
    ensure "stale publication did not issue credit" (stale.installed.accounting.issued = paid.issued ∧
      stale.installed.generation = stopped.installed.generation)
    let installed ← published h (← nomination h h602 599 3) h602
    ensure "retry charges are fresh and settled" (installed.accounting.issued = 5 ∧
      installed.accounting.pending = 0 ∧ installed.conditionalAncestry = true)
    let ancestor ← call "rewind to conditional H601" (rewind h h601)
    ensure "rewind kept conditional H601 and lifetime credit" (ancestor.committed = true ∧
      ancestor.installed.rank = h601.rank ∧ ancestor.installed.state.ConsensusEq h601.state ∧
      ancestor.installed.conditionalAncestry = true ∧ ancestor.installed.accounting.issued = installed.accounting.issued)
    call "strict audit authorization" (setAuthorization h .strictAudit)
    let strictChild ← published h (← nomination h h602 601 1) h602
    sameInstalled "strict child agrees with conditional installation" installed strictChild
    ensure "strict audit of H602 did not upgrade conditional H601 ancestry"
      (strictChild.accounting.authorization = .strictAudit ∧
        strictChild.accounting.issued = installed.accounting.issued + 1 ∧
        strictChild.accounting.pending = 0 ∧ strictChild.conditionalAncestry = true)
    let rewound ← call "rewind funded suffix" (rewind h h600)
    ensure "rewind preserves lifetime charges" (rewound.committed = true ∧ rewound.installed.rank = h600.rank ∧
      rewound.installed.state.ConsensusEq h600.state ∧ rewound.installed.accounting.issued = strictChild.accounting.issued)
    let audited ← published h (← nomination h h602 600 2) h602
    sameInstalled "audit agrees with conditional installation" installed audited
    ensure "strict audit of the full suffix spends credit and removes conditional ancestry"
      (audited.accounting.authorization = .strictAudit ∧ audited.accounting.issued = strictChild.accounting.issued + 2 ∧
        audited.accounting.pending = 0 ∧ audited.conditionalAncestry = false)
    let back ← call "rewind to H600 for final debit" (rewind h h600)
    ensure "rewind kept cumulative charges" (back.committed = true ∧ back.installed.accounting.issued = 8)
    let finalPlan ← nomination h h602 600 2
    let limited ← call "reach H602 with empty lifetime quota" (install h finalPlan)
    noCommit "lifetime quota at H602 after private H601" limited
      (fun | .quota ⟨.spendAuthLifetime, some 1, some 0, some 9⟩ => true | _ => false) 1
    sameInstalled "private H601 withheld" back.installed limited.installed
    ensure "late refusal kept debit without residual reservations"
      (limited.installed.accounting.issued = 9 ∧ limited.installed.accounting.pending = 0)
    let retired ← call "retry lifetime refusal" (install h finalPlan)
    noCommit "exhausted replay retires its ticket" retired isStale
    ensure "stale quota ticket neither reissued nor refunded"
      (retired.installed.accounting.issued = 9 ∧ retired.installed.generation = limited.installed.generation)
    call "continue individually" (setAuthorization h .individual)
    let recovered ← published h (← nomination h h602 600 2) h602
    sameInstalled "individual continuation from unchanged H600" audited recovered
    ensure "no conditional ancestry after unbatched recovery"
      (recovered.conditionalAncestry = false ∧ recovered.accounting.issued = 9 ∧ recovered.accounting.pending = 0)
    IO.println "typed NU8 charged: withheld private H601 at H602 lifetime cap (9/9, pending 0); stale replay, individual continuation"
    call "retain audit mode across cut" (setAuthorization h .strictAudit)
    let cut ← call "checkpoint charged handle" (checkpoint h)
    try
      let reopened ← call "open charged cut" (openCut cut)
      try
        let live ← call "observe charged cut" (observe reopened)
        sameInstalled "charged cut kept audited path" audited live
        ensure "checked cut preserved mode and cumulative credit" (live.accounting.authorization = .strictAudit ∧
          live.accounting.issued = recovered.accounting.issued ∧ live.accounting.cap = paid.cap ∧ live.accounting.pending = 0)
      finally release reopened
    finally releaseCut cut
    IO.println s!"typed NU8 charged: H602 {tipHex audited.state}; private/retry/strict child/full audit issued = {paid.issued}/{installed.accounting.issued}/{strictChild.accounting.issued}/{audited.accounting.issued}"

def main (args : List String) : IO Unit := do
  let usage := "smoke|outcomes|activation GENESIS INPUTS or charged GENESIS INPUTS ACTION_CONTROLS"
  let mode :: genesis :: inputs :: extra := args | failAt "usage" usage
  let root : System.FilePath := inputs
  let raw ← IO.FS.readBinFile genesis
  let config : Config := {
    profile := ← IO.FS.readBinFile (root / "profile.json")
    execution := .local .modern
    limits := ⟨.research, 0, none⟩ }
  match mode, extra with
  | "smoke", [] => smoke config raw root
  | "outcomes", [] => outcomes config raw root
  | "activation", [] => activation config raw root
  | "charged", [controls] => charged config raw root controls
  | _, _ => failAt "usage" usage
