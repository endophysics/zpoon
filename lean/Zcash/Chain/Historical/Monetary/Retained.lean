module

public import Zcash.Chain.Historical.Monetary.History
public import Zcash.Chain.Historical.SelectionProofs

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Branch

/-- The actual journal's successful rewind within the secure suffix exposes
an exact prefix of that suffix and its own inventory. Neither the old branch's
outputs nor its claim losses leak into the common inventory. -/
theorem History.restrict {base initial tip edges live generation handles common}
    (history : History base initial tip edges live)
    (withinCut : handles.length ≤ edges.length)
    (rewound : rewind generation tip handles = .ok common) :
    ∃ prior atCut removed, History base initial common prior atCut ∧
      History common atCut tip removed live ∧ edges = prior ++ removed ∧ removed.length = handles.length := by
  induction handles generalizing tip edges live with
  | nil =>
    have eq : tip = common := Except.ok.inj rewound
    subst common
    exact ⟨edges, live, [], history, .here, by simp, rfl⟩
  | cons handle rest ih =>
    cases history with
    | here => simp at withinCut
    | @next parent earlier inv issued source result batch prior accepted =>
      let e : Edge := ⟨issued, source, parent.state, result⟩
      by_cases good : applicable generation result.after e handle = true
      · have tail : rewind generation parent rest = .ok common := by
          simpa only [rewind, Zcash.Chain.Retained.rewind, undo, restore, e, good, ↓reduceIte] using rewound
        have inside : rest.length ≤ earlier.length := by
          simpa using withinCut
        obtain ⟨kept, retained, removed, history, out, order, count⟩ := ih prior inside tail
        exact ⟨kept, retained, removed ++ [e], history, .next out accepted,
          by simp only [e, order, List.append_assoc], by simp [count]⟩
      · simp [rewind, Zcash.Chain.Retained.rewind, undo, e, good] at rewound

/-- Splice the exact checked sibling suffix onto the retained prefix. The
discarded ghost suffix is not used as initial inventory for the sibling. -/
theorem History.replace {base initial incumbent earlier old generation handles common fresh target}
    (history : History base initial incumbent earlier old)
    (withinCut : handles.length ≤ earlier.length)
    (rewound : rewind generation incumbent handles = .ok common)
    (extend : ∀ {prior atCut removed}, History base initial common prior atCut →
      History common atCut incumbent removed old → earlier = prior ++ removed →
      ∃ live, History common atCut target fresh live) :
    ∃ prior atCut removed live, History base initial common prior atCut ∧
      History common atCut incumbent removed old ∧ earlier = prior ++ removed ∧ removed.length = handles.length ∧
      History base initial target (prior ++ fresh) live := by
  obtain ⟨prior, atCut, removed, retained, old, order, count⟩ := history.restrict withinCut rewound
  obtain ⟨live, checked⟩ := extend retained old order
  exact ⟨prior, atCut, removed, live, retained, old, order, count, retained.append checked⟩

/-- The actual rollback/reapply succeeds only with complete consensus equality
with the selected contender. Transport the resulting accounting values across
that equality, retaining the witness family derived on the fresh replay. -/
theorem History.matchedAccounting {base initial replay contender edges live}
    (history : History base initial replay edges live) (same : Selection.Matches replay contender)
    (valid : initial.Valid) :
    CutAgreement base.state initial contender.state live (skippedValue edges) ∧
    assetValue contender.state live + skippedValue edges + permittedLoss edges =
      assetValue base.state initial + scheduledIssuance base.state contender.state +
        seedCredit base.state contender.state := by
  have actual := history.conservation valid
  have values := assetValue_congr same.2 live
  have heightEq := same.2.2.1
  exact ⟨(history.agreement valid).congr same.2,
    by simpa only [values, scheduledIssuance, seedCredit, heightEq] using actual⟩

end Zcash.Chain.Historical.Monetary
