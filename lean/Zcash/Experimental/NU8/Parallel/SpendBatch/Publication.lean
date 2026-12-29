module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedSession

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

/-- Conditional authorization of one complete prepared group. The observations
carry the actual owner and arguments, not substitute individual receipts. The
session readback attaches these exact entries to the charged experiment. -/
structure Positive (g : Group p) where
  observations : List Observation
  ordered : observations.flatMap (fun o => o.opportunity.members) = g.members
  bound : ∀ o ∈ observations, o.opportunity.plan = p ∧ o.opportunity.group.position = g.position
  positive : ∀ o ∈ observations, o.sample.reply.verdict = .ok true
  matching : ∀ o ∈ observations, o.sample.Matches
  entries : List OwnedEntry
  entriesExact : entries.map OwnedEntry.observation = observations

def Positive.tickets (c : Positive g) : List Nat := c.entries.map (·.row.sequence)

theorem Positive.tickets_length (c : Positive g) : c.tickets.length = c.observations.length := by
  rw [← c.entriesExact]
  simp [Positive.tickets]

/-- The runtime does not test the exclusion of `TranscriptBad`; this is the
source consequence of a conditional publication, not an individual verdict. -/
theorem Positive.all_individual (c : Positive g) (safe : ¬ TranscriptBad c.observations) :
    g.members.all Member.individual = true := by
  rw [← c.ordered, List.all_eq_true]
  intro member mem
  obtain ⟨o, present, inChunk⟩ := List.mem_flatMap.mp mem
  have valid : o.opportunity.members.all Member.individual = true := by
    by_contra invalid
    exact safe ⟨o, present, c.positive o present, invalid⟩
  exact List.all_eq_true.mp valid member inChunk

end Zcash.Experimental.NU8.Parallel.SpendBatch
