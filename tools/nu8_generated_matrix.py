"""Obligations fixed before running either NU8 implementation; no response inputs."""

REVISION = 'nu8-branches-v1'
BASE = '0fd6a3f11858430c77932f0dc0567d05f3947e4d'
SEED = 20261225
ANCESTORS = ('h600', 'h601', 'h602')
PAYMENTS = ('notes', 'small')
SUFFIXES = {
    'notes': ('h603-notes-bad', 'h603-notes'),
    'small': ('h603-small-bad', 'h603-small'),
    'chain': ('h603-chain-bad', 'h603-chain'),
    'limits': ('h603-chain-excess', 'h603-chain-limit'),
    'deployment-a500': ('a500-fresh', 'a501-wrong-deposit', 'a501-fresh', 'a502-late-deposit', 'a502-fresh'),
    'deployment-a642': ('a642-wrong-bits', 'a642-wrong-subsidy', 'a642-fresh', 'a643-fresh'),
}
# Every branch has a fresh serial baseline and a production Commit comparison.
# Concurrency is a measured task interval, not an implication of the width.
MODES = {
    'notes': ('native', 'native-1', 'native-2', 'native-8', 'local-2'),
    'small': ('native',),
    'chain': ('native', 'native-1', 'native-2', 'native-8', 'local', 'local-2'),
    'limits': ('native', 'native-2'),
    'deployment-a500': ('native',),
    'deployment-a642': ('native',),
}
COVERAGE = {
    'A': 'Historical Sapling H426 and Orchard H483 withdrawals, Orchard internal change, permitted Ironwood output; V7 proof, per-site and binding roles; false Orchard binding then healthy publication',
    'B': 'H601 outpoint across H602; V6,V7,V5,V6,V5,V7; shared legacy 0,1 and PQ 2,3; late merge; wrong PQ input 1 then healthy publication',
    'C': 'Replayed H500 deployment: both deposits, exclusive H502 end and misapplied shares; replayed H642: wrong target, explicit subsidy, reserve and mixed continuation',
    'D': 'H506 divergence, heavier shorter replacement; H603 notes vs chain, received-first tie, +7201 deferral, recheck, stale tickets, private prefix and retry',
    'E': '20000 vs 20001 charged sigops, reached PQ and binding refusals; separately private publication budget one vs two',
    'F': 'Serial, isolated 1/2/8, same-byte local/native Bonsai and selection serial/parallel; speculative calls and timings are not consensus state',
}
# Targets differ in ownership: public advance vs private revalidation of a checked
# branch. Neither a provider timeout nor a budget gate meets either predicate.
TARGETS = {
    'shielded': 'accepted Orchard binding falsely refused at collection; unpublished H602 then identical payment installed',
    'publication': 'checked H603 falsely refused during private replacement; no partial switch then fresh ticket publishes the same tip',
}
REPAIRS = {'shielded': 'resign-payment', 'publication': 'prune-inspections'}
EXCLUDED = {
    'local-pallas': 'no selected full-history endpoint; no unpublished verifier or conditional aggregate',
    'production-selection': 'Commit verifies branches, not selection commands, provider faults or resource gates',
    'full-genesis-production': 'mandatory proof-of-work checkpoint H0–105, semantic Commit from H106',
    'private-native-maps': 'finite queries from all originals including refused siblings, not private enumeration',
}
