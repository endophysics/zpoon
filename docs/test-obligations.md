# Test obligations

Run commands from the repository root. `python3 -B tools/zpoon.py consumer`
executes the four public workflows through the interpreter and compiled program.
It needs no native corpus and is not release qualification. Use `python3 tools/zpoon.py
check` for the maintained pure build and integrity checks, and consult
[qualification](qualification.md) and [native checks](native-checks.md) for
the separate full proof/integrity and native/integration prerequisites and
commands. Run Python controls with the documented driver or a unittest loader;
executing a module without a script entrypoint need not run any tests.

| Role | Required observation | Not established by |
| --- | --- | --- |
| Feature behavior | Maintained public operation, positive and separating negative, relevant output or state | Source markers or a passing inventory |
| Formal contract/integrity | Theorem domains, premises and transitive/private dependencies, including runtime substitutions | Fixture agreement |
| Native boundary/conformance | Original input and context consumed by the selected route and the associated result | A reconstructed plan or source marker |
| Harness/evidence reliability | Nonzero applicable work, required identities, complete source and tool binding, honest failure classification | A pass flag or equal counts |

The existing catalog and qualification gate registrations remain authoritative;
these roles can overlap in one gate. The existing gate registration records
roles, prerequisites, domain and distinguishing observations for the branch,
greatest-work, Script VM and sigops, Sapling recovery, catalog, Lean integrity
and preflight gates. Receipts attach that assessment, registered sources and
families, actual command, observed families, wall time and process/collected
child CPU time. Component gates without a more specific assessment report
the common provider and receipt obligations with their exact command and
observed families. Command-level wall times include separate unittest discovery.
Unittest controls discover selected module/class/method identities before running,
require the registered class-qualified identities, and compare the complete
executed inventory with discovery. Missing, duplicated or skipped work fails;
each successful qualification family must report nonzero work. This accounting
is not proof that every test exercises a public feature. Timings are not
performance thresholds or clean-build comparisons.

Concrete BLAKE artifact tests distinguish a missing companion, foreign module,
stale build source, substituted toolchain and wrong audit-import digest.
Those are evidence refusals, not consensus rejections. The Lean identity
suite includes a pristine compiler-backed export,
the intended unmapped-constructor challenge and distinct infrastructure-failure
controls; unavailable compilers or unrelated failures are not semantic kills.
No claim about the proportion of structural tests or runtime follows from this
survey.

The catalog's NU8 resource controls check padding, execution prefixes, disjoint
intervals, batching, original-source authority and failed private publication.
They do not require a benchmark host. The [resource campaign](nu8-resources.md)
separately compares complete paired receipts and checks counters at reached
operations. Timing thresholds are not part of either gate.

### Selected Sapling witness construction

Construct Spend and Output assignments from semantic inputs, then check every
row of the pinned recorded matrices and read back the supplied witness. SDK
comparisons cover the overlap with its constructors; they do not require
byte-identical scratch wires or replace the held-out semantic cases. A raw
Output recipient, an identity ephemeral key produced by a zero secret, and a
noncanonical 255-bit Merkle word are circuit inputs, not evidence that a
transaction or a wallet API admits the same case. A zero-valued Spend waives
only the root equality; the supplied representatives still reach the hash
inputs. The reverse equivalence assumes represented public inputs because the
circuit exposes coordinates, not arbitrary supplied encodings of those points.

From `lean/`, the pure `lake --offline build Tests.SaplingSemanticProofClient`
checks public applications of construction and arbitrary-assignment soundness.
The runtime client takes the pinned capture directory and one case selector,
for example `lake env lean --run Tests/SaplingSemanticConstruction.lean "$CAPTURE" spend-max`
or the `output` case. It compares all selected rows and exact readbacks; it is
not a historical-replay command.

The construction gate compares all ordered rows, including the density tail.
A separate row checker is a test of the actual returned values, not the
premise of the constructive theorem. Termination in Lean is not a host capacity
guarantee. Matrix capture still relies on the recorded source and layout
provenance; constructing satisfying advice does not certify historical
parameters, extract historical witnesses, or establish setup honesty.

When registering a new mandatory control, add its script to the existing
qualification gate and its required `Class.method` identities to
`MANDATORY_CASES`; include
its actual source and requirement mappings in the existing catalog/runner
registration where applicable. A method count alone does not detect an
unrelated replacement. New feature controls should report the feature output or
state they distinguish, while evidence/integrity controls should identify the
specific substitution or missing dependency they reject.
