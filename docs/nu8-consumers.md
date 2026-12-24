# Experimental NU8 consumers

NU8 is opt-in and is not exported by the stable `Zcash` umbrella. Depend on a
specific ZPOON revision using the ordinary Lean package instructions, then
import only the experimental route you need:

- `Zcash.Experimental.NU8` provides the V7 framing, transaction, policy,
  state and component proof APIs. These checks alone do not install a block.
- `Zcash.Experimental.NU8.Acceptance` adds configured deployment selection,
  staged validation, source history and retained-state publication.
- `Zcash.Experimental.NU8.Selection` adds cross-activation selection and
  checked publication over locally known eligible histories.
- `Zcash.Experimental.NU8.Resources` adds [source-derived budgets and cost
  bounds](nu8-resources.md) for the acceptance and retained selection routes.
  This separate import is not a new consensus policy or a deadline guarantee.

From `examples/downstream`, check and build the opt-in aggregate separately:

```sh
python3 nu8_inventory.py
lake build NU8Consumer
python3 ../../tests/test_nu8_inventory.py -v
```

The inventory checker binds the aggregate to the reviewed example names and
checks that the target remains outside `defaultTargets`. The catalog controls
accept nested comments and reject missing, duplicate, substituted or
wrong-phase imports. The aggregate imports the
existing component examples and `NU8DeploymentSelection`, which composes an
admitted transition with its source relation and source-derived greatest-work
selection with provenance. The stable default build remains separate.

`Acceptance.Deployment.Admissible` requires the inherited ZIP 219 deployment
conditions, representable wire parameters and heights, a scheduled NU7 before
NU8, supported Equihash parameters, and a sufficient historical header window.
There is a height ceiling and an optional exclusive successor stop. This is a
parameterized domain, not support for arbitrary networks or an assertion of
public-network activation. `Deployment.select` uses the candidate height and
returns unsupported outside its domain.

Match `Acceptance.Failure` constructors rather than parsing their diagnostic
strings. `timeDeferred` is retryable, `rejected` is consensus rejection,
`unsupported` is a deployment/capability refusal, and `provider`, `operational`
and `stale` are not consensus verdicts. Selection's `classify` intentionally
maps both provider and operational failures to `blocked` and preserves the
other machine categories. Ownership and generation checks remain necessary
before publishing asynchronous results.

Completeness is scoped: `Admitted`, prior state fidelity, initial-root
agreement, header-time eligibility and a realizing provider are premises of
`scoped_complete`; the ideal-provider existence theorem is not a guarantee of
a real provider's availability or truth. Source and primitive assumptions,
including historical authorization, remain explicit. Greatest-work selection
is over the known eligible checked histories, not unknown network branches;
its source/publication claims require their stated deployment, provider and
historical provenance premises. A supplied state is not authenticated public
ancestry, and these APIs do not promise global liveness or durable storage.
