# Decision: inventory inherited Bitcoin behavior rule by rule

`requirements/inherited-bitcoin.json` inventories concrete pinned Zcash
implementation locations. An inherited BIP name is not a complete rule
or test. Adopted, modified, excluded, and unresolved behavior remains
visible in `python3 tools/zpoon.py query --missing`.

Relay and mempool standardness are not consensus validity. A policy
rejection or a conventional-fee policy cannot be reported as consensus
rejection. Narrow projected layout, finite seeded state, and opaque native
script obligations do not close the broad inherited families.
