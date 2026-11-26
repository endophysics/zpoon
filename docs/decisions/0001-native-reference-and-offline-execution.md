# Decision: execute the actual candidate and reference independently

The reference is the pinned implementation in the relevant profile domain:
zcashd for historical behavior and Zebra for the supported modern overlap.
A source lookup, a successful build, or a host rule cannot stand in for
actual Lean execution. Production and bounded verification run offline
with provisioned dependencies and exact input/binary identities. A Docker
run on an arm64 workstation using an amd64 image is an emulated Linux result,
not bare metal.

The Linux supervisor owns only its runner and descendants. Operating errors
and unsupported inputs are distinct from completed consensus rejection.
Check each exact runtime observation independently from the elaborated Lean
contract. No external approval service is presumed.
