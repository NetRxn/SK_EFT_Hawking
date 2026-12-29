# Managed paired-upgrade local maintenance boundary (draft)

Normal managed local mutation paths use an existing-controller-compatible
shared flock on a one-time, owner-installed `upgrade-local.lock` and durable
`upgrade-local.json` containing explicit phase, owner and generation. Missing
or malformed registration fails closed. Standalone repositories not under the
managed registry retain their existing behavior. This source performs **zero
network round trips**. Queue polling only reads the local phase; heartbeat,
prepare, ready, release and existing packet validation retain local lease checks.
Actual acquire/publication of lease, source/build/refresh/absorb/reclaim and
runtime cold wake/repair hold a shared local maintenance lock; ordinary
existing internal source/integration locks still control their respective
mutation boundaries.

The transition owner must coordinate the remote publication authority and this
local phase using exclusive maintenance arbitration. During DRAIN ordinary
new local work refuses, existing authenticated leases finish. FENCED only
explicit transition orchestration may mutate; VALIDATING only registered
owner can use controlled validation leases. Phase changes use existing runtime
exclusive activity boundary when required and nonblocking lock order; no
preemption or scheduler. A local file is not remote publication authority:
remote cooperating landers and fresh cloud dispatch must use the separately
commissioned remote exact-pair authority. Arbitrary external administrator
writes are not intercepted.

This staged source is not an activation; actual isolated host locking,
transition/rollback, normal workflow and provider acknowledgement must pass.
Do not merge or install until those gates are qualified.
