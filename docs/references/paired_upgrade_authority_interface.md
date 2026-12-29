# Managed paired-upgrade authority interface (draft)

This staged source change is not a rollout. A managed coordinator's existing
registry must have an owner-installed `upgrade-authority.json` pointing to
an absolute executable provider. Missing, malformed, unavailable and refusing
providers fail closed for the guarded managed operations. Standalone
repositories not under a managed registry retain their existing behavior.
There is no environment-based override.

The provider accepts one JSON request on stdin and returns one JSON response,
with positive `ok: true` required. A claim returns a 32-hex opaque token;
finish closes a confirmed mutation; uncertain keeps the authorization until
actual outcome is reconciled. The provider must authenticate caller and lease
identity, observe exact current paired remote refs, and persist claims before
authorizing. Admission claim also authorizes its nested paired refresh; absorb claim authorizes its nested observation. Standalone freshness observation writes local receipts/fetched refs and therefore also requires a claim. Existing lease prepare, heartbeat, ready, release and worker packet checks remain on the existing local lease-validation fast path; the fence cannot enter until all such leases are absent. Absorb and new admission (including its nested refresh), authoritative build/refresh/reclaim, and actual runtime spawn/repair acquire remote authorization. Queue polling and healthy runtime reuse add no remote calls; a queued request cannot publish without the acquire authorization and ordinarily cancels after bounded wait or refusal. Existing explicit lease validation remains authoritative. Fenced owner validation
requires further explicit transition-specific integration; ordinary commands do
not gain a bypass merely by naming an operator.

The transition is not qualified by this client alone. Provider implementation,
ordinary remote lander and fresh cloud dispatch binding, all managed test
fixtures, actual same-host and remote race tests, exact candidate parent/tree
validation and switch/rollback acceptance remain prerequisites. No claim of
intercepting arbitrary administrator Git writes or standalone commands outside
the managed workspace. Do not merge or commission until those items pass.
