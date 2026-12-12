# Test-suite selection implementation

Parent: issue 269. Decision: ADR-018. Baseline and pilot: the test-selection audit.

1. Extend the existing selector with Git path discovery, a runnable plan preview, explicit profiles, candidate comparison and failure reporting.
2. Map real Lean, publication, notebook, browser, plugin, ratchet and shared inputs to observers. Add negative and mixed-change routing tests. Leave proof acceptance with the existing Lean authority.
3. Repair incomplete pytest discovery, partial collection in the count writer, staged notebook verification, and repeated unpatched corpus scans. Keep mutation tests independent.
4. Update the agent, wave and architecture entry points. Exercise representative defaults, each deeper command and relevant full gates in a qualified environment. Record skips, timings, failures and integration state in issue 269.
