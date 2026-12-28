# Work in progress, 28 December 2026. Do not merge

- `lean/`: drafts, kept as text so that nothing builds them.
  - `QuadraticDynamicalKMS`: issue 763. Not compiled, five proofs open.
  - `DampedHorizonTemperature`: issue 712. Not compiled.
  - `MagneticFluxCount`: issue 716. Not compiled.
  - `HorizonModeNoise`, `Amp` (a change of `QuantumNetwork/AmplifierNoiseLimit.lean`): issue 720. Compiled alone, before a later change of a docstring.
- `patches/`: uncommitted changes, each against the commit in `STATE.txt`.
  - `G`: `claude/spin-sound-bound`, reviewed docstring corrections of pull request 715.
  - `oct`: `claude/neutrino-mixing-lean`, corrections after review, issue 566.
  - `ns`: `claude/lean-docstring-corrections`, issue 676. Not compiled.
- `scripts/`: `kms2.py` classifies the invariant quadratic actions (issue 763), `prof.py` evaluates the temperature shift for the three flows (issue 712).

The new text of paper 1 is not started. It waits for the independent check of issue 763.
