# D10 — Prior-art / novelty verification (gates the "first in a proof assistant" claims)

## Current verdicts (2026-12-27; these replace the "first" verdicts of the 2026-06-30 run below)

`paper_draft.tex` makes no priority claim. The June run searched literature and catalogues, not public
code repositories. A code search on 2026-12-27 found the following. Only descriptions and search excerpts
were read, except for `lean_dft`, whose molecular file was read at commit 3f73d0f5 (record on public issue 424).

| Layer | What exists elsewhere | What the draft may say |
|---|---|---|
| Molecular self-adjointness | `hyllios/lean_dft` (repository created 2026-11-05): essential self-adjointness on the core, H² domain and lower bound for the spinless operator, arbitrary real couplings, by Hardy's inequality | Ours is public since 2026-07-03 (commit f285f4bf6). State the date and cite the comparison. No unqualified "first" |
| Statement on the core | `lean_dft` (`Molecular.lean`, first committed 2026-11-30) is earlier than ours (`molecularHamiltonian_isEssentiallySelfAdjoint`, 2026-12-27) | Say theirs is the earlier proof of that statement. Our July date covers `T̄ + V` only |
| Antisymmetric subspace | `lean_dft` (`QM/Schrodinger/HVZ/Fermionic*.lean`) has self-adjointness without spin, the essential spectrum, and a ground state under a charge condition. A version with spin labels was not found; a blank search is not proof of absence | Credit the spinless results as going further; "we did not find a version with spin labels in it" |
| Constrained search (added 2026-12-28; replaces the June "SAFE as first" verdict) | `lean_dft` (`DFT/Continuum/Coulomb/GroundDensity.lean`, `ConstrainedSearch.lean`): spinless energy split, infimum over H² trials, H¹ search with minimisers and Lieb duality. `sherrylixuecheng/atlas-coelestis` (created 2026-12-11): the H¹ energy as an infimum of functional plus pairing. Seen on default branches on 2026-12-27, not checked at the cited commit 3f73d0f5 | Credit both. Ours adds spin labels, on H² states only. No "first" |
| Lindblad/GKSL | `LionSR/QICLean` (created 2026-08-19) and `google-deepmind/formal-papers` (created 2026-12-04) prove the full GKSL characterization; `RemiRobin/LeanBosonic` (created 2026-09-21) treats infinite dimension. Our generator modules date from 2026-06-30 | Cite them and say their theorem is stronger. No "first" |
| Transport | `englib-community/Englib` (created 2026-11-30) has G ≤ N·G₀. `chaeeundad/baandi` (created 2026-11-02) has a device spectral identity with lead self-energies, the Caroli transmission and a Landauer current; `lean_dft` has a retarded Green's function with positive Lehmann weights. The Fermi-window integral and the wide-band limit were not found | Cite them; "we did not find" only for the Fermi window and wide-band limit, with the search scope |
| Amplitude damping | `zblore/csd-lean4` (created 2026-03-27), `Axiomatic-AI/AxQMLib` (created 2026-11-23) and some `google-deepmind/formal-papers-*` repositories work it out from a Lindblad generator | No novelty for the model |

Queries (GitHub code search, `extension:lean`, public default branches): `Lindblad`, `gksl`, `Landauer`,
`Meir Wingreen`, `Landauer Buttiker transmission`, `Caroli transmission`, `AmplitudeDamping Lindblad`, `molecularHamiltonian`,
`"essentially self-adjoint" antisymmetric`; and three web searches for the same topics.
Repeat the search just before submission.

# Record of the 2026-06-30 run

**Run:** 2026-06-30, `skeft-qa:research-scout` (read-only, whitelisted scholarly sources). Required by the
Phase 6BA roadmap ("prior-art search to be run via research-scout before any D10 paper-lift"). This file
is the citable backing for every novelty claim in `paper_draft.tex`; Stage 10/13 will check claims against it.

## Verdicts (per layer)

| Layer | Claim | Verdict | Confidence |
|---|---|---|---|
| (i) NEGF transport | First NEGF Green's-function / Landauer–Büttiker / Meir–Wingreen **conductance** in any ITP | **SAFE as "first"** | medium-high |
| (ii) DFT — HK/Levy-Lieb | First Hohenberg–Kohn (I/II) + Levy–Lieb constrained search in any ITP | **SAFE as "first"** | medium |
| (ii) DFT — self-adjointness | First essential self-adjointness of a **molecular many-body Coulomb** Hamiltonian | SAFE **only if phrased "molecular Coulomb", not "first Kato–Rellich"** | medium |
| (iii) Open systems | First Lindblad/GKSL **generator + Markovian semigroup + dissipator-CP** in any ITP | **SAFE as "first"** — *with mandatory carve-out* | high |

## Mandatory honesty carve-outs (must appear in the paper, else overclaim)

1. **Lindblad layer:** quantum **channels / CPTP / Choi-matrix / superoperator** formalizations DO already
   exist — Lean's PhysLib/QuantumInfo (which we build on), Coq's **CoqQ**, Isabelle/AFP **Complex Bounded
   Operators**. Our novelty is the **GKSL generator `ℒ = −i[H,·] + dissipator`, the dissipator's complete
   positivity, and the one-parameter dynamical semigroup `e^{tℒ}`** — NOT static channel theory. State this
   explicitly.
2. **DFT self-adjointness:** Mathlib has a substantial unbounded-operator / spectral / perturbation
   development; an abstract Kato–Rellich-type lemma may exist or be in progress. We built the Kato–Rellich
   substrate **in-tree** in `MolecularHamiltonian.lean` *because* Mathlib lacked it for our use, but the
   defensible "first" is for the **molecular many-body Coulomb Hamiltonian** result, not abstract perturbation
   theory. **Action before publishing:** `lean_leansearch`/`loogle` for "Kato", "Rellich", "essentially
   self-adjoint perturbation", "relatively bounded" to confirm scope.

## Honest-situating citations (related-but-distinct ITP quantum work — cite these)

- **Survey:** "Formal Verification of Quantum Programs: Theory, Tools and Challenges" — arXiv:2110.01320
  (enumerates the whole ITP quantum ecosystem; none address transport / DFT / Lindblad).
- **CoqQ:** "Foundational Verification of Quantum Programs" — arXiv:2207.11350 (Coq density matrices,
  superoperators, quantum Hoare logic).
- **Lean PhysLib / QuantumInfo:** "A Formalization of the Generalized Quantum Stein's Lemma in Lean" —
  arXiv:2510.08672 (the CPTP/channel layer we build on).
- **Isabelle/AFP:** "Complex Bounded Operators in Isabelle/HOL" — arXiv:2512.05878 (bounded-operator
  substrate; not Lindblad/transport/DFT).
- **Isabelle/AFP:** "Quantum projective measurements and the CHSH inequality" — arXiv:2103.08535.
- Isabelle stack: QHLProver (quantum Hoare logic), qrhl-tool, Registers (via the survey).

## Caveat (evidence quality)

Absence verdicts rest on the survey's tool enumeration + AFP catalog (Complex Bounded Operators, QHLProver,
Projective Measurements/CHSH, Registers — none open-system/transport/DFT) + repeated null targeted searches;
this is strong negative evidence, not exhaustive full-text reads (AFP/ACM hosts off the fetch-whitelist). A
verbatim "no transport/DFT/Lindblad tool exists" citation can be hardened by Reading the locally-cached survey
PDF. Claims 1 and 3 are publication-ready as "first" with the carve-outs; claim 2's self-adjointness sub-part
needs the one-line Mathlib scope check above.

## Verification updates (2026-06-30, post Stage-13 adversarial review)

- **Kato–Rellich Mathlib scope check — DONE, confirms claim-2 safety.** A direct search of
  `lean/.lake/packages/mathlib` (Stage-13 reviewer) found **no** Kato–Rellich / relative-boundedness /
  "Rellich" / essentially-self-adjoint-perturbation surface; the only `LinearPMap` self-adjoint surface is
  the abstract definition `A† = A`. The molecular-Coulomb self-adjointness "first" (scoped to the molecular
  many-body Coulomb Hamiltonian, as phrased in the draft) is therefore confirmed safe. This closes the
  Gate-10 FirstClaimVerification hardening recommended above.
- **Citation-author corrections (Stage-13 M1/M2).** The scout captured the arXiv ID + title correctly for
  every ITP reference but did **not** transcribe two author lists: CoqQ (arXiv:2207.11350) is
  Zhou/Barthe/**Strub**/**Liu**/Ying (not Hsu/Yu), and the Lean Stein's-Lemma paper (arXiv:2510.08672) is
  **Meiburg/Lessa/Soldati** (not the placeholder "PhysLib contributors"). `bibliography.bib` corrected.
  Process lesson (QI candidate): scout-sourced bibitems need their author lists fetch-verified before Gate 1.
