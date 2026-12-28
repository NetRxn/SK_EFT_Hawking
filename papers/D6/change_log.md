# Bundle D6 — Change Log

## 2026-08-15 — Stage-10 full redraft (`redraft/D6`)

- Source: Stage-10 redraft. Every apex theorem's Lean **statement** read directly; four
  primary sources (AGP 2006 quant-ph/0504218; Williamson–Yoder 2410.02213v2; Komoto–Kasai
  2412.21171v4; Babbush et al. 2603.28846v2) read at page level.
- Lift action: full rewrite. The draft was a five-result "substrate" paper; four of the
  five results lost their warrant against the sources and are removed, not shortened.
  §2 (a cross-reference with no content), §3 (Williamson–Yoder), §4 (APM-LDPC),
  §5 (Shor T-gate counts) and §6 (W-state QFT) are deleted in full, together with their
  bibliography entries, so no citation survives a claim the paper no longer makes.
- What replaced them: the concatenated-Steane threshold chain, respined on what the
  formalization actually found — the recursion needs only sub-multiplicativity of joint
  failure probabilities, not independence, and only an upper bound on each rectangle's
  malignant-pair count, not equality. Both weakenings change which noise models the bound
  covers. New §V.C states which half of the AGP argument is formalized (the combinatorial
  half) and which is not ("good implies correct", and the Steane code's distance, which is
  a record field rather than a theorem). New Table I gives AGP's four malignant-pair
  counts and their inverses.
- AGP accounting corrected from the primary source: their rigorous threshold is
  `1/A'' = 2.739e-5` after a cubic-term correction (`A → A' ≈ 36 108`) and an
  ancilla-acceptance correction (`A' → A'' ≈ 36 511`). `1/A_CNOT = 2.838e-5` is an
  intermediate quantity, and §V now says which of the two the Lean certifies and why the
  pair-failure recursion is bounded by the uncorrected count.
- Title changed to *Minimal Hypotheses for the Aliferis–Gottesman–Preskill Threshold
  Recursion, Machine-Checked in Lean 4*. The previous title named three results the
  manuscript will not contain.
- Figures: two declared via `\figuredeferred` (hypothesis-dependency diagram; the
  double-exponential sweep over AGP's four counts), both blocked on a generator in
  `src/core/visualizations.py`.
- LaTeX compile gate: PASS (pdflatex ×2, zero errors, no undefined references, 8 pp).
- Findings filed: `papers/AutomatedReviews/2026-08-15-d6-stage10-redraft/D6.md` —
  4 BLOCKER, 8 MAJOR, 2 MINOR, every `Verify` executed and reproducing at HEAD.
- ⚠️ Not fixed here, filed instead: 15 of the 24 registered `apex_theorems` back deleted
  sections, so `bundle_counts.tex` (56 theorems / 14 modules) now overstates the
  manuscript's substrate by roughly 4× and the redraft deliberately does not `\input` it;
  the `length_target` floor of 24 pp describes a bundle that no longer exists; and
  `target_journal` ("PRD or JHEP") is wrong for this manuscript.
- Stage-13 redo required: YES — the manuscript is new prose end to end, and the
  2026-06-10 sweep recorded as GREEN certified four sections this redraft removed.

## 2026-06-10 — Review-fix batch (D6-EV1/R3): prior-art positioning + first-claim hedges

- Source: external review 2026-06-05 findings D6-R3/EV1 (accuracy fixes only; full bundle lift remains deferred to Phase 6v close per user directive — `stage10_status` stays `skeleton`).
- Lift action: accuracy remediation (no structural lift).
- Insertion point: abstract (hedge + novelty scoping); §1 new `\paragraph{Prior art: formally verified quantum computation.}` between Motivation and Bundle-architecture paragraphs; §5 (BellNegativity claim hedge); bibliography (+3 bibitems, top of list).
- Content: (1) abstract claim hedged "to our knowledge" + precise novelty scope (end-to-end kernel-verified chain code→measurement→compiler→universal logic; circuit-level verified optimizers exist); (2) prior-art paragraph engaging VOQC/SQIR (`Hietala2020VOQC`, POPL 2021, arXiv:1912.02250), Qbricks (`Chareton2021Qbricks`, ESOP 2021, LNCS 12648 pp. 148–177, arXiv:2003.05841, Crossref-verified), Lewis–Soudjani–Zuliani survey (`Lewis2021VerifQC`, ACM TQC 5(1) Art. 1 (2024), DOI 10.1145/3624483, Crossref-verified); (3) BellNegativity "first entanglement measure" → hedged + scoped "to our knowledge, the first kernel-verified entanglement measure"; (4) rendered internal-docs paths (`docs/PAPER_STRATEGY.md` ×2, `docs/PAPER_DRAFT_MAPPING.md`, `docs/BUNDLE_LIFT_PROCEDURE.md`) inlined/dropped (build-infra `\input{../../docs/counts.tex}` + schema comment retained). Registry: `Chareton2021Qbricks` NEW (doi_verified=True, arXiv-PDF cached); `Hietala2020VOQC` + `Lewis2021VerifQC` used_in += D6; Lewis upgraded to published ACM TQC metadata.
- LaTeX compile gate: PASS (pdflatex ×2, zero errors, all citations resolve).
- Citation gate: `validate.py --check citation_primary_sources_present` PASS.
- Stage-13 redo required: NO new substantive claims (hedges narrow claims; prior-art paragraph is positioning) — but the deferred Phase-6v-close full-bundle Stage 13 must cover the new §1 paragraph.

## 2026-06-01 — Phase 6AA absorption into §6 (W-state)

- Source: Phase 6AA — Verified Quantum-Network Substrate (`lean/SKEFTHawking/QuantumNetwork/`, 8 kernel-only modules).
- Lift action: additive subsection §`sec:wstate:envelope` ("Protocol-level extension: a verified network-fidelity envelope").
- Insertion point: end of §6 (W-state), after the SK cross-bridge.
- Content: dB↔Np attenuation identity; Werner swap fidelity + monotonicity; BBPSSW flagship cubic + DEJMPS; Fortescue-Lo finite-round W-state yield; Werner-iterated end-to-end + the `swapChain_fidelity_envelope` capstone (model-independent fidelity envelope).
- LaTeX compile gate: PASS (latexmk clean). Leak-clean (no private-product framing).
- Stage-13 redo required: YES — D6 §6 grew substantively; the Phase-6v-close adversarial pass must cover the new subsection.

## 2026-05-31 — Inline-absorption-record (bookkeeping)

- Source: (none — bookkeeping event)
- Lift action: Inline-absorption-record
- Insertion point: (n/a)
- Stage-13 redo required: no
- Notes: D8 cross-bridge absorption 2026-05-31: D6 paper_draft.tex edited to re-point/cross-reference the new D8 bundle (verified-quantum-compilation corpus). D4 retains Fibonacci/topological anchor; D6 consumes D8's SK primitive. Scoped adversarial re-check of the new cross-bridge paragraph only (additive cross-ref to already-GREEN D8).

## 2026-12-27: text corrected to the merged proofs

- Abstract, introduction and Sections 3 to 6 corrected (#555): local stochastic noise does not imply sub-multiplicativity, and the recursion is now derived from local stochastic noise at the physical level.
- The certified threshold is 1/36511. 1/35235 is labelled as the pair-only value.
- Bundle counts need regeneration.
