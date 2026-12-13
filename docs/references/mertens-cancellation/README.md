# Attributed Mertens cancellation backport

`MertensCancellationBackport.lean` adapts selected Apache-2.0 PNT+ source at
revision `a5154676af9aa3095150ee410cdda80555aa0642`. The original license is
preserved in `LICENSE.Apache-2.0`; `source-manifest.json` records exact upstream
URLs, file hashes, retained prefixes, exclusions and compatibility changes.
The original integration restored the proof, license and source manifest from
archive commit `75305c704`. The manifest retains the archived acceptance
record. The current aggregate loads the backport after
the existing public modules. Four compiler-generated theorems share names
with generated theorems from Mathlib or Physlib. The integrated and isolated
imports expose identical theorem types and universe parameters for all four.
The original canonical index added 450 records from the backport. All prior
records are unchanged.

The endpoint `M_isLittleO` proves unconditional sublinear growth of the inclusive
real summatory Moebius function. Its route uses a proved Wiener-Ikehara theorem
and the weak prime number theorem. It supplies no fixed power saving,
square-root bound or RH conclusion.

The extraction keeps nine conservative supporting modules or prefixes through
the required theorems. Three unused alternative declarations from `Wiener.lean`
are excluded: global `prelim_decay_2`, `prelim_decay_3`, and `decay_alt`.
The first two contain unfinished proofs; the third depends on those alternatives.
These names are global declarations, not members of a `Wiener` namespace.
Architect metadata is made inert and project imports are replaced by retained
source in dependency order. At extraction, the retained mathematical code was independently
reconciled; no theorem statement or mathematical proof was modified.

## Lean 4.36 compatibility

The Lean 4.36 port adapts proof scripts for the new Mathlib APIs and elaborator.
The compatibility_port entry in the manifest identifies the original and
adapted files by SHA-256. The extraction, declaration counts, review and
validation records describe the archived version. The new compiler requires
its own aggregate build and axiom audit.

## Archived validation

Independent source, extraction, provenance and kernel-axiom reviews passed
on unchanged local pins. The bounded backport received local acceptance
after independent source, integrated and gate reviews at `c6ad2948`.

All 1,002 retained constants were enumerated and axiom-audited in the same Lean
session: 365 upstream-authored declarations, 12 explicit constructors/projections
and 625 other generated helpers. Every closure uses only ordinary core axioms.
The authored items comprise 235 lemmas, 48 theorems, 57 definitions, five
abbreviations, 17 instances and three structures. Two local coercion instances
are explicitly disclosed and audited. These are backported upstream results,
not newly authored mathematical results of this project.

Candidate `b3fd5848` was integrated unchanged as `5b4bf9f1`, with source SHA256
`82fa59c8cddbd59e438548a53f80530ec7b2487e3b7ed99bac9ffddaab4e9fff`.
No toolchain upgrade, publication or broader number-theory claim is included.

The archived canonical extraction retained all 365 upstream-authored declarations and 89
generated support records, for 454 additions. The archived raw source audit additionally
covered 548 auxiliary constants omitted from canonical extraction; two anonymous
local coercion names differed only by the compiled versus audit module name.
This distinction does not inflate upstream authorship or count generated helpers
as new mathematical results. The archived public cycle added 593 canonical records,
with no previous record changes/removals or nonstandard-axiom/dependency-timeout
closures. Its substrate gate passed in 439.4 seconds with 70/89 checks, 1,146
warnings and the same 19 unresolved paper-corpus failures. Paper readiness and
publication remain separate from this local substrate acceptance.
