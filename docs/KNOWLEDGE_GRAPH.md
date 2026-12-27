# Provenance Knowledge Graph

Interactive visualization and integrity checker for the SK-EFT Hawking project's full provenance chain — from primary sources through parameters, formulas, Lean proofs, and Aristotle runs to paper claims and figures.

## Quick Start

```bash
cd SK_EFT_Hawking

# Start the dashboard (opens http://localhost:8050)
uv run python scripts/provenance_dashboard.py

# Navigate to the Knowledge Graph tab, or go directly:
# http://localhost:8050/?tab=graph
```

### Prerequisites

The knowledge graph requires a PostgreSQL + Apache AGE container:

```bash
cd SK_EFT_Hawking/docker
docker compose -f docker-compose.graph.yml up -d
```

This starts PG on port 5433 (separate from any other PG instances). The graph extraction currently works without PG (Phase 1 uses JSON), but the container is needed for Phase 2+.

## Architecture

```
Python registries          build_graph.py           Flask API          D3 visualization
(constants.py,        -->  (22 node types,    -->   /api/graph    -->  Force-directed
 provenance.py,             22 edge types,          /api/trace         SVG with 4 layouts
 citations.py,              ~5500 nodes,            /api/impact        + Explore/Trace/
 formulas.py,               ~3500 edges)            /api/integrity     Impact modes
 lean/*.lean,
 review_figures.py)
```

**Python registries remain the source of truth.** The graph is extracted on demand by `build_graph.py` and served as JSON via Flask. The D3 visualization renders it interactively. PG+AGE is populated in parallel for Cypher-based traversal queries (dependency trees, blast radius).

### Paper artifact ingestion

Graph discovery and TeX/claims/figure-review/prose/audit ingestion share the
dashboard's canonical final-artifact boundary under resolved `papers/`, including
indirect readiness `paper_tex` reads. Validate the final target before parsing;
preserve lexical paper identity when an allowed link reaches another paper in
that root. Refused/unreadable text remains distinct from a readable empty draft,
and readiness retains its existing unmeasured result: a paper whose draft is
refused keeps its Paper node. Other files under `papers/` are outside this
boundary; the dashboard document names them.

The boundary assumes cooperative local writers and does not promise a consistent
multi-file snapshot or confinement against concurrent hostile link replacement.
The [dashboard document](architecture/DASHBOARD.md#paper-artifact-boundary)
owns the shared boundary.

### Lean Declaration Extraction

Lean declarations are extracted via a meta-programming script (`lean/SKEFTHawking/ExtractDeps.lean`) that uses `Lean.Environment.collectAxioms` to compute transitive axiom dependencies. The Python wrapper (`scripts/extract_lean_deps.py`) manages staleness checking — re-extraction only happens when `.lean` files change. Output cached at `lean/lean_deps.json`.

### Within-Build Extractor Memo

The graph is assembled at several sites that each derive from scratch — the pre-gate view inside `extract_readiness_gate_nodes`, the real node list, and the edge extractors — so a single build used to call each argument-free extractor **1-8 times** (most twice; five ran once, where the memo only costs a copy). `build_graph._BUILD_MEMO` derives each one once per build instead, cutting `build_graph_json()` from 14.4 s to 7.1 s (measured 2026-08-14) with a graph identical modulo per-build timestamps (`built_at`, `last_evaluated`).

⛔ **The memo lives only for the dynamic extent of one `build_graph_json()` call, and that boundary is the whole safety argument — do not widen it.** Outside a build every extractor computes normally, so a direct caller such as `bundle_readiness.load_findings_by_paper` always reads live state. A cache that outlived a build would answer a post-seeding read from a pre-seeding snapshot, which would silently defeat the seeded-mutation tests that make this repo's non-vacuity claims worth anything. Build-scoping does not solve cache invalidation — it removes the problem, because nothing on disk can change while one build is on the stack. Extending it to a cross-build cache means keying on everything the graph reads — which the dashboard cache now does for its own purposes, at ~18 ms; the reason not to do it here is that build-scoping needs no key at all, not that a key is unaffordable. Guarded by `tests/test_build_graph_memo.py`.

### Dashboard Graph Cache — the staleness key

`provenance_dashboard` serves `/api/graph*` from an in-process cache invalidated by `_graph_fingerprint()`. **The key is derived from the read set the last build actually opened** — captured through an `open` audit hook, plus every repo `.py` currently imported, since a module already in `sys.modules` is never re-opened — plus the sorted listing of every ancestor directory of those files. Cost ~15 ms against a 7.1 s rebuild.

Python bytecode cache opens, including atomic-write temporary files, are recorded
against their source when that source exists. A cold import can probe or write
bytecode during a build without changing the graph's inputs. Real missing inputs
still participate in the key so their later appearance invalidates the graph.

⛔ **Never replace this with a hand-listed set of inputs.** It was one until 2026-08-14, and it was wrong: `papers/AutomatedReviews/**/*.md` and `docs/review_finding_supersessions.json` were absent, so filing a finding — or closing one through `close_finding.py` — did not invalidate the cache and the dashboard served the pre-change finding set. A hand-listed key asserts a proxy for what the build reads, so it is correct only until someone adds an input, and then it fails silently in the green direction. The ancestor directories are what cover files that do not exist yet: a newly filed finding is in no previous read set, and its new dated directory changes a watched listing. Guarded by `tests/test_dashboard_graph_cache.py`.

### PG+AGE Parallel Write

`build_graph.py` writes all nodes and edges to the `sk_eft` graph in PG+AGE (port 5433) alongside JSON extraction. This is best-effort — if PG is unavailable, JSON extraction still works. PG provides Cypher-based traversal for dependency tree queries in the Proof Architecture tab.

## Graph Schema

> **Authoritative source.** The lists below are descriptive. For the authoritative node and edge taxonomy always defer to `scripts/build_graph.py` (`SHAPE_MAP` for node types; the per-edge-extractor functions for edge types). If you spot drift between this doc and the script, trust the script.

### Node Types (26 — Phase 1 + 1.5 + 5v Wave 2a + 5v Wave 10b + Phase 6 module substrate)

**Phase 1 / 1.5 base types (14):**

| Node Type | Shape | Color | Source | ID Format |
|-----------|-------|-------|--------|-----------|
| **Paper** | Square | Steel blue (#2E86AB) | papers/ (fs) + provenance.py | `paper:{key}` |
| **PaperClaim** | Circle | Gold (#E8C547) | provenance.py | `claim:{paper}:{index}` |
| **Formula** | Circle | Amber (#F18F01) | formulas.py | `formula:{name}` |
| **Parameter** | Diamond | Berry (#A23B72) | provenance.py | `param:{key}` |
| **PrimarySource** | Triangle | Grey (#c8ccd0) | citations.py | `source:{key}` |
| **Figure** | Circle | Purple (#9b6dff) | review_figures.py + visualizations.py (fs) | `figure:{name}` |
| **AristotleRun** | Circle | Green (#22c55e) | constants.py | `aristotle:{run_id}` |
| **LeanAxiom** | Diamond | Amber (#d97706) | lean_deps.json | `lean:{full_name}` |
| **Hypothesis** | Diamond | Coral (#f97316) | constants.py HYPOTHESIS_REGISTRY | `hyp:{key}` |
| **LeanTheorem** | Circle | Sage (#5C946E) | lean_deps.json | `lean:{full_name}` |
| **LeanDef** | Circle | Blue (#60a5fa) | lean_deps.json | `lean:{full_name}` |
| **LeanStructure** | Square | Purple (#c084fc) | lean_deps.json | `lean:{full_name}` |
| **LeanInductive** | Square | Amber (#fbbf24) | lean_deps.json | `lean:{full_name}` |
| **LeanInstance** | Circle | Indigo (#818cf8) | lean_deps.json | `lean:{full_name}` |

Note: Lean IDs switched from `{short_name}` to `{full_name}` in Phase 5v Wave 0 to eliminate silent short-name collisions (~42% drop → 0). Short-name lookups still work via `_LEAN_SHORT_INDEX` with ambiguity logging.

**Phase 5v Wave 2a readiness-system types (8 — stubs, wired in Waves 2b–4):**

| Node Type | Shape | Wired in | Purpose |
|-----------|-------|---------|---------|
| **ProseClaim** | Circle | Wave 2e | Narrative statements not tied to a Formula |
| **PythonTest** | Square | Wave 2a+ | Test functions + test_kind ∈ {golden, bounds, identity, roundtrip} |
| **ReviewFinding** | Triangle | Wave 2c / 6 | Internal + external adversarial review findings |
| **ProductionRun** | Circle | Wave 2d | MC/RHMC run records + status |
| **PlaceholderMarker** | Diamond | Wave 2b | Lean decls with trivial body on non-trivial statement |
| **Contradiction** | Triangle | Wave 2f | Concrete cross-paper inconsistency instance |
| **CountMetric** | Diamond | Wave 2g | counts.json snapshot at a point in time |
| **ReadinessGate** | Square | Wave 4 | Per-paper × per-dimension state (11 gates × N papers) |

**Phase 5v Wave 10b sentence-level prose audit types (3):**

| Node Type | Shape | Wired in | Purpose |
|-----------|-------|---------|---------|
| **Sentence** | Circle | Wave 10b | Per-sentence prose unit with chain-of-backing. Content-hash ID `sentence:<paper>:<section_slug>:<sha8>` survives section reorder + benign edits. Emitted from `papers/<paper>/claims_review.json[sentences]` (claims-reviewer-v2) overlaid with `prose_state.json` (human ratification state, CLI-owned). Tombstone state preserves audit history for deleted prose. |
| **AuditEvent** | Triangle | Wave 10b | Append-only verification event log entry. Emitted from `papers/<paper>/audit_log.jsonl`. Actor field follows `user:<id>` or `agent:<name>:<ISO-timestamp>` discipline — enables chain-of-findings across multiple agent runs (claims-reviewer-v2 → adversarial-reviewer → subsequent rounds). Never updated in place; corrections are new events with `action: re_audit`. |
| **ClaimCluster** | Square | Wave 10b (data from Wave 10f) | Cross-paper claim equivalence grouping. All equivalence clusters (2+ members) go through this n-ary node — **no pairwise SAME_CLAIM_AS edges**. Source: `papers/claim_clusters.json` (produced by Wave 10f claims-reviewer-cross-paper pass). Safe no-op if the file doesn't exist yet. |

**Phase 6 — Lean module substrate (1):**

| Node Type | Shape | Color | Source | ID Format |
|-----------|-------|-------|--------|-----------|
| **LeanModule** | Square | Slate (#64748b) | lean_deps.json (auto, one per module) | `module:{full_module_path}` |

Auto-derived: **one LeanModule node per Lean module (file)**, so a claim backed by a *whole module* (`SKEFTHawking.WKBConnection`, `X (module)`, …) resolves to its module node instead of becoming a `missing_target` dangling edge — **no manual registration; new modules are picked up automatically on the next graph build** (`extract_module_nodes`). Container nodes, hidden under the KG "Scaffolding" toggle; declaration membership is the lazy DECLARES edge layer. Unreferenced module nodes are valid standalone substrate and are exempt from the orphan-integrity check.

Every node has a uniform schema: `{id, type, label, name, verification, detail, meta}`. **Wave 10b also adds `meta.last_modified`** to every node — computed via `scripts/last_modified.py` dependency walk over PROPAGATION edge types (USED_BY, VERIFIED_BY, DEPENDS_ON_AXIOM, ASSUMES, IMPORTS, CITES, CITES_SOURCE, GROUNDED_IN, BACKED_BY, VERIFIES). Powers the Wave 10c cross-tab change-bus + sentence freshness check.

**Note on retained types.** `ProseClaim` (Wave 2f) stays as the curated high-priority-claim layer at abstract level; it coexists with fine-grained `Sentence`. Different roles; both valuable. `SAME_CLAIM_AS` was considered for cross-paper equivalence but rejected — n-ary relationships as pairwise 2-cliques are awkward and O(n²). `ClaimCluster` + `MEMBER_OF` edges handle all sizes uniformly.

### Shape Vocabulary

Shapes encode semantic roles — a visual dimension independent of color:

| Shape | Semantic Role | Node Types |
|-------|--------------|------------|
| **Diamond** | Trust boundary — accepted without derivation | LeanAxiom, Hypothesis, Parameter |
| **Circle** | Derived — proven, computed, or generated | LeanTheorem, LeanDef, LeanInstance, Formula, PaperClaim, Figure, AristotleRun |
| **Square** | Structural — defines the framework/vocabulary | LeanStructure, LeanInductive, Paper |
| **Triangle** | External input — comes from outside the system | PrimarySource |

### Verification Status (computed per node)

- `verified` — fully grounded (human-verified parameter, Lean-proved theorem)
- `llm` — LLM-verified only (parameters awaiting human verification)
- `conflict` — code value disagrees with provenance value (>0.1% relative error)
- `projected` — PROJECTED tier parameter (no primary source expected)
- `unverified` — no verification

### Edge Types (Phase 1 + 1.5 + 5v Wave 2a + Phase 5v coverage fix + 5v Wave 10b)

> **Counts live in [`docs/architecture/SURFACE_INVENTORY.md`](architecture/SURFACE_INVENTORY.md#knowledge-graph--types)**,
> which derives declared-vs-emitted from the AST and is gated by
> `validate.py --check architecture_inventory_fresh`. This heading carried a hardcoded
> **25** while the section below listed 25 rows whose own sub-heading said 8 for a
> 10-row table, and while two emitted types were missing entirely — the arithmetic
> that a reader would have to redo on every edit is exactly what rots.
>
> **Emission status is the column that matters.** Five declared types
> (`CONTRADICTS`, `IMPACTED_BY`, `PRODUCES`, `SUPERSEDES`, `SUPPORTS`) have **no
> emitter**, and three of those are queried by readiness gates — see
> `validate.py --check gate_edge_types_are_emitted`, which fails on any dead type not
> disclosed there.

**Phase 1 / 1.5 base edges:**

| Edge | From | To | Semantics |
|------|------|----|-----------|
| `CLAIMS` | Paper | PaperClaim | Paper makes this claim |
| `GROUNDED_IN` | PaperClaim | Formula | Claim computed by formula |
| `VERIFIED_BY` | Formula | LeanTheorem | Formula has Lean proof |
| `PROVED_BY` | LeanTheorem | AristotleRun | Aristotle filled this sorry |
| `USED_BY` | Parameter | Formula | Formula depends on parameter |
| `SOURCED_FROM` | Parameter | PrimarySource | Parameter from this paper |
| `DEPENDS_ON` | Paper | Parameter | Paper uses this parameter |
| `CITES` | Formula | PrimarySource | Formula cites this source |
| `HAS_FIGURE` | Paper | Figure | Paper includes this figure (auto-discovered from `\includegraphics` in Wave 1c) |
| `IMPORTS` | Formula | Formula | Formula calls another formula |
| `DEPENDS_ON_AXIOM` | LeanTheorem/LeanDef | LeanAxiom | Transitive axiom dependency (from `collectAxioms`) |
| `ASSUMES` | LeanTheorem | Hypothesis | Theorem takes this hypothesis as a parameter (from HYPOTHESIS_REGISTRY.dependent_theorems) |

**Phase 5v Wave 2a readiness-system edges:**

| Edge | From | To | Purpose | Wired in | Emitted? |
|------|------|----|---------|----------|----------|
| `VERIFIES` | PythonTest | Formula/Parameter/LeanTheorem | Test covers artifact; carries `test_kind` attribute | Wave 2a+ | ✅ |
| `FLAGS` | ReviewFinding | any | Review flagged this artifact | Wave 2c | ✅ |
| `SUPERSEDES` | ReviewFinding | ReviewFinding | Later review resolved/reopened earlier finding | Wave 2c | ❌ — the supersession ledger is read from `review_finding_supersessions.json` as a **status override on the finding node**, never materialised as an edge. Its sole supported writer is `scripts/close_finding.py` |
| `BLOCKED_BY` | ReviewFinding | ReviewFinding | This finding waits on another, or on an external release condition (`run:` `phase:` `pub:` `research:`) | ADR-012 D10 | ⏳ — **emitter live, zero edges today** (`blocked_by` is forward-only). The consumer is `build_graph.finding_is_dispatchable`, called today by `review_runner.emit_finding_brief` (which reports DISPATCHABLE) and by orchestration, which is not built. **Do not read this row as gated.** An entry naming no node, an unrecognised scheme, or a known scheme with an EMPTY value is reported by `review_severity_declared` at a ceiling of zero — it does not raise, because raising here propagated out of `build_graph_json()` and would have taken the whole derived-graph layer down on one hand-typed id |
| `PRODUCES` | ProductionRun | Formula/PaperClaim | Run generated data this depends on | Wave 2d | ❌ **deferred to Wave 4, which closed DONE 2026-04-15 without it.** Queried by `ProductionRunHealth`, whose prose-regex fallback fired and masked the missing primary path |
| `REPORTS` | Paper | CountMetric | Paper reports a count value (comparable to canonical) | Wave 2g | ✅ |
| `SUPPORTS` | artifact | artifact | Mutual reinforcement (dual of CONTRADICTS) | Wave 2f | ❌ — queried by `NarrativeGrounding`, which therefore passes vacuously for every paper carrying no `interesting` ProseClaim |
| `CONTRADICTS` | artifact | artifact | Cross-artifact inconsistency | Wave 2f | ❌ — queried by `CrossPaperConsistency` |
| `IMPACTED_BY` | ReadinessGate | any | Gate flips to `needs-recheck` if upstream changes | Wave 4 | ❌ — not gate-queried |
| `CITES_SOURCE` | Paper | PrimarySource | `\bibitem{key}` in paper .tex resolves to a registered CITATION_REGISTRY entry | Phase 5v coverage fix |
| `CITES_THEOREM` | Paper | LeanTheorem/LeanDef | `\texttt{name}` in paper .tex resolves uniquely to a Lean declaration | Phase 5v coverage fix |

**Phase 5v Wave 10b sentence-level edges (3):**

| Edge | From | To | Purpose | Wired in |
|------|------|----|---------|----------|
| `BACKED_BY` | Sentence | any artifact (Formula / LeanTheorem / LeanAxiom / Parameter / PrimarySource / Hypothesis / AristotleRun / ProductionRun / LeanModule) | One edge per chain link proposed by claims-reviewer-v2. Carries `meta.link_kind` + `meta.link_state` (derived at build-time: `resolved` / `llm_verified_only` / `human_verified` / `stale` / `missing_target` — NOT human-ratified separately; sentence-level is the ratification axis, per-link is UX affordance). | Wave 10b |
| `LOGGED_BY` | AuditEvent | any node (target of the audit event) | Sentence node + all `LOGGED_BY` edges incoming = full audit trail for that sentence. Emitted from `audit_log.jsonl`. | Wave 10b |
| `MEMBER_OF` | Sentence | ClaimCluster | Cross-paper claim-cluster membership; replaces pairwise `SAME_CLAIM_AS` for n-ary equivalence. Any cluster size 2+ uses this edge. Carries `meta.member_confidence`. | Wave 10b (data from Wave 10f) |

**Emitted-but-undeclared, added 2026-08-06:**

Both were live in `build_graph.py` and absent from this table until the end-to-end
architecture map diffed the doc against the AST. `CLAIMS_APEX` is the sharper case —
**it was added to the graph on 2026-08-06 by the author of that map, without updating
this doc.** Schema drift produced while documenting schema drift, which is the argument
for the derived census rather than for trying harder.

| Edge | From | To | Purpose | Wired in | Emitted? |
|------|------|----|---------|----------|----------|
| `CLAIMS_APEX` | Paper (bundle) | LeanTheorem | The results a bundle **declares** it establishes, from `papers/<bundle>/bundle_metadata.json` `apex_theorems`. The bundle's substrate is the DERIVED transitive closure over `name_deps_project` from these; declaring the apex is the only hand-maintained half. Gated by `validate.py --check bundle_apex_resolves`. | ADR-010, 2026-08-06 | ✅ |
| `USES` | LeanTheorem/LeanDef | LeanTheorem/LeanDef/LeanStructure/… | Direct-reference proof-DAG edge from `name_deps_project` — "this declaration's body mentions that one by name". Backs the dashboard's *Show proof dependencies* toggle and the apex-closure computation. | Wave 9c | ⚙️ **opt-in** — `extract_uses_edges` returns `[]` unless `SK_EFT_INCLUDE_USES=1`, because the full DAG is ~40k edges. A deliberate cost gate, not drift: absent from a default graph by design. |

**Write-path discipline (Wave 10b).** Human verification state + audit events are written EXCLUSIVELY via `scripts/sentence_state.py` CLI. No free-form JSON edits. The CLI enforces schema validation + file-lock + atomic writes. LLMs, dashboard backend, and ad-hoc scripts all route through the same mutation chokepoint. Corresponds to Wave 9f's JSON-canonical-at-rest architecture — PG+AGE is rebuildable mirror; no bidirectional pollution.

**Cross-tab change-bus (Wave 10c).** Verification actions on artifacts (parameters / citations / axioms / hypotheses / aristotle runs / production runs — anything with a `node_id_for` mapping) flow through `scripts/verification_state.py` → `docs/verification_log.jsonl`. The library API (`record_event`, `read_events`, `latest_per_node`, `apply_to_graph`, `prune_log`) and CLI (`record / list / apply / prune`) are the sole writers; the dashboard's `/verify` (Parameters tab) and `/api/verification/event` (generic, used by Paper Provenance per-link verify buttons) both delegate to it. Each event lands `meta.last_modified_explicit` on the corresponding KG node, propagated upstream through `last_modified.annotate_last_modified` so dependent Sentence nodes flip to `NEEDS_RECHECK` when their backing artifacts are re-verified.

**Cross-tab provenance via `triggered_by` (Wave 10 strengthening).** When a verification event originates from a sentence's per-link verify UI inside the chain inspector, the event carries `triggered_by: <source_sentence_id>` so the audit trail surfaces "this verification was fired from sentence X's chain inspector" vs. an opaque "Parameter X was confirmed". The dashboard's Audit Log DIFF table renders an inline `⚲ self` (self-triggered) or `↗ <other_sid>` (cross-sentence) badge. Field is null for events from the Parameters tab or ad-hoc CLI.

**Replay-canonical recovery (Wave 10 strengthening).** The audit log is the canonical record of verification history. If `cmd_mark` succeeds in writing an audit event but fails to update `prose_state.json` (rare partial-failure), `scripts/sentence_state.py rebuild_prose_state --paper <id> --check` walks the audit log in timestamp order and reports drift; `--write` atomically replaces the prose_state file with the rebuilt content.

**Retention policy.** `verification_log.jsonl` grows append-only. `read_events` emits a one-shot WARN to stderr when the file exceeds 1 MB recommending `scripts/verification_state.py prune --keep-days 90`. The prune subcommand requires at least one of `--keep-days N` / `--keep-records N` / `--before <ISO-8601>` — refuses to operate without a retention criterion. `--archive-to <path>` appends pruned events to a sidecar JSONL for recovery. Atomic flock+rename rewrite.

### Lean Node Metadata

Lean declaration nodes carry additional metadata in `meta`:

- `meta.shape` — diamond/circle/square/triangle
- `meta.lean_kind` — raw Lean kind (axiom/theorem/def/structure/etc.)
- `meta.axiom_deps_project` — project axiom names this declaration depends on
- `meta.axiom_deps_core` — core axiom names (propext, Classical.choice, etc.)
- `meta.eliminability` — eliminable/hard/unknown (axioms only, from `AXIOM_METADATA`)
- `meta.field_constraints` — structure field names and types (structures only)

## Interactive Visualization

### Layouts

| Layout | Description | Best For |
|--------|-------------|----------|
| **Force** | Standard force-directed with tunable physics | Overall exploration |
| **Radial** | Concentric rings by node type (sources center, papers outer) | Type distribution |
| **Hierarchy** | Left-to-right DAG: sources → params → formulas → proofs → papers | Provenance chains |
| **Circle** | Nodes on a ring grouped by type | Clean overview, especially with Paper Focus |

Switch layouts using the buttons in the topbar: **Force | Radial | Hierarchy | Circle**

### Interaction Modes

| Mode | Click Behavior | Use Case |
|------|---------------|----------|
| **Explore** | Select node, highlight neighbors, show detail panel | General inspection |
| **Trace** | Highlight full provenance chain (bidirectional BFS) | "Is this claim fully grounded?" |
| **Impact** | Highlight all upstream dependents | "What breaks if I change this?" |

### Controls

- **Filter pills** — toggle visibility by node type (click to show/hide). Lean declaration types split into main (Axiom, Theorem) and scaffolding (Def, Structure, Inductive, Instance).
- **Scaffolding toggle** — show/hide Lean scaffolding types (Def, Structure, Inductive, Instance) as a group. Off by default to keep the graph navigable.
- **Core Axioms toggle** — show/hide core Lean axioms (propext, Classical.choice, Quot.sound). Off by default.
- **Paper Focus dropdown** — isolate a single paper's subgraph
- **Logical Focus dropdown** — isolate the subgraph of an axiom or structure. Lists project axioms first, then structures. Uses impact BFS to find all connected nodes.
- **Physics panel** (⚙ gear icon) — tune force simulation parameters:
  - Repulsion: charge strength (-500 to -10, default -200)
  - Link Distance: edge length (20 to 300, default 100)
  - Gravity: center pull (0 to 0.2, default 0.03)
  - Link Strength: edge stiffness (0.01 to 1.0, default 0.3)
  - Unpin All: release all pinned nodes
- **Drag** a node to pin it in place (white dot indicator)
- **Double-click** a pinned node to release it
- **Scroll** to zoom, **drag background** to pan

### Detail Panel

Click any node to open the detail panel (right side). Shows:
- Node type, name, verification badge
- Description and properties
- Connections list (clickable — navigates to connected nodes)
- "Trace to Foundation" / "Show Impact" action buttons

### Visual Encoding

- **Node shape** by semantic role: diamond (trust boundaries: axioms, parameters), square (structural: structures, papers), triangle (external: sources), circle (derived: everything else)
- **Node color** by type: steel blue (Paper), gold (PaperClaim), amber (Formula), sage (LeanTheorem), amber (LeanAxiom), blue (LeanDef), purple (LeanStructure), amber (LeanInductive), indigo (LeanInstance), green (AristotleRun), berry/pink (Parameter), grey (PrimarySource), purple (Figure)
- **Node size** by type (Papers/Axioms largest, Instances smallest)
- **Verification glow**: green ring = verified, amber = LLM only, red pulse = conflict
- **Edges**: light grey default; bright green = traced-ok; red = traced-bad; amber = impact; amber dashed = DEPENDS_ON_AXIOM

## API Endpoints

| Endpoint | Method | Returns |
|----------|--------|---------|
| `/api/graph` | GET | Full graph JSON `{nodes, links, meta}` |
| `/api/graph/trace/<node_id>` | GET | `{traced_node_ids, traced_edge_indices}` |
| `/api/graph/impact/<node_id>` | GET | `{impacted_node_ids, impacted_edge_indices}` |
| `/api/graph/integrity` | GET | Integrity report (orphans, conflicts, chains) |
| `/api/readiness` | GET | Per-paper readiness gate data (Phase 5v Wave 5) |
| `/api/bundles/<bundle>/review` | GET | Per-bundle Stage-13 review payload (Phase 6i Wave 7.5) |
| `/api/bundles/<bundle>/submission_event` | POST | Append a submission event for the bundle to `docs/submission_state.json` (Phase 6i Wave 7.5) |

Node IDs contain colons (e.g., `param:Steinhauer.omega_perp`). The Flask routes use `<path:node_id>` to handle this.

Per-bundle aggregation is currently rendered server-side by `scripts/datastar_bundles.py` (see `load_bundles_summary`) rather than via a dedicated `/api/bundles` index endpoint; the Bundles tab consumes the rendered partial directly.

## Command-Line Tools

### build_graph.py — Graph Extraction

```bash
# Export full graph as JSON
uv run python scripts/build_graph.py --json --out figures/provenance_graph.json

# Check staleness (hash of source files)
uv run python scripts/build_graph.py --check

# Dump to stdout
uv run python scripts/build_graph.py --json
```

### graph_integrity.py — Integrity Checker

```bash
# Human-readable report
uv run python scripts/graph_integrity.py

# JSON output
uv run python scripts/graph_integrity.py --json
```

Checks:
- **Orphan nodes** — nodes with zero edges
- **Conflicts** — parameter values disagreeing between code and provenance
- **Ungrounded claims** — paper claims without GROUNDED_IN edges
- **Broken provenance chains** — claims grounded in formulas that lack Lean proofs
- **Missing provenance** — parameters without SOURCED_FROM edges (excluding PROJECTED tier)
- **Unclassified axioms** — axioms without eliminability entry in `AXIOM_METADATA`
- **Axiom dependency stats** — DEPENDS_ON_AXIOM edge counts and theorem blast radii
- **PG+AGE sync** — vertex count in PG matches extracted node count

### validate.py CHECK 16

```bash
uv run python scripts/validate.py --check graph_integrity
```

Integrated as CHECK 16 in the validation suite. Conflicts are hard failures; orphans and structural gaps are warnings.

## Files

| File | Purpose |
|------|---------|
| `lean/SKEFTHawking/ExtractDeps.lean` | Lean meta script: declaration extraction + collectAxioms |
| `lean/lean_deps.json` | Cached extraction output (gitignored) |
| `scripts/extract_lean_deps.py` | Python wrapper with staleness check for Lean extraction |
| `scripts/build_graph.py` | Extracts every node + edge type above, writes to JSON + PG+AGE. (Said "13 node types + 11 edge types" until 2026-08-06, against a live 26 + 22 — counts belong in `docs/architecture/SURFACE_INVENTORY.md`, which derives them.) |
| `scripts/graph_integrity.py` | Structural integrity queries + axiom checks + PG sync |
| `scripts/provenance_dashboard.py` | Flask dashboard + API endpoints + Proof Architecture data |
| `scripts/templates/dashboard.html` | Main dashboard template (Datastar) |
| `scripts/templates/partials/graph_tab.html` | D3 knowledge graph with shapes, filters, Logical Focus |
| `figures/provenance_graph.json` | Static JSON export of the graph |
| `tests/test_build_graph.py` | Extraction tests (nodes, edges, shapes, PG write) |
| `tests/test_extract_lean_deps.py` | Lean extraction wrapper tests |
| `tests/test_graph_integrity.py` | Integrity tests |
| `docker/docker-compose.graph.yml` | PG+AGE container (port 5433) |

## Dependencies

| Package | Purpose |
|---------|---------|
| `psycopg[binary]>=3.2` | PostgreSQL driver (core dep) |
| `datastar-py>=0.5` | Datastar server integration (optional: `graph` extra) |
| D3.js v7 (CDN) | Graph visualization (loaded in browser) |
| Instrument Sans + IBM Plex Mono (CDN) | Typography (loaded in browser) |

## Phased Roadmap

### Phase 1 (complete): Graph View + Explorer
- Graph extracted from Python registries (source of truth unchanged)
- Interactive D3 visualization with 4 layouts and 3 modes
- Integrity queries and CHECK 16 integration
- Static JSON export

### Phase 1.5 (complete): Lean Proof Architecture + PG+AGE
- Full Lean declaration taxonomy (13 node types) via `ExtractDeps.lean` + `collectAxioms`
- Shape vocabulary: diamond (trust boundaries), square (structural), triangle (external), circle (derived)
- Proof Architecture dashboard tab: axiom command panel, declaration browser, structure field assumptions
- Scaffolding toggle, Logical Focus dropdown, DEPENDS_ON_AXIOM edges
- PG+AGE parallel write (Python registries remain source of truth)
- Axiom eliminability tracking via `AXIOM_METADATA` in constants.py
- Claims-reviewer agent: axiom risk + hypothesis risk assessment

### Phase 2: Graph as Source of Truth
- Flip source of truth from Python dicts to PG+AGE
- Generate Python dicts from graph (backward compat)
- Dashboard write capability (edit provenance directly)

### Phase 3: Advanced Features
- Paper-to-foundation traversal from .tex sections
- Export to JSON-LD / W3C PROV
- CI-style automated monitoring
- Notebook integration: `from src.core.graph import trace_claim`

### Phase 4+ (2026-05-07): Readiness state machine, sentence-level audit, paper-bundle architecture
- **Phase 5v Wave 2 / 4** — `ReadinessGate` node type + 11-gate per-paper state machine; `IMPACTED_BY` propagation flips dependent gates to `needs-recheck` when an upstream artifact changes; surfaced via `/api/readiness` (Wave 5).
- **Phase 5v Wave 10b / 10c** — sentence-level prose audit: `Sentence` / `AuditEvent` / `ClaimCluster` node types + `BACKED_BY` / `LOGGED_BY` / `MEMBER_OF` edges; cross-tab change-bus through `scripts/verification_state.py`; `triggered_by` field for cross-tab provenance; replay-canonical recovery via `scripts/sentence_state.py rebuild_prose_state`.
- **Phase 6i Wave 7** — paper-bundle architecture wired into the graph: `papers/cluster_bundle_index.json` indexes each `ClaimCluster` to its target publication bundle; cluster-level `MEMBER_OF` edges carry bundle-aware semantics; review-finding flow (`FLAGS` / `SUPERSEDES`) is routed through `docs/review_finding_supersessions.json` so adversarial-review supersession across bundle lifts is preserved.
