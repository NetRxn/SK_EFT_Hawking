# Pure-cosmological ADW lattice reference as a signed covering model

Coordination: [issue #241](https://github.com/NetRxn/SK_EFT_Hawking/issues/241). Replay:

```bash
uv run python scripts/replay_adw_cosmological_reference.py            # core receipt
uv run python scripts/replay_adw_cosmological_reference.py --rings    # adds the four-cube ring survey
uv run python -m pytest tests/test_adw_cosmological_reference.py -q
uv run python scripts/research/adw_covering_sign_survey.py            # sign survey of §7
```

**Status.** Exact finite-lattice mathematics with an executable exact-arithmetic replay.
Each statement below is labelled *proved* (argument given here), *computed* (exact replay)
or *open*. Nothing here is a Lean theorem, a lattice phase, a continuum statement or a
claim about physical gravity. Sections 1–6 were reviewed independently with separately
written code; the review record is on the pull request that introduced them. Section 7 was
added afterwards and carries its own review on the pull request that added it.

## 1. Object

The regulator and conventions are those of the declared hypercubic construction
([auxiliary identity](https://github.com/NetRxn/SK_EFT_Hawking/blob/c437ca35cc2a21fe2d3be11fa451075079f28a84/docs/audits/2026-10-17-publication-substance-construction/ADW_EXACT_AUXILIARY_IDENTITY.md),
[composite sources](https://github.com/NetRxn/SK_EFT_Hawking/blob/c437ca35cc2a21fe2d3be11fa451075079f28a84/docs/audits/2026-10-17-publication-substance-construction/ADW_COMPOSITE_SOURCES.md),
[one-site coefficients](https://github.com/NetRxn/SK_EFT_Hawking/blob/c437ca35cc2a21fe2d3be11fa451075079f28a84/docs/audits/2026-10-17-publication-substance-construction/ADW_ONE_SITE_COEFFICIENTS.md)):
four barred and four unbarred Grassmann generators per site, one normalized-Haar
`Spin(4) = SU(2)_L × SU(2)_R` variable `Ω_(x,μ) = diag(U_L, U_R)` per anchored link,
`γ_j = [[0, −iσ_j],[iσ_j, 0]]`, `γ_4 = [[0, I],[I, 0]]`, `ε_1234 = +1`, the quarter coframe

    T_(x,μ,A) = ¼[ ψ̄_x γ_A Ω†_(x,μ) ψ_(x+μ) − ψ̄_(x+μ) Ω_(x,μ) γ_A ψ_x
                 − ψ̄_x γ_A Ω_(x−μ,μ) ψ_(x−μ) + ψ̄_(x−μ) Ω†_(x−μ,μ) γ_A ψ_x ],

and the weight `exp(+S)`. At `g₂ = 0` and zero source the action is `g₁ Σ_x D_x` with
`D_x = ε_ABCD T_(x,0,A) T_(x,1,B) T_(x,2,C) T_(x,3,D)`. Grassmann saturation leaves one term,

    Z_ref = c_V g₁^V,     c_V = Σ_(Σ m_x = V) Π_x (1/m_x!) ∫dHaar ∫dBerezin Π_x D_x^(m_x).

A link sign `Ω → −Ω` is a Haar-preserving central element, so periodic and antiperiodic
fermion boundary signs give the same `c_V`.

The [accepted 16-site construction](https://github.com/NetRxn/SK_EFT_Hawking/blob/864f4ec25667e345b90e8a8570a00c10c17b198f/docs/audits/2026-11-05-l1-physical-bridges/ORIGINAL_NONZERO_NORMALIZATION_CONSTRUCTION.md)
proved `c₁₆ ≥ 3¹⁶/2⁴⁷` on the `2⁴` torus, where every edge carries two independent anchored
links. It left the mixed kernel `C`, the site constant `t` and the cube network `N_Q4`
unevaluated. This note evaluates them and carries the reduction to nearest-neighbour
periodic lattices, where every edge carries one link.

## 2. Anchor reduction (computed)

Write the *tail* piece of `T_(x,μ,A)` for its two terms on `Ω_(x,μ)` and the *head* piece of
`T_(y,μ,B)`, `y = x+μ`, for its two terms on the same link. With normalized Haar on that
single link, computed from the quaternion second moment `E[q_c q_c'] = δ_cc'/4`:

    16 E[tail_A tail_B] = 16 E[head_A head_B] = δ_AB K_xy,
    K_xy = Σ_χ [ n_(x,χ̄) n_(y,χ) − 2 b_(x,χ̄) p_(y,χ) − 2 p_(x,χ̄) b_(y,χ) ],
    16 E[tail_A head_B] = Σ_(a,b) C_ab V_a^A(x) V_b^B(y).

`n, b, p` are the chiral scalars of the 16-site note. `V_a^A`, `a = 0..3`, are the four
copies of the internal vector in the degree-two site algebra:
`ψ̄_L γ_A ψ_R`, `ψ̄_R γ_A ψ_L`, `ψ̄_L γ_A ε⁻¹ ψ̄_Rᵀ`, `ψ_Lᵀ εᵀ γ_A ψ_R`. In that basis

    C = [[1,0,0,0],[0,1,0,0],[0,0,0,−1],[0,0,−1,0]],   det C = −1,
    ∫_x ε_ABCD V_a^A V_b^B V_c^C V_d^D = t ε_abcd,     t = −48.

This basis is the explicit complex one (two meson and two diquark bilinears); the 16-site
note uses a real Hermitian basis of the same four copies. `C` and the coefficient tensor
transform together under that change of basis, so the combination `t² det C` and every
weight in §4 are the same in both.

`C` is symmetric, so the tail/head orientation of a link drops out. On a doubly anchored
edge (two independent links between the same sites) every factor `1/16` becomes `1/8`.

## 3. Occupancy classes on a nearest-neighbour lattice (proved)

Assume every periodic extent is at least 3, so the forward and backward neighbours and
their links are distinct. Each coframe is a tail piece plus a head piece; a piece is linear
in one link and uses one generator at each end.

- *Link parity.* The centre `Ω → −Ω` of each link forces an even number of pieces on it.
- *Saturation.* Each site must receive exactly eight generators.

Let site `x` have multiplicity `m_x`. Per axis it owns `m_x` pieces. Counting generators at
`x` gives `8 = 4 m_x + (pieces from neighbours)`, so `m_x ≤ 2`.

- `m_x = 1`: on each axis the own piece needs an odd number of partner pieces from the
  neighbour on that link, so the axis uses at least two generators; equality on all four
  axes is forced. Each axis has exactly one occupied link, carrying one piece from each
  end. The neighbour cannot have multiplicity 2 (its own eight generators plus the piece
  from `x` would exceed saturation), so it has multiplicity 1.
- `m_x = 2`: its own pieces already saturate `x`, so no neighbour piece reaches it, and
  parity puts both pieces of each axis on the same link. The far end of such a link
  receives two pieces from `x` and sends none back, which a linear site (one piece each
  way on its occupied links) and a doubled site (no incoming piece) both exclude. Its four
  occupied links therefore end on sites of multiplicity 0.
- `m_x = 0`: all eight generators come from four links that each carry two pieces from a
  neighbour of multiplicity 2 (not necessarily on four different axes).

So the sites split into **linear** sites `A` (`m = 1`), **doubled** sites `D` (`m = 2`) and
**empty** sites `E` (`m = 0`), every occupied link carries exactly two pieces, and the
occupied graph is a disjoint union of *all-linear* components (inside `A`) and *doubled*
components (between `D` and `E`), with `|D| = |E|`.

An all-linear component has exactly one edge per axis at every vertex. When all extents
are even, reducing coordinates mod 2 makes it a covering graph of the 4-cube `Q4`; it is
bipartite and its number of sites is a multiple of 16.

## 4. Weights (proved from §2–§3; constants computed)

Haar measure is a product over links, the pieces are even, and the eight-generator site
blocks commute, so each configuration factorizes into link moments and site integrals.

**All-linear component `G` with `n` sites (all extents even).** Each link contributes
`C/16` and each site `t ε`. Applying `C` to all four legs of one site tensor gives
`det C · ε`, and on a bipartite graph every edge has exactly one end in each part, so
absorbing the `C` of every edge into the sites of one part turns the `C`-network into
`(det C)^(n/2) N_G`, hence

    w(G) = (3/16)^n (−1)^(n/2) N_G = (3/16)^n N_G,
    N_G = Σ_(proper 4-edge-colourings c of G) Π_x sgn(axis ↦ colour at x).

Up to the fixed sign that makes the axis colouring positive, `N_G` is the multilinear
coefficient of `Π_e w_e` in `det(B_w)⁴` for the weighted biadjacency matrix `B_w`, an
Alon–Tarsi-type signed count.

**Doubled component with `|D|` doubled sites.** The two `ε` tensors give 24, the Taylor
factor is `1/2`, the four links give `K/16` each, and the scalar contraction is the loop
sum of the 16-site note, which holds on any 4-regular bipartite graph:

    w = (3/1024)^|D| W_G,     W_G = Σ_(spanning 2-factors H) 3^(c(H) + c(G∖H)) > 0.

Every term is positive, and the sum is not empty: a 4-regular bipartite graph splits into
four perfect matchings (König), so it has a spanning 2-factor.

**Complete reference.** For all extents even and at least 4, `c_V` is the sum over all
`(A, D, E)` configurations of the product of these component weights: a vertex model with
site-local weights and three link states (empty, vector channel, scalar channel). This is the transfer contraction.

## 5. Consequences

1. **Odd volume: `c_V = 0` (proved).** Flip the centre sign `Ω → −Ω` on every link of one
   axis. Haar measure is invariant, every coframe of that axis changes sign and the other
   axes are untouched. Each `D_x` is linear in the coframe of each axis, so a term of total
   degree `V` picks up `(−1)^V`: `c_V = (−1)^V c_V`. This uses no occupancy analysis and
   holds on any periodic lattice of any shape, including extents 1 and 2. *The
   pure-cosmological point has no normalized reference on an odd-volume lattice.*
2. **Doubled components are strictly positive (proved).**
3. **Two-edge sums (proved).** A network with two open legs is `SO(4)`-invariant, hence
   proportional to `δ`, so cutting one edge of a component `G` leaves `(N_G / 4) δ`. If the
   `k = L/2` dimers of a re-paired line lie in `k` *distinct* components `G₁, …, G_k`, the
   re-paired line closes these `k` tensors into one cycle and

       N = N_(G₁) ⋯ N_(G_k) / 4^(k−1).

   At `L = 4` a line has two dimers, so a re-pairing that joins two components gives
   `N = N_(G₁) N_(G₂) / 4`. The rule does not apply when two dimers of the line lie in the
   same component. A component cut at two edges is in general a combination
   `α δδ + β δδ + γ δδ` of the three pairings of its four legs; its own count is
   `16α + 4β + 4γ`, while a re-paired closure is `4α + 4β + 16γ`, and the two differ unless
   `α = γ`.
4. **Single-axis re-pairings are positive (proved, every even `L ≥ 4`).** If only lines of
   one axis are re-paired relative to the tiled covering, the network factorizes over the
   `(L/2)³` columns of cubes along that axis. In a column, cut the set `S` of re-paired
   axis edges of a cube and read the result as a matrix `ρ_S` from the legs on one half of
   the cube to the legs on the other. The two halves are mirror images with the same real
   tensor `M`, so `ρ_S = M Mᵀ` is positive semidefinite, and `Tr ρ_S = N_Q4 > 0`. The
   column contributes `Tr ρ_S^(L/2) > 0`; at `L = 4` this is the purity `Tr ρ_S²`.
5. **The all-linear total is reflection positive (proved, every even `L ≥ 4`).** Fix one
   axis and reflect across its pair of bond hyperplanes, which cut the torus into two
   mirror halves. Both dimer patterns of every line of that axis are reflection symmetric
   and their crossing edges join mirror sites; every line of another axis lies in one half;
   the site tensor is real and keeps its axis slots under the reflection. Write `p₀` for
   the patterns of the lines of the reflected axis, `h` for the patterns of the other lines
   in one half, `c` for the colours on the crossing edges and `T(p₀, h)_c` for the
   half-lattice network. The two halves are summed independently, so

       Σ_coverings N_G = Σ_(p₀) Σ_c ( Σ_h T(p₀, h)_c )² ≥ 0,

   with a nonnegative contribution from every `p₀`. Keep only the one `p₀` in which every
   line of that axis has the same fixed pattern: the lattice falls apart into `L/2`
   identical two-layer slabs, so the total is at least `S₁^(L/2)`, where `S₁` is the sum over the
   patterns of the remaining lines of one slab. The same argument in the next axis gives
   `S₁ ≥ S₂^(L/2)` and then `S₂ ≥ S₃^(L/2)`, `S₃ ≥ N_Q4^(L/2)`, where `S₂` and `S₃` are the
   sums for blocks of extent 2 in two and three axes. Read from the last inequality
   upward, each quantity is bounded below by a positive number before it is raised to a
   power, and

       Σ_(all-linear coverings) w(G) ≥ (3/16)^(L⁴) · N_Q4^((L/2)⁴) > 0.

6. **Signs are not termwise trivial (computed).** `Q4` has 44,160 proper 4-edge-colourings
   and 3,072 of them carry a minus sign; `N_Q4 = 38,016`.

## 6. Exact values (computed)

| Quantity | Value |
|---|---|
| One-site `J⁴` coefficient (convention check against the recorded value) | `25/128` |
| Two-site lattice (`Z⁴` modulo its even sublattice: both neighbours of a site along every axis are the other site, through two independent links), direct extraction without any occupancy filter | `∫D₀D₁ = −27/2`, `∫D₀² = ∫D₁² = 81/16`, `c₂ = −135/16` |
| Same from §4 | `(1/8)⁴ t² · 24 · det C = −27/2`; `24 (1/8)⁴ 2⁴ · 54 = 81/16` |
| Tiled cube | `N_Q4 = 38,016` |
| Loop sum on `Q4` | `W = 317,466` over 2,970 two-factors |
| 16-site doubly anchored torus | `c₁₆ = 26811829601909037/70368744177664 ≈ 381.019` |
| `L = 4`, tiled covering (16 cubes) | `(3/16)²⁵⁶ · 38016¹⁶ ≈ 1.47 × 10⁻¹¹³` |
| `L = 4`, connected covering of all 256 sites (15 re-paired lines along a path of cubes) | tiled value `/ 4¹⁵ ≈ 1.37 × 10⁻¹²²`, by §5 item 3; the replay computes only that the covering is connected |
| `L = 4`, two cubes, one re-paired line | `N / N_Q4² = 1/4` |
| `L = 4`, three cubes in a chain, one re-paired line per joint | `N / N_Q4³ = 1/16` |
| `L = 4`, two cubes, two re-paired lines of the same axis, by the position of the second line relative to the first in the transverse cube | `N / N_Q4²`: `53/243` (adjacent), `2033/29403` (face diagonal), `23/363` (antipodal) |
| `L = 4`, four cubes joined in a ring, one re-paired line per side, all 4,096 choices (`--rings` only) | `N / N_Q4⁴` takes seven values between `1000621/256158936` (just above `1/256`) and `1/216`, all positive |

The two-site value is negative: there the all-linear class has `n = 2`, so
`(det C)^(n/2) = −1`, and it outweighs the two doubled classes. On the 16-site torus the
all-linear class supplies `12784876137/33554432` of `c₁₆` and the two checkerboards
together about `1.5 × 10⁻⁵`.

The two-site lattice is the one direct control: a top-coefficient extraction with no
occupancy filter. The 16-site value is the reduction of §4 evaluated, compared only with
the recorded lower bound. Both are doubly anchored, with `1/8` per link. For extents of at
least 3 the single-anchor weights (`1/16` per link) rest on the same local identities of §2
together with the proof of §3; no direct brute-force control is run at those sizes.

Controls in the replay: flipping the relative sign inside the coframe is the substitution
`ψ → −ψ` on one sublattice and leaves the two-site value unchanged; putting `γ` on the wrong
side of the link in the backward hop, merging the two anchors of an axis, or dropping the
Taylor factorial each change it (`81/8`, `−81/4`, `−27/8`).

## 7. Sign of a component: structure and evidence

The open question of §8 is whether `N_G ≥ 0` for every all-linear lattice component. The
survey script records what is known beyond §5.

1. **The sign of a colouring is constant on Kempe classes (proved).** A Kempe switch
   exchanges two colours along an alternating cycle, which transposes the colours at every
   vertex of an even cycle. Hence `N_G = Σ_K ε(K) |K|` over the Kempe classes `K` of proper
   4-edge-colourings. For the tiled cube (computed) there is one positive class of 41,088
   colourings, which contains the geometric one, and eight negative classes of 384.
2. **The sign of `N_G` belongs to the axis labelling, not to the graph (proved).**
   Relabelling the axes by a proper colouring `g` multiplies `N_G` by the sign of `g`. The
   tiled cube relabelled by one of its negative colourings has `N = −38,016` (computed).
   No argument that uses only the abstract graph can therefore prove `N_G ≥ 0`: a proof
   has to use that the labelling is the geometric one, that is, that the geometric
   colouring lies on the majority side of the class sum.
3. **Two-axis family at `L = 4` (computed).** Four cubes in one coordinate plane, tiled in
   the other two axes, with `k` odd lines of the first plane axis and every one of the
   `2¹⁶` patterns of the 16 lines of the second. Cut at the reflection planes of the first
   axis; each half is an `O(4)`-invariant tensor on `2k` legs, expanded exactly in
   pairings, and `N = a_q · K · a_q'` with `K[π, π'] = 4^(loops of π ∪ π')`. Reading a
   coefficient off by colouring the pairs of one pairing with distinct colours needs
   `k ≤ 4`. Translations along the second axis and the reflections of the two tiled axes
   act transitively on the 16 lines of the first axis and preserve the family, so
   placements are counted with the first line fixed: 15, 105 and 455 of them represent all
   120, 560 and 1,820. Every entry is decided in exact integers.

   | `k` | Placements evaluated (first line fixed) | Negative or zero values | Smallest `N / N_Q4⁴` |
   |---|---|---|---|
   | 2 | all 15 | none | `≈ 5.49 × 10⁻⁶` |
   | 3 | all 105 | none | `≈ 1.42 × 10⁻⁶` |
   | 4 | 10 of 455 (sample) | none | `≈ 4.40 × 10⁻⁷` |

   `N` here is the count of the whole 64-site configuration, the product over its
   components. Where it splits into two components that are not cubes, each is two cubes
   joined only by first-axis lines, to which §5 item 4 applies after reflecting one cube.

   With one odd line of the second axis in each half the entries are the four-cube rings
   of §6, and the same extremes `1000621/256158936` and `1/216` come out of this
   independent route.
4. **Positivity there is not termwise (computed).** For fixed colours on the crossing
   legs, the half-lattice amplitude takes both signs as the pattern varies.

## 8. Open

- **Sign of a general lattice component.** `N_G > 0` in every evaluated case with the
  geometric labelling (§7), but no proof covers
  an arbitrary all-linear component. Mixed configurations multiply positive doubled weights
  by all-linear sums over a region that need not be reflection symmetric, so `c_V > 0` for
  even `L ≥ 4` is **not** established; what is proved is that the all-linear total and the
  doubled total are each strictly positive.
- **Generic connected coverings.** The exact count of a covering whose cubes are joined by
  many lines (such as the pseudo-random fixture in the issue) needs a contraction beyond
  the frontier method used here.
- **Uniform bound.** No connected literal-metric bound uniform in `L` is attempted. A
  special finite `Z > 0` or binary support is not a zero-free region.
- **Formalization.** The local identities of §2 and the counts of §6 are finite and
  decidable; none is ported to Lean.
