# Pure-cosmological ADW lattice reference as a signed covering model

Coordination: [issue #241](https://github.com/NetRxn/SK_EFT_Hawking/issues/241). Replay:

```bash
uv run python scripts/replay_adw_cosmological_reference.py            # core receipt
uv run python scripts/replay_adw_cosmological_reference.py --rings    # adds the four-cube ring survey
uv run python -m pytest tests/test_adw_cosmological_reference.py -q
uv run python scripts/research/adw_covering_sign_survey.py            # sign survey of §7, items 1–4
uv run python scripts/research/adw_matching_contraction.py            # matching basis and §7, items 5–9
uv run python scripts/research/adw_matching_contraction.py --tori 4 5 15                       # §7 item 9, first table
uv run python scripts/research/adw_matching_contraction.py --tori 4 8 32 --cube-covers --by-orbit --max-states 6000000   # second table (about 15 min, 6 GB)
uv run python -m pytest tests/test_adw_matching_contraction.py -q
uv run python scripts/research/adw_embedded_components.py --tori 16 16 --max-lines 16   # §7 item 10, 16 sites
uv run python scripts/research/adw_embedded_components.py --tori 18 28    # §7 item 10, other rows
uv run python scripts/research/adw_embedded_components.py --double-covers # §7 item 11
uv run python scripts/research/adw_embedded_components.py --site-sets 4 --sample 300 --seed 1   # §7 item 12
uv run python -m pytest tests/test_adw_embedded_components.py -q
uv run python scripts/research/adw_dyadic_nonvanishing.py --residue 4 2   # §7 item 13; also 8 1 and 16 1 (about 3 min)
uv run python scripts/research/adw_dyadic_nonvanishing.py --periods 1     # §7 item 14
uv run python -m pytest tests/test_adw_dyadic_nonvanishing.py -q
uv run python scripts/research/adw_prime_congruence.py    # §7 item 15
uv run python -m pytest tests/test_adw_prime_congruence.py -q
uv run python scripts/research/adw_large_volume_bounds.py    # §8, items 3 and 4
uv run python scripts/research/adw_large_volume_bounds.py --cnf box.cnf --doubled 23   # §8 item 4, for any SAT solver
uv run python -m pytest tests/test_adw_large_volume_bounds.py -q
```

**Status.** Exact finite-lattice mathematics with an executable exact-arithmetic replay.
Each statement below is labelled *proved* (argument given here), *computed* (exact replay)
or *open*. Nothing here is a Lean theorem, a lattice phase, a continuum statement or a
claim about physical gravity. Sections 1–6 were reviewed independently with separately
written code; the review record is on the pull request that introduced them. Sections 7
and 8 were added afterwards, in parts; each part carries its own review on the pull request
that added it.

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
their links are distinct. The argument uses only that: it holds on any periodic lattice
`Z⁴/Λ` on which the eight neighbours `x ± e_μ` of a site are distinct from each other and
from the site. Each coframe is a tail piece plus a head piece; a piece is linear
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

**All-linear component `G` with `n` sites, on a bipartite lattice** (all extents even, or
more generally `Z⁴/Λ` with `Λ` inside the even sublattice and distinct neighbours as in
§3)**.** Each link contributes
`C/16` and each site `t ε`. Applying `C` to all four legs of one site tensor gives
`det C · ε`, and on a bipartite graph every edge has exactly one end in each part, so
absorbing the `C` of every edge into the sites of one part turns the `C`-network into
`(det C)^(n/2) N_G`, hence

    w(G) = (3/16)^n (−1)^(n/2) N_G,
    N_G = Σ_(proper 4-edge-colourings c of G) Π_x sgn(axis ↦ colour at x).

On a rectangular lattice with even extents `n` is a multiple of 16 and the sign factor is
`+1`; on a general bipartite lattice `n/2` can be odd, and the factor is kept.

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
   same component. A component cut at the two dimers of one line has four legs, two on even
   and two on odd sites, and by §7 item 5 it is a combination `α M₁ + β M₂` of the two
   matchings of even legs with odd legs: `M₁` is the line's own pairing and `M₂` the
   re-paired one. The pairing of legs of equal parity does not occur. The line's own count
   is `16α + 4β` and the re-paired count is `4α + 16β`; the two-edge rule is the case
   `β = 0`.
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

The question is whether the weight of every all-linear lattice component is non-negative.
On a rectangular lattice with even extents that is `N_G ≥ 0`; on a general bipartite
lattice it is the sign of `(−1)^(n/2) N_G` (§4). Items 1–4 are replayed by the survey
script, items 5–9 by the matching-contraction script and items 10–12 by the
embedded-components script. The answer is no on some
sheared tori `Z⁴/Λ`: the staggered components of negative weight found there have
`Λ′ = Λ ∩ A₃` not inside `2Z⁴`, and so do not cover the 4-cube (item 9). Covering the
4-cube is not sufficient either: two-sheeted coverings of the cube with the lifted
labelling can have `N_G < 0`, but none of those is a component of a rectangular lattice
(item 11). The question is open for the components of rectangular lattices with even
extents, which are those of the declared construction (§9). Items 13 to 15 do not decide
any of these signs. They show by divisibility that `c_V ≠ 0` when `L` is a power of two, at
least 4 (items 13 and 14, replayed by the dyadic script), and when `L = 2p^r` for all but
five odd primes `p` (item 15, replayed by the prime-congruence script).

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

5. **Matching basis (proved).** Give every even site an upper epsilon and every odd site a
   lower one. Every edge then joins an upper index to a lower index, so a partial
   contraction of a component over equally many even and odd sites is an `SL(4)`
   invariant with equally many open legs of each parity, and

       ε^(a₁a₂a₃c) ε_(b₁b₂b₃c) = Σ_(σ ∈ S₃) sgn(σ) δ^(a₁)_(b_σ(1)) δ^(a₂)_(b_σ(2)) δ^(a₃)_(b_σ(3))

   makes it an integer combination of perfect matchings between its open legs on even
   sites and its open legs on odd sites. Joining two legs merges two matched pairs or
   closes a loop worth 4. A cut with `k` legs of each parity therefore needs at most `k!`
   matchings instead of `(2k − 1)!!` pairings, and no pairing of two legs of equal parity
   occurs. The script contracts any component this way in exact integers. It agrees with
   the pairing survey of item 3, with a dense contraction and with direct enumeration of
   colourings (computed).
6. **No induction on lines (computed).** In the notation of §5 item 3, flipping one line
   changes the count from `16α + 4β` to `4α + 16β`. If `α` and `β` were never negative the
   ratio would stay within `[1/4, 4]` and positivity would follow line by line from the
   tiled covering. It does not: with odd first-axis lines `(0,0,0)` and `(1,0,0)` and
   second-axis patterns `(224, 136)` (the bit masks of item 3 for the two halves, as read
   by `second_axis_lines`), flipping the second-axis line of bit 0 in the first half takes
   `10,060,181,236,875,264` to `2,139,371,870,355,456`, a ratio of `4.70`, so `β < 0`
   there. The matching coefficients of a cut component are not sign-definite.
7. **Three dimensions: the analogous count can be negative (computed).** Replace `ε_abcd`
   by `ε_abc` on a three-dimensional lattice. In the family of a `4 × 4` plane with one
   tiled axis, exactly 4 of the 65,536 members are negative. One is the *staggered*
   covering, in which every even site is paired with its forward neighbour along both
   plane axes; the other three are its images under reversing one or both plane axes.
   Their count is `−1,680` against `24⁴` for the tiled covering. On the
   full `4³` lattice the staggered covering has two 32-site components, each a honeycomb
   lattice on a torus with the same count `−1,680`. Positivity is therefore not a property
   of geometric labellings in every dimension, and an argument for it has to use dimension
   four.
8. **Four dimensions, two-axis family, further members (computed; not in the test
   suite).** The first 2,000 configurations of `--sample 2000 --seed 11`, with every line
   of both axes odd independently, are all positive; the smallest is
   `≈ 9.3 × 10⁻⁷ N_Q4⁴`. The run of 2,000 was made with the prototype of the script; the
   script reproduces its first 100 values. The staggered
   covering of the `4 × 4 × 2 × 2` torus, a single 64-site component of this family, has
   `N = 518,763,933,696 ≈ 2.48 × 10⁻⁷ N_Q4⁴` (`--wide`), the smallest value met in the
   family and still positive.
9. **Sheared tori: components of negative weight exist (`N_G` of the 24-site example
   computed by three methods, the tables by the matching basis; the weight follows from §3–§4, which are proved, and has no independent numerical
   control).** Let `Λ` be a sublattice of the even sublattice of `Z⁴` such that the eight
   neighbours `x ± e_μ` of a site are distinct modulo `Λ`. The torus `Z⁴/Λ` is bipartite
   with distinct links, which is all that §3 and §4 use, so the occupancy classes and the
   component weight `(3/16)ⁿ (−1)^(n/2) N_G` hold there. Its *fully staggered* covering
   pairs every even site with its forward neighbour along every axis. The even sites of
   one component are the points of `{x : Σ x_μ = c}` modulo `Λ`, so a component is the
   diamond lattice on a three-dimensional torus `A₃/Λ′`, `A₃ = {x : Σ x_μ = 0}`,
   `Λ′ = Λ ∩ A₃`, with one *cell* per even site and its four bond directions as axis
   labels. Over all sublattices `Λ′` of `A₃` of a given index for which the four
   neighbours of a site are distinct (no count vanishes):

   | Cells (sites) | Sublattices | With negative weight | Smallest and largest `N_G` |
   |---|---|---|---|
   | 5 (10) | 6 | 0 | `−576` … `−576` |
   | 6 (12) | 30 | 0 | `576` … `5,376` |
   | 7 (14) | 20 | 0 | `−9,216` … `−2,496` |
   | 8 (16) | 76 | 0 | `8,256` … `70,656` |
   | 9 (18) | 63 | 3 | `−55,296` … `42,624` |
   | 10 (20) | 120 | 0 | `8,256` … `1,069,056` |
   | 11 (22) | 72 | 0 | `−399,936` … `−40,896` |
   | 12 (24) | 298 | 36 | `−297,024` … `16,859,136` |
   | 13 (26) | 110 | 8 | `−4,157,376` … `497,664` |
   | 14 (28) | 266 | 0 | `25,344` … `268,763,136` |
   | 15 (30) | 270 | 48 | `−44,435,136` … `11,985,024` |

   An odd number of cells gives `(−1)^(n/2) = −1`, so there the weight is negative where
   `N_G` is positive, and its sign rests on `det C = −1`. With an even number of cells
   `(det C)^(n/2) = +1` and the sign of the weight is that of `N_G` alone. The smallest
   such case is the 24-site component with `Λ′` rows `(1,0,3)`, `(0,1,4)`, `(0,0,12)` in
   the basis `e_i − e_0`: `N_G = −297,024`, from 753,600 positive and 1,050,624 negative
   colourings. The three methods are the matching basis, the dense contraction of the
   survey script and direct enumeration. Its host lattice is `Z⁴/Λ` with
   `Λ = Λ′ + Z·(4,0,0,0)`, which has 48 sites, quotient group `Z₄ × Z₁₂` and two such
   components, one on each class of `Σ x_μ mod 4` in `{0,1}` and `{2,3}`.

   *A configuration of negative weight.* On that 48-site lattice take one class linear
   and staggered and make the other a doubled component, with its even sites doubled and
   its odd sites empty. The doubled component has loop sum `W_G = 15,526,746` over 94,362
   spanning 2-factors (`two_factor_loop_sum` of the replay script, in the slow tests), so
   the configuration has weight
   `(3/16)²⁴ · (−297,024) · (3/1024)¹² · 15,526,746 ≈ −6.6 × 10⁻³⁶`. The expansion of
   `c_V` on this sheared torus therefore has terms of both signs.

   *Scope.* None of the components of negative weight covers the 4-cube: their numbers
   of cells (9, 12, 13 and 15) are not multiples of 8. The only component of the first
   table that covers it is the cube itself, at 8 cells. A component on a rectangular
   lattice with even extents does (§3), and so does the staggered component on `Z⁴/Λ`
   exactly when `Λ′ ⊂ 2Z⁴`, that is when `Λ′` is a sublattice of `2A₃`; its number of
   cells is then a multiple of 8. Over all such sublattices (`N_G` is constant on orbits
   of the axis permutations, and one member of each orbit is evaluated):

   | Cells (sites) | Sublattices of `2A₃` | With negative weight | Smallest and largest `N_G` |
   |---|---|---|---|
   | 8 (16) | 1 | 0 | `38,016` (the cube) |
   | 16 (32) | 7 | 0 | `13,510,656` … `22,603,776` |
   | 24 (48) | 13 | 0 | `3,760,490,496` … `69,831,131,136` |
   | 32 (64) | 31 of 35 | 0 | `457,421,177,856` … `281,823,630,852,096` |

   At 32 cells four sublattices, in two orbits, are too wide for the script. The 64-site
   component of item 8 is one of the 31. The 32-cell row comes from the command in the
   header and is not in the test suite; the 16-cell row is in the fast tests and the
   24-cell row in the slow tests. The fast tests also pin one value of the 24-cell row and
   one of the 32-cell row, the staggered components of `6 × 2³` and `8 × 2³`.

   The negative examples above are therefore not evidence about the declared rectangular
   lattices, and no component of a torus `Z⁴/Λ` that covers the cube has been found with
   negative weight. Coverings of the cube that are not components of a rectangular
   lattice can be negative (item 11); whether one of those occurs on a sheared torus is
   not examined.

   On a rectangular lattice with even extents the fully staggered covering exists as
   well. With an extent 2 allowed its component is the cube on `2⁴`, a single-axis
   re-pairing on `4 × 2³` and the 64-site component of item 8 on `4 × 4 × 2 × 2`, all
   positive. On `4 × 4 × 4 × 2` and on `4⁴` it is one and the same 128-site graph, the
   torus `A₃/4A₃` with 64 cells, which is not evaluated: a cut between two layers of
   cells has 16 legs of each parity.

10. **The all-linear total can be negative without reflection planes (table computed;
    the negative total by two methods).** For every torus `Z⁴/Λ` of item 9's kind with
    16 to 28 sites, up to axis permutations and reversals, take the sum over the
    coverings in which every site is linear, each weighted by the product of
    `(−1)^(n/2) N_G` over its components. Classes with more than 14 lines are left out,
    except at 16 sites, where the two classes with 16 lines are evaluated.

    | Sites | Classes evaluated | Classes with a covering of negative weight | Smallest average sign | Total |
    |---|---|---|---|---|
    | 16 | 4 of 4 | 1 | `0.92` | positive in all |
    | 18 | 2 of 2 | 2 | `−0.30` | `−18,192,384` in one, `+768,384` in the other |
    | 20 | 3 of 3 | 2 | `0.94` | positive in all |
    | 22 | 1 of 1 | 0 | `1` | positive |
    | 24 | 11 of 15 | 8 | `0.68` | positive in all |
    | 26 | 3 of 3 | 1 | `0.89` | positive in all |
    | 28 | 10 of 10 | 7 | `0.87` | positive in all |

    The average sign is the total divided by the sum of the absolute weights. The negative
    case has Hermite rows `(1,0,1,2)`, `(0,1,1,4)`, `(0,0,3,3)`, `(0,0,0,6)`: twelve lines
    of length 6 and 4,096 coverings, each a single 18-site component, 2,304 of them of
    negative weight. No reflection of a single axis maps this `Λ` to itself, and no
    signed permutation of the axes that does is a reflection. Its total
    was recomputed by direct enumeration of the colourings of all 4,096 coverings (the
    compiled enumerator of the script, in the slow tests). On a rectangular lattice the
    same total is strictly positive by §5 item 5, so that positivity belongs to the
    reflection planes and not to the model. The coefficient `c_V` of this torus also
    contains the mixed and doubled configurations, which are not computed here.
11. **Two-sheeted coverings of the cube: 36 classes are negative, and none of them embeds
    (computed, exhaustive; criterion proved).** A two-sheeted covering of `Q4` with the
    lifted axis labelling is a `Z₂` voltage on the 32 edges up to exchanging the sheets
    over a vertex: `2¹⁷` coverings, 560 classes under the 384 labelled symmetries of the
    cube. Of these classes 36 have `N_G < 0`, from `−9,616,896` to `−13,824`, and none
    has `N_G = 0`. The most negative one has voltage on the edges `(1,1)`, `(1,2)`,
    `(1,3)`, `(2,2)`, `(5,1)` in the notation (vertex, axis) of the script; direct
    enumeration gives 60,964,224 positive and 70,581,120 negative colourings.

    *Embedding (proved).* Write a site of a rectangular lattice with even extents as
    `p = v + 2q`, `v ∈ {0,1}⁴`. A step along axis `a` changes `v_a` and leaves `q_b`
    alone for `b ≠ a`. In a component the function `q_b` is therefore constant along the
    edges of the axes other than `b`, and two sites over the same `v` differ in some
    `q_b`. For two sheets this says that the 3-cube through `v` perpendicular to `b`
    lifts to two disjoint copies. If no axis had both of its 3-cubes of that kind, the
    a vertex that lies, for every axis, on a side whose 3-cube does not lift trivially
    would have no such axis; so some axis `b` has both. The voltage can then be moved
    onto the edges of `b`: the component is, as a labelled graph, two pairs of 3-cubes
    joined along `b`, a single-axis re-pairing, positive by §5 item 4. Conversely those
    embed in a lattice of extent 4 along `b`.

    The 14 classes of this kind are positive: the trivial covering, two cubes, and 13
    connected ones with values from `13,510,656` to `434,006,016`. A direct list of every 32-site
    component of the `4⁴` lattice (item 12 with two sheets: 16,800 components with one
    site fixed) takes exactly these 13 values. None of the 36 negative classes embeds.
    So covering the cube with the lifted labelling does not make `N_G` non-negative; an
    argument has to use the coordinates `q_b`. The staggered tori of item 9 that cover
    the cube are not all of the embedding kind: the 32-site value `22,603,776` belongs to
    a covering that does not embed.
12. **Components of the `4⁴` lattice with 48 and 64 sites (computed, sample).** A set of
    sites is the site set of a union of components exactly when every axis line meets it
    in 0, 2 adjacent or 4 sites; it then has the same number `k` of sites in each parity
    class, and a line met in 4 sites has two pairings. With one site fixed there are 16
    such sets for `k = 1` (the cubes), 2,864 for `k = 2`, 178,512 for `k = 3` and
    5,264,888 for `k = 4`, the last with up to 32 full lines. Such a set need not carry
    a connected component: for `k = 2`, 1,792 of the 2,864 sets do. Random sets and
    pairings for `k = 4` gave 12,883 components with 48 or 64 sites, distinct as
    labelled subgraphs of the lattice (site sets anchored at one site). All are positive. The smallest values in
    that sample are `40,686,606,336 ≈ 7.4 × 10⁻⁴ N_Q4³` and
    `20,110,605,340,416 ≈ 9.6 × 10⁻⁶ N_Q4⁴`; they are not minima over the lattice. A
    48-site component re-paired along two axes and tiled in the other two has
    `8,832,129,024 ≈ 1.6 × 10⁻⁴ N_Q4³` (in the fast tests), and the two-axis family of
    items 3 and 8 holds the smallest values known for 64-site components of the `4⁴`
    lattice. The sample of 12,883 was made with the prototype of the script and is not in
    the test suite; the slow tests repeat a sample of 150 sets.

13. **`c_V ≠ 0` at `L = 4` (proved, with a computed finite count).** No sign and no
    estimate enters; the argument is divisibility by 2.

    *Reduction.* Let all extents be even and at least 4. In a configuration with `a`
    linear sites the doubled sites number `(V − a)/2`, so by §4

        c_V · 2^(5V) / 3^(V/2) = Σ_configurations 2^a 3^(a/2) Π N_G Π W_G.

    `N_G` and `W_G` are integers and `a` is a multiple of 16 (§3), so the left side equals
    `F` modulo `2¹⁶`, where `F` is the sum of `Π W_G` over the configurations without
    linear sites. If `2¹⁶` does not divide `F`, then `c_V ≠ 0`.

    *Group action.* By the formula for `W_G`, `F = Σ_X 3^m(X)` over pairs `X = (P, H)`:
    `P` makes every site doubled or empty, `H` is a spanning 2-factor of its occupied
    graph, and `m(X)` counts the cycles of `H` and of its complement. For `L = 2^k` the
    translations, the 16 axis reflections, the 8 axis permutations that preserve the split
    `{01|23}` and the exchange of `H` with its complement generate a 2-group `𝒢` of order
    `256 V`. It acts on the pairs and preserves `m`. Take an element that fixes `X` and a
    doubled site `x`, with axis permutation `p`. Its reflections are determined by `p` and
    the links chosen at `x`, and whether it exchanges `H` with its complement is
    determined by `p` and the axes of `H` at `x`. So the stabiliser of `x` in the
    stabiliser `S` of `X` is isomorphic to a subgroup `K` of the dihedral group of order 8.
    Counting the `V/2` doubled sites by `S`-orbits `i` with local groups `K_i` gives

        Σ_i 8/|K_i| = 4V/|S| = |𝒢X| / 64.

    So every orbit has at least 64 elements, and an orbit of `64 · 2^j` elements has local
    groups with `Σ_i 8/|K_i| = 2^j`. This is a finite list of cases. In each of them the
    script finds all pairs, whatever their translation period: it places one doubled site,
    then branches on the label of one further site at a time and closes the configuration
    under the symmetries found so far.

    *Count.*

    | `L` | Orbits with 64 elements | with 128 | with 256 | `F` |
    |---|---|---|---|---|
    | 4 | 20 | 258 | 6,153 | `256` modulo `512` |
    | 8 | 22 | 288 | not needed | `128` modulo `256` |
    | 16 | 22 | 296 | not needed | `128` modulo `256` |

    `m(X)` is even on every listed orbit with 64 elements, and at `L = 4` on those with
    128, so there `3^m(X) ≡ 1` modulo 8. At `L = 4`, `F ≡ 64 · 20 + 128 · 258 + 256 · 6153 =
    256 · 6287` modulo 512, because the larger orbits have at least 512 elements. Hence `F`
    is divisible by `2⁸` and not by `2⁹`, and `c_V ≠ 0`. At `L = 8` and `L = 16`, `F` is
    divisible by `2⁷` and not by `2⁸`.
14. **`c_V ≠ 0` for every `L = 2^k ≥ 4` (proved, with a computed finite search).** A pair on
    `(Z/L)⁴` lifts to a pair on `Z⁴`, and its stabiliser lifts to a group with the same
    local groups. Run the search of item 13 on `Z⁴` with `Σ_i 8/|K_i| ≤ 2`, propagating only
    inside a finite box, and stop at a node when the group generated by the symmetries found
    so far contains the translations `16 Z⁴`. Restricting the propagation to a box can miss a
    contradiction but never discards a pair. All branches stop, after 2,647 nodes. So for
    `L = 2^k ≥ 16` every pair in an orbit with 64 or 128 elements is invariant under
    `16 Z⁴`, and these pairs are the same ones as at `L = 16`: 22 orbits and 296 orbits.

    On an orbit with 64 elements `m(X)` is even for every such `L`. There `S` is transitive
    on the doubled sites with the full dihedral group at each. That group contains an
    element that exchanges the axis pairs `{0,1}` and `{2,3}`, which are the axes of `H` and
    of its complement at the site. So `S` contains an element that exchanges `H` with its
    complement, and `H` and its complement have equally many cycles. Therefore
    `F ≡ 64 · 22 + 128 · 296 = 128 · 307` modulo 256, `F` is divisible by `2⁷` and not by
    `2⁸`, and `c_V ≠ 0`.

    With period 8 in place of 16, 16 branches do not stop. They account for the
    8 orbits with 128 elements that `L = 16` has beyond the 288 of `L = 8`.

    *Scope.* The argument gives neither the sign nor the size of `c_V`, and it uses that
    `𝒢` is a 2-group, so it does not cover even `L` that are not powers of two. What it
    provides is a legitimate normalization: at these sizes expectation values at the
    pure-cosmological point are defined for every `g₁ ≠ 0`. That is not evidence of a phase
    with a metric. The substitution `ψ → e^(iπ/4) γ₄ ψ`, `ψ̄ → ψ̄ γ₄`, `U_L ↔ U_R` is an exact
    symmetry at `g₂ = 0` for even `V`; it multiplies the coframe bilinear metric by `i`, so
    every correlator of two metrics vanishes there
    ([derivation and review](https://github.com/NetRxn/SK_EFT_Hawking/issues/364#issuecomment-8117207396)).

15. **A congruence modulo odd primes, and `c_V ≠ 0` for most `L = 2p^r` (proved).** Let
    `Λ ⊂ Λ₀` be sublattices of finite index in the even sublattice of `Z⁴`, let the index
    `[Λ₀ : Λ]` be a power of an odd prime `p`, and let the eight neighbours of a site be
    distinct modulo `Λ`. On `Z⁴/Λ₀` they may coincide; such neighbours are then joined by
    parallel links. Let `c(Λ₀)` be the sum of the weights of §4, with one link moment per
    occupied link, over the configurations of `Z⁴/Λ₀` that satisfy the rules of §3 link by
    link. Then

        c_V(Z⁴/Λ) ≡ c(Λ₀)   modulo p,

    as an identity between rational numbers whose denominators are powers of 2.

    *Proof.* `c_V` is a sum of products of local weights. A linear site carries `−3/16`
    on one parity class and `3/16` on the other, times the sign of its four edge colours. A
    doubled site carries `3/1024`, and `3^(c(H) + c(G∖H))` counts the ways to give each
    cycle one of three colours, recorded on its links. Let `𝒯 = Λ₀/Λ` act by translation on configurations with these colours. It
    preserves the parity classes, the occupancy rules and the weights, and its order is a
    power of `p`, so orbits with more than one element contribute multiples of `p`. The
    invariant configurations are the lifts of the configurations on `Z⁴/Λ₀`; an invariant
    colouring gives one colour to all cycles above a cycle of the quotient. A lift has the
    weight of the quotient configuration raised to the power `|𝒯|`, which is congruent to
    that weight modulo `p` by Fermat's theorem. For `p = 3` both sides are 0.

    *Two known quotients.* For `Λ₀ = 2Z⁴` and for the two-site lattice every site has one
    neighbour per axis, reached by two parallel links. A linear site then has only linear
    neighbours, and an empty site needs all its four neighbours doubled. So the
    configurations are the all-linear ones and the two in which one parity class is
    doubled, each with one of the two links chosen on every edge:

        c(2Z⁴) = 2³² [ (3/16)¹⁶ · 38,016 + 2 (3/1024)⁸ · 317,466 ] = c₁₆,
        c(two sites) = 2⁴ [ −(3/16)² · 24 + 2 (3/1024) · 54 ] = −135/16.

    These are the values of §6.

    *Consequence.* The numerator of `c₁₆` is
    `26811829601909037 = 3¹¹ · 7 · 373 · 2089 · 27749`. So `c_V ≠ 0` on `(Z/2p^r)⁴`,
    `r ≥ 1`, for every odd prime `p` other than 3, 7, 373, 2089 and 27749, for example at
    `L = 10, 22, 26, 34, 38, 46, 50`. The same holds for rectangular extents `2p^(r_i)`
    with all `r_i ≥ 1`. For the five exceptional primes the residue is zero and nothing
    follows. In the same way `c_V ≠ 0` on every torus `Z⁴/Λ` with `2p^r` sites, `Λ` in the
    even sublattice, distinct neighbours and `p ≥ 7`. If `c_V ≠ 0` at some even `L₀ ≥ 4`,
    then `c_V ≠ 0` at `p^r L₀` for all but finitely many `p`; by items 13 and 14 this
    applies to `L₀ = 2^k`, where the exceptional primes are not known.

    *Check (computed).* Without the factor `(3/16)^V` the all-linear class of the two-site
    lattice gives `−384`, that is 1 modulo 11 and 6 modulo 13. The all-linear totals of
    item 10 on the torus with 22 sites and on the three tori with 26 sites have these
    residues.

    The congruence gives neither the sign nor the size of `c_V`. As in item 14, what it
    provides is a legitimate normalization for every `g₁ ≠ 0`, not evidence of a phase with
    a metric.

## 8. Large volume around the cube tilings

The question is whether the pure-cosmological point (`g₂ = 0`, zero source) orders the
coframe bilinear metric in large volume. Two-metric correlators vanish there (§7 item 14),
so the first correlator that can show order has four metrics. Item 1
is a selection rule, items 2 and 3 are bounds, item 4 is computed, and item 5 states what
they leave open. The lattice is `(Z/L)⁴` with even `L ≥ 4` unless stated.
`z = (3/16) · 38,016^(1/16) ≈ 0.3625` is the weight per site of a tiling by 16-site cubes.

1. **Each occupied component holds a multiple of four metrics (proved).** Insert `k` metrics,
   each a product of two coframes at its site contracted over the internal index, and let a
   component of the occupied links have `N` sites, contain `k` of the metrics and have
   cosmological vertices of total multiplicity `M = Σ m_x`. Saturation gives `8N` generators,
   two for each coframe, so `4N = 4M + 2k`. Every piece uses one generator on each parity
   class of sites, so the component has equally many even and odd sites and `N` is even. The
   substitution `ψ → γ₄ψ`, `ψ̄ → ψ̄γ₄`, `U_L ↔ U_R` on this component alone preserves its Haar
   and Berezin integrals and its set of occupied links; it leaves the metric invariant and
   reverses three of the four coframes, so each cosmological vertex changes sign. The
   component therefore vanishes unless `M` is even, and `k = 2(N − M)` is a multiple of four.

   So a four-metric correlator, however its insertions are grouped, is carried only by
   configurations with all four in one occupied component. At the pure-cosmological point
   long-range metric order needs long components.
2. **No component outweighs the cube per site (proved).** For an all-linear component with
   `n` sites and a doubled component with `n` sites, doubled and empty together,

       |N_G| ≤ 38,016^(n/16),        W_G ≤ 317,466^(n/16),

   and the cube attains both. The same holds for unions of components.

   *Proof.* Cut the lattice into its `L` layers perpendicular to one axis. The contraction
   is `Tr M₁ M₂ ⋯ M_L`, with `M_t` the real matrix from the lower to the upper legs of layer
   `t`; sites outside `G` contribute 1, and where no link crosses the leg space is
   one-dimensional. Hölder's inequality for Schatten norms and `L ≥ 4` give
   `|Tr M₁ ⋯ M_L| ≤ Π_t ‖M_t‖_L ≤ Π_t ‖M_t‖₄`. Here `‖M_t‖₄⁴ = Tr (M_t M_tᵀ)²` is the
   contraction on a lattice of length 4 along this axis whose layers are alternately layer
   `t` and its mirror image. The mirror image carries the same real tensors with the same
   axis slots, so no sign appears. Repeat for the other three axes. The bound that remains
   is a product over the sites `x` of the 256th root of a contraction on `4⁴` in which every
   site has the occupied directions of `x` or their mirror image.

   For a linear `x` this is the tiling by 16 cubes, with value `N_Q4¹⁶`. The loop sum `W` is a
   network of one nonnegative tensor, symmetric in its four legs: each link is in `H` or not
   and has one of three colours. For a site with one link per axis the graph is again 16
   cubes. An axis on which an empty site has both links closes into a 4-cycle, which is the
   graph of a square, and an axis on which it has none gives four disjoint copies. The graph
   is 16 cubes in every case, with value `W_Q4¹⁶`. ∎

   There are `2^(4L³)` all-linear coverings, so with §5 item 5 the all-linear sum is
   `z^(L⁴) exp(O(L³))`: as `L → ∞` its free energy per site is that of the cube tilings.
3. **Doubled components that fill a region lose a fixed factor per site (proved).** For a
   finite region `B` of `Z⁴`, the sum over all ways to fill `B` with doubled components is

       Σ_G (3/1024)^|D| W_G ≤ (27/32)^|B| z^|B|.

   *Proof.* By item 2 each doubled site can be given the weight `u z²`,
   `u = (317,466 / 38,016)^(1/8) / 12 < 0.10866`. Visit the sites in lexicographic order and
   give a link the factor `a = 8/5` if its earlier end is doubled and `b = 3/5` if it is
   empty, to be divided out at the later end. A site with `k ≥ 1` links from earlier sites
   has a determined role. If it is doubled, its later links lie on the axes not yet used,
   which leaves at most one choice and the factor `u a^(4−k) / b^k`. If it is empty, there are
   at most `C(4,k)` choices, with factor `C(4,k) b^(4−k) / a^k`. The largest of these eight
   numbers is `27/32`, for an empty site with `k = 2`. For `k = 0` the two roles together give
   less than `0.842`. ∎

   On the torus only `O(L³)` sites touch a wrapping link, which changes the bound by a factor
   `exp(O(L³))`. So configurations in which doubled components occupy every site have
   exponentially smaller total weight than the tilings. With the number of regions and the
   bound of item 2 for the linear remainder, the same holds for a fraction of at least 97% of
   the sites. Smaller fractions are not excluded. The comparison is with the weight of the
   tilings: no lower bound on the full `c_V` is proved.
4. **Defects of the tilings (computed).**
   - *Lines of one axis.* Re-pair the set `S` of the eight parallel lines of one column of
     cubes and leave the rest tiled. In the notation of §5 item 4 the weight relative to the
     tiling is `Tr (ρ_S / N_Q4)^(L/2)`, so in a long column the factor per pair of layers is
     the largest eigenvalue of `ρ_S / N_Q4`. In floating point it is 0.250 for one line, 0.444
     for two adjacent lines and 0.545 for a face, the largest value for any `S` other than
     none or all of the lines. The sum over the 256 sets, divided by the tiled value, is 26.7
     at length 4, 3.96 at 8, 2.08 at 16 and 2.0004 at 32. The limit 2 counts the two tiled
     patterns.
   - *Doubled components.* A doubled cube has `(3/1024)⁸ · 317,466 / z¹⁶ ≈ 1.9 × 10⁻⁸` of the
     weight of a linear one, for each of its two roles. In an open box `4⁴` every other doubled
     component has at least 48 sites, and one has exactly 48: the `4 × 4` square without its
     corners, times a `2 × 2` square. The lower bound is the unsatisfiability of a
     propositional formula that the script writes. A SAT solver decided it in about a minute;
     no proof certificate was checked, and the run is not in the test suite.
5. **Conjecture (open).** *In large volume the pure-cosmological point is a frozen crystal of
   independent 16-site cubes with rare local defects; the four-metric correlator decays
   exponentially and there is no metric order.* If it holds, this strong-coupling limit of the
   regulator is a lattice artefact and not a phase with a metric. A proof along the lines of
   items 1–4 lacks at least the following.
   - *A gap.* Item 2 does not show that coverings re-paired along several axes are strictly
     smaller. Item 4 shows it for one axis.
   - *A convergent sum over connected doubled components, and over mixed defects.* Item 3
     fixes the region. If instead a component is explored from one of its sites, in both
     directions along each axis, the same method with the best choice of `a` and `b` gives a
     growth of 2.76 per site, where less than 1 is needed. Factors that depend on the axis or
     on the direction do not lower this, by convexity. The count includes continuations that
     never close, so a better count has to use the geometry of several sites at once.
   - *The degeneracy of the tilings.* Along one axis every column of cubes can be shifted by one
     site at no cost, so there are at least `2^((L/2)³)` tilings of equal weight, and a contour
     expansion has to be made around all of them.
   - *Insertions.* Items 2 and 3 bound components without metrics. The numerator of the
     correlator needs the same bounds for a component that contains the four insertions.

   The basis of this picture would be removed by a sequence of all-linear components `G`
   other than the cube with `|N_G|^(1/n)` tending to `38,016^(1/16)`, `n` the number of sites
   of `G`, or by a sum over connected defects that diverges relative to the tilings. The weight
   per site of the whole lattice is not the test: one re-paired line changes it by a factor
   that tends to 1. Nothing here concerns `g₂ ≠ 0`.

## 9. Open

- **Sign of a component of a rectangular lattice.** Components of negative weight exist
  on sheared tori (§7 item 9), and coverings of the 4-cube with negative count exist
  already with two sheets (§7 item 11), but none of them embeds in a rectangular
  lattice. Every component evaluated that does embed is positive: the families of §5
  and §7 items 3, 8 and 12. No proof is known. Item 7 shows that one has to use
  dimension four, and item 11 that it has to use the embedding, that is the coordinates
  `q_b` that are constant along the axes other than `b`, and not only the covering of
  the cube with its labelling. The smallest untested member of the staggered family on
  a rectangular lattice with all extents at least 4 is the 128-site component at
  `L = 4`. If some component of a rectangular lattice is negative, `c_V > 0` cannot
  follow from signs alone and needs a bound on the mixed configurations. In either case
  `c_V > 0` for even `L ≥ 4` is **not** established; what is proved is that the
  all-linear total and the doubled total are each strictly positive, and that `c_V ≠ 0`
  when `L` is a power of two (§7 items 13 and 14) and for most `L = 2p^r` (§7 item 15).
- **`c_V ≠ 0` for the other even `L`.** §7 item 15 leaves open `L = 2p^r` for
  `p = 3, 7, 373, 2089, 27749`, and it is not effective when `L` has another form, such as
  12 or 30. The first open cases are `L = 6`, `12` and `14`. For `L = 2^k m` with `m > 1`
  odd, a group of order a power of two is not transitive on the sites, so the list of §7
  item 13 does not apply either.
- **Wide components.** The matching basis reaches cuts with about ten legs of each parity.
  The 128-site staggered component and a generic covering of all 256 sites (such as the
  pseudo-random fixture in the issue) need more: a transfer method that uses the
  translation symmetry of the staggered component, or a sign-problem-free sampler.
- **Metric order in large volume.** The conjecture of §8 item 5, with the missing
  estimates listed there. No connected literal-metric bound uniform in `L` is proved. A
  special finite `Z > 0` or binary support is not a zero-free region.
- **Formalization.** The local identities of §2 and the counts of §6 are finite and
  decidable; none is ported to Lean.
