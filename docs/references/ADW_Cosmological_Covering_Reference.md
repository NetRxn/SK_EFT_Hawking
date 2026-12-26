# Pure-cosmological ADW lattice reference as a signed covering model

Coordination: [issue #241](https://github.com/NetRxn/SK_EFT_Hawking/issues/241). Replay:

```bash
uv run python scripts/replay_adw_cosmological_reference.py            # core receipt
uv run python scripts/replay_adw_cosmological_reference.py --rings    # adds the four-cube ring survey
uv run python -m pytest tests/test_adw_cosmological_reference.py -q
```

**Status.** Exact finite-lattice mathematics with an executable exact-arithmetic replay.
Each statement below is labelled *proved* (argument given here), *computed* (exact replay)
or *open*. Nothing here is a Lean theorem, a lattice phase, a continuum statement or a
claim about physical gravity. Independent review of this note is pending.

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
  end. The neighbour cannot have multiplicity 2 (it would then need ten generators), so it
  has multiplicity 1.
- `m_x = 2`: no neighbour piece reaches `x`, and parity puts both pieces of each axis on
  the same link. Its four occupied links end on sites of multiplicity 0.
- `m_x = 0`: all eight generators come from four links that each carry two pieces from a
  neighbour of multiplicity 2.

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
`C/16` and each site `t ε`. Because `C` is a signed permutation matrix on a bipartite
graph, the `C`-network equals `(det C)^(n/2) N_G`, hence

    w(G) = (3/16)^n (−1)^(n/2) N_G = (3/16)^n N_G,
    N_G = Σ_(proper 4-edge-colourings c of G) Π_x sgn(axis ↦ colour at x).

Up to the fixed sign that makes the axis colouring positive, `N_G` is the multilinear
coefficient of `Π_e w_e` in `det(B_w)⁴` for the weighted biadjacency matrix `B_w`, an
Alon–Tarsi-type signed count.

**Doubled component with `|D|` doubled sites.** The two `ε` tensors give 24, the Taylor
factor is `1/2`, the four links give `K/16` each, and the scalar contraction is the loop
sum of the 16-site note, which holds on any 4-regular bipartite graph:

    w = (3/1024)^|D| W_G,     W_G = Σ_(spanning 2-factors H) 3^(c(H) + c(G∖H)) > 0.

**Complete reference.** `c_V` is the sum over all `(A, D, E)` configurations of the product
of these component weights: a vertex model with site-local weights and three link states
(empty, vector channel, scalar channel). This is the transfer contraction.

## 5. Consequences

1. **Odd volume: `c_V = 0` (proved).** Each axis carries exactly `V` link-linear pieces and
   link parity needs an even number on every link. For odd `V` no term survives, on any
   periodic lattice of any shape. *The pure-cosmological point has no normalized reference
   on an odd-volume lattice.*
2. **Doubled components are strictly positive (proved).**
3. **Two-edge sums (proved).** A network with two open legs is `SO(4)`-invariant, hence
   proportional to `δ`. If one line re-pairing joins components `G₁, G₂`, then
   `N = N_(G₁) N_(G₂) / 4`.
4. **Single-axis re-pairings are positive (proved for `L = 4`).** If only lines of one axis
   are re-paired relative to the tiled covering, `N = Tr ρ_S² > 0`, the purity of the cube
   tensor reduced to the re-paired legs.
5. **The all-linear total is reflection positive (proved, every even `L ≥ 4`).** Reflect
   across the pair of bond hyperplanes of one axis. Both dimer patterns of every line are
   reflection symmetric, crossing edges join mirror sites, and the site tensor is real and
   axis-ordered, so `Σ_coverings N_G = Σ_(p₀, r) T(p₀, r)² ≥ 0`. Keeping only the
   nonnegative term in which every line of that axis has the same pattern leaves a product
   of `L/2` identical two-layer slabs; each slab sum is reflection positive in the next
   axis, and iterating over the four axes gives

       Σ_(all-linear coverings) w(G) ≥ (3/16)^(L⁴) · N_Q4^((L/2)⁴) > 0.

6. **Signs are not termwise trivial (computed).** `Q4` has 44,160 proper 4-edge-colourings
   and 3,072 of them carry a minus sign; `N_Q4 = 38,016`.

## 6. Exact values (computed)

| Quantity | Value |
|---|---|
| One-site `J⁴` coefficient (convention check against the recorded value) | `25/128` |
| Two-site lattice, eight anchored links, direct extraction without any occupancy filter | `∫D₀D₁ = −27/2`, `∫D₀² = ∫D₁² = 81/16`, `c₂ = −135/16` |
| Same from §4 | `(1/8)⁴ t² · 24 · det C = −27/2`; `24 (1/8)⁴ 2⁴ · 54 = 81/16` |
| Tiled cube | `N_Q4 = 38,016` |
| Loop sum on `Q4` | `W = 317,466` over 2,970 two-factors |
| 16-site doubly anchored torus | `c₁₆ = 26811829601909037/70368744177664 ≈ 381.019` |
| `L = 4`, tiled covering (16 cubes) | `(3/16)²⁵⁶ · 38016¹⁶ ≈ 1.47 × 10⁻¹¹³` |
| `L = 4`, connected covering of all 256 sites (15 re-paired lines along a path of cubes) | tiled value `/ 4¹⁵ ≈ 1.37 × 10⁻¹²²` |
| Two cubes, two re-paired lines | `N / N_Q4² = 53/243` |
| Four cubes joined in a ring, one re-paired line per side, all 4,096 choices | `N / N_Q4⁴` between `0.003906` and `1/216`, all positive |

The two-site value is negative: there the all-linear class has `n = 2`, so
`(det C)^(n/2) = −1`, and it outweighs the two doubled classes. On the 16-site torus the
all-linear class supplies `12784876137/33554432` of `c₁₆` and the two checkerboards
together about `1.5 × 10⁻⁵`.

Controls in the replay: flipping the relative sign inside the coframe is the substitution
`ψ → −ψ` on one sublattice and leaves the two-site value unchanged; putting `γ` on the wrong
side of the link in the backward hop, merging the two anchors of an axis, or dropping the
Taylor factorial each change it (`81/8`, `−81/4`, `−27/8`).

## 7. Open

- **Sign of a general component.** `N_G > 0` in every evaluated case, but no proof covers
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
