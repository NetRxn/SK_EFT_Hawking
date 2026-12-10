# Rotating acoustic Kerr–Schild certificate

[Issue #253](https://github.com/NetRxn/SK_EFT_Hawking/issues/253) concerns a
sourced classical analogue on a locally flat reference. The metric,
connection, curvature and sources are defined in a stationary coordinate
chart in [AcousticKerrSchild.lean](../../lean/SKEFTHawking/DoubleCopy/AcousticKerrSchild.lean).
The proof uses ordinary radial derivatives of the metric entries and
Christoffel coefficients. The Maxwell divergence uses the background
connection, while the mixed Ricci tensor uses the full acoustic connection.

## Local chart and sources

Set τ = ct, a = A/c, b = B/c and Q = a² + b². In the original coframe
`(dτ, dr − a dτ/r, r dθ − b dτ/r, dz)`, take r > 0 and r ≠ a. The
ingoing differentials are

```text
dv = dτ + dr/(1 − a/r)
dφ = dθ + (b/r²) dr/(1 − a/r).
```

The radial shifts have local primitives on this domain. The two metric
pullbacks in Lean check the differential matrices entry by entry. In the
ingoing chart the metric is `g = η_b + H k²`, with `H = Q/r²` and
`k = dv`. The reference `η_b` keeps the azimuthal shift and has lapse
`f₀ = 1 + b²/r²`. Use `dt₀ = dv − dr/f₀`,
`dφ₀ = dφ − (b/r²)dr/f₀`, `T = t₀ + bφ₀` locally, and
`R = √(r² + b²)`. The cylindrical pullback gives
`−dT² + dR² + R²dφ₀² + dz²`. Its Jacobian determinant is `r/R`,
and the direct curvature calculation also gives zero in all background
components. The covector `k` satisfies `k(∂v) = 1`, raises to `∂r` in
both metrics, and the radial generator is affinely parametrized.
The shared stationary generator `∂v` is `∂T` in the flat chart.

Take `F = d(Hk)`, `Jⁱ = ∇ⱼFʲⁱ` on η_b, and the curvature sign
`Rᵃₖᵢⱼ = ∂ᵢΓᵃⱼₖ − ∂ⱼΓᵃᵢₖ + ΓᵃᵢₘΓᵐⱼₖ − ΓᵃⱼₘΓᵐᵢₖ`, the component identities are

```text
J = (−4Q/r⁴, 0, −8bQ/r⁶, 0) = −2 Ric(g)^i_v
□η_b H = 4Q/r⁴ + 8b²Q/r⁶ = −J^T
Scal(g) = 2Q/r⁴.
```

For Q > 0 the vector current and scalar source are nonzero. The nonzero
sources and Ricci trace are incompatible with the vacuum copy and
Maxwell-only electrovac interpretations. The gauge field is
constructed on the reference metric as a mathematical analogue.
The original no-flow lab background has its own rank-one obstruction,
proved from the two principal minors of the metric difference. The distinct
same-metric alignment and fluid-source results of
[issue #222](https://github.com/NetRxn/SK_EFT_Hawking/issues/222) retain
their original assumptions.

The local stationary prescription follows
[Monteiro, O’Connell and White, §3](https://arxiv.org/abs/1410.0239).
The upstream [stationary Kerr–Schild formalization](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Geometry/Lorentz/KerrSchildDoubleCopy4D.html)
works with a Cartesian Minkowski background and serves as a sign and
formulation comparator. This module uses the repository's pinned imports.

## Scoped controls

With the ingoing chart, radius, azimuthal shift and `k = dv` fixed, the
general lapse `f_bg` gives
`Ric[φ,φ] = −r f_bg′ − 2b²/r²`. Flatness implies
`f_bg = C + b²/r²` on a connected radial interval. On an exterior ray
with `g_vv → −1`, the constant is `C = 1`. The pullback and curvature proof
establish sufficiency for that choice.

On the periodic exterior the angular loop at fixed `t₀` sends
`(T,φ₀)` to `(T + 2πb,φ₀ + 2π)`. The inverse norm of `dt₀` is
`−r²/R² < 0`, giving a single-valued temporal function there. For the phase
`−νt₀ + mφ₀` with integer `m`, the fixed-`T` angular index is `m + bν`.
The increment along the helical loop is `2πm`. This controls the exterior
boundary condition without an axis extension or a wave spectrum claim.

## Replay

Run the separate SymPy calculation and pinned Lean build:

```sh
uv run python scripts/replay_acoustic_kerr_schild.py
cd lean
lake build SKEFTHawking.DoubleCopy.AcousticKerrSchild
lake build SKEFTHawking.ExtractDeps
```

The symbolic replay starts from the coframe and metric matrices and uses
matrix inversion plus coordinate differentiation. It checks the lab and
flat pullbacks, all background curvature components, all source components,
the arbitrary-lapse angular Ricci identity, and the exterior controls.
It also checks the sign flip under `b ↦ −b`, the nonrotating limit, the
zero-amplitude limit, the comparison `E² = 6KH` against the #222 Weyl scale,
and the exact sample `(a,b,r) = (−1,1,2)`, for which
`(Jᵛ,Jᵠ,□H,Scal) = (−1/2,−1/4,3/4,1/4)`.

## The z-independent principal-cone obstruction

The quotient by the constant orthogonal z factor has coordinates `(v,r,φ)`
and metric

```text
g = [[-1+Q/r², 1, -b], [1, 0, 0], [-b, 0, r²]].
```

Its determinant is `−r²`, so the ingoing quotient remains regular for every
`r>0`, including a horizon. Its signature is Lorentzian: the `(v,r)` block
has negative determinant and the determinant of the full quotient is negative.
Use `P = Ric − Scal g/4` and `C_ijk = ∇_k P_ij − ∇_j P_ik`. The Lean
certificate computes the connection and curvature with three-direction sums
(`quotient_connection`, `quotient_curvature`), the quotient Ricci contraction,
and the covariant derivative of its Schouten tensor. It proves

```text
acoustic_cotton_rvr:     C_rvr = −6Q/r⁵,       r > 0
acoustic_cotton_nonzero: C_rvr ≠ 0,             r > 0 and Q > 0
background_cotton_zero: C_ijk(η_b) = 0,        r > 0, all i,j,k
```

Thus the component is bound to the metric-derived connection, curvature and
actual radial differentiation on an open positive-radius neighborhood. The
certificate is not merely an identity between scalar rational expressions.
The independent SymPy replay recomputes the intrinsic 2+1 connection and all
Cotton components from the quotient matrices. It also checks `C_vvr`, both
cloud sample values, the curved nonrotating control and the zero-Q limit.
For the physical family set `Q=a²+b²`; positivity excludes only zero flow.

The remaining geometric bridge is explicit and **not Lean-certified** here.
At a point, two nondegenerate Lorentz quadratic forms with identical null
cones are proportional. In an orthonormal coframe this follows by testing
`(1,±1,0)`, `(1,0,±1)` and `(1,1/√2,1/√2)`; the cross terms vanish and the
spatial block is a scalar multiple of the identity. Under a smooth local
diffeomorphism the proportionality factor is smooth and nowhere zero.
Conformal equivalence to a flat metric then forces the three-dimensional
Cotton tensor to vanish. The pinned Mathlib/Physlib source search supplies
no Cotton transformation/conformal-flatness theorem; a manifold/chart
identification and this naturality/conformal-vanishing implication remain
outside the coordinate certificate. No new axiom or pin change fills that gap.

Combining that standard geometric implication in prose with the certified
nonzero component excludes local identification of the two z-independent
scalar/axial principal cones on any nonempty open `r>0` patch with `Q>0`.
Multiplication of a field by a smooth nowhere-zero scalar and addition of a
lower-order dust-response term preserve the principal cone. This concerns
only those two principal symbols. It gives no universal EM obstruction,
nonlocal obstruction, special-solution obstruction or dynamical-stability
claim. The sourced classical analogue interpretation of the certificate
above is unchanged.
