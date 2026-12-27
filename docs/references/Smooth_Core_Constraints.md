# Conditional smooth core: analytic pressure test

Scope: [#258](https://github.com/NetRxn/SK_EFT_Hawking/issues/258), its
[three-moment refinement](https://github.com/NetRxn/SK_EFT_Hawking/issues/258#issuecomment-7574497067),
and the conditional exterior matter model in
[#255](https://github.com/NetRxn/SK_EFT_Hawking/issues/255).
The sourced classical analogue and fixed reference in merged
[#254](https://github.com/NetRxn/SK_EFT_Hawking/pull/254) retain their stated scope.

## Conventions and the exterior

Use `(t₀,R,φ,z)`, `r²=R²−b²`, `Q>0`, `b≠0`, `R>|b|`, and
`A=Q/(R²−b²) dt₀` up to the exact radial gauge term. The matter convention is
`jᵃ=∇ν Fᵃν=−Jᵃ` relative to the certificate's `Jᵃ=∇ν Fνᵃ`.
These signs must not be interchanged. In this convention

```text
Gᵗ = R Fᵗᴿ = −2Q/(R²−b²)
Gᵠ = R Fᵠᴿ = −2bQ/(R²−b²)²
(Gᵃ)′ = R jᵃ
uᵗ = 1,  uᵠ = 2b/(R²−b²),  uᴿ = uᶻ = 0
n = 4Q/(R²−b²)²,  j = n u
ρ = 2Q²/[b²(R²−b²)²],  α = n/ρ = 2b²/Q.
```

Direct coordinate differentiation verifies normalization, current and
`ρ aᴿ = Fᴿ_μ jμ`, with `aᴿ=−4b²R/(R²−b²)²` and
`(F·u)ᴿ=−2QR/(R²−b²)²`. This is a check of the exterior equations
needed for this pressure test, not completion of every acceptance item in #255.
The `b=0` exterior static pressureless interpretation already fails force
balance for nonzero charge and finite mass density; the construction below
therefore assumes `b≠0`.

## Geometry and collars

For an unchanged connected flat extension that preserves the exterior Killing
action, the flat-space Killing identity makes `B=∇K` parallel. On the exterior
`B` is the unit spatial rotation generator, `P=I+B²` is parallel, and `PB=0`.
Consequently `PK` is parallel with norm `−b²`. It cannot vanish at a smooth
axis `K=0`. This argument needs preservation of that Killing action; it does
not forbid changes to geometry, symmetry or topology.

The relaxed cap uses

```text
ηcap = −(dt₀+w(R)dφ)² + dR² + R²dφ² + dz²,  w=bχ,
|b| < R₁ < R₂ < Rm,
0 ≤ χ ≤ 1, χ=0 for R≤R₁, χ=1 for R≥R₂.
```

The axis has an open flat neighborhood, so no `dφ` singularity reaches it.
Throughout the cap `|w|<R` for `R>0`, and
`ηcap⁻¹(dt₀,dt₀)=−1+w²/R²<0`. The metric equals the exterior on an
open collar. Smoothness of χ and equality on a neighborhood give matching
jets and no metric thin shell. The reference is generally curved in its
transition; no Einstein equation has been solved for it.

**This cap cannot carry its own gravity with ordinary matter.** Put `f=w′/R`.
The two angular null directions give `Ric(k±,k±)=f²±f′`. Einstein's equation
with positive coupling and a total stress obeying the null energy condition
would need `|f′|≤f²`. Since `f=0` on the flat inner collar, Grönwall's
inequality then forces `f=0` throughout, so w could never change. No cutoff or
material law avoids this for the metric form above; a different metric family
might. The argument is analytic, not Lean-proved
([derivation](https://github.com/NetRxn/SK_EFT_Hawking/issues/258#issuecomment-7587302283)).
The fixed-background construction below is unaffected.

Choose a smooth circular velocity by prescribing `Ω=uᵠ` and setting
`uᵗ=√(1+R²Ω²)−wΩ`. It is future unit timelike. Let Ω vanish across
the geometric transition and turn on only in the flat `w=b` band, reaching
the exterior profile before all charged adjustment supports. There must be
room between `R₂` and the matching collar for these disjoint compact supports.
For the general cap the exact acceleration is

```text
aᴿ = w′ Ω(uᵗ+wΩ) − RΩ².
```

Thus using `aᴿ=−RΩ²` across a region with both `w′≠0` and `Ω≠0`
would be an error. The stated support placement avoids it. Keep the current
and field zero throughout the geometric transition and a neighborhood of the
axis. These are sufficient placement conditions, not automatic consequences
of arbitrary cutoffs.

## Maxwell and potential moments

Let `Gᵃ(R)=∫₀ᴿ s n(s)uᵃ(s) ds`, with signed smooth n. Define
`A′_a=−g_ab Gᵇ/R`. Since `g_RR=1` and `g_Ra=0`, this gives exactly
`R Fᵃᴿ=Gᵃ`, hence Maxwell with the stated convention, even where w varies.
The source vanishes near the axis, so the division by R creates no singular
field there. On an open exterior collar use the exterior n and u. Matching
both fluxes at one endpoint then matches them throughout that collar by their
first-order equations. The same holds for F; no surface current is required.

Two compact density bumps at distinct radii in the flat band independently
control the two flux moments, because `Ω(s)=2b/(s²−b²)` is strictly monotone.
The coefficients can have either sign. A third bump controls the angular
potential itself, which cannot be adjusted by adding a constant multiple of
dφ if A must be smooth at the axis. Its point moments are

```text
(1, Ω(s), b log(Rm/s)
   − Ω(s)[(Rm²−s²)/2−b² log(Rm/s)]).
```

After multiplying each row by `s²−b²`, put `x=s²`. The first two columns
span affine functions of x. The third, divided by b, is
`f(x)=(x+b²)log(Rm/√x)−Rm²+x`, and
`f″(x)=−(x−b²)/(2x²)<0`. Three distinct points in `s>|b|` therefore
have nonzero determinant. For sufficiently narrow disjoint smooth bumps the
integrated matrix stays invertible by continuity. The baseline collar source
and its moments are subtracted before this linear solve. This sets both fluxes
and `Aφ(Rm)=0`. Set the free At constant to the exterior value. Equality of
A′ plus these constants then matches the potential on an open collar,
including its angular holonomy. This proves moment controllability; it does
not make n nonnegative.

Gauss gives `∫₀ᴿᵐ R jᵗ dR=Gᵗ(Rm)<0` for a regular field-free axis.
As `uᵗ>0`, some charge density must be negative. A cap with all n≥0
cannot satisfy this matching without another flux boundary or singular source.

## Stress and energy conditions

For a stationary circular perfect fluid, set `W=ε+p`. Direct evaluation of
`∇μ Tμν`, with `Tμν=W uμuν+p gμν`, leaves only

```text
p′ + W aᴿ = Fᴿ_μ jμ,     p(Rm)=0.
```

Current continuity and a separately prescribed circular mass-current
continuity hold by stationarity and zero radial velocity. The remaining
stress components vanish by the same symmetry. On the collar choose
`W=ρ`; the checked exterior identity gives `p′=0`, so `p=0` on its
whole neighborhood.

On the compact charged adjustment band choose Ω bounded away from zero;
then `−aᴿ=RΩ²>0`. A sufficiently large positive smooth increment to W
can dominate the negative part of `Fᴿ_μ jμ`. Away from that band, require
the baseline `p′≥0`: the field/current vanish in the static cap, rotation
turns on in the field-free flat band, and the unchanged exterior has `p′=0`.
The altered charge profile must equal the exterior on a neighborhood, so the
remaining adverse-force support is compact. These choices imply `p′≥0`,
`p≤0` inward and `ε=W−p≥|p|` for `W>0`. The perfect-fluid dominant,
weak and null energy inequalities then hold for this fluid on the fixed
background; all center values are finite.
Choose W constant on an open axis neighborhood, so ε and the isotropic
stress are smooth in Cartesian coordinates there, rather than merely finite
as functions of R. The strong energy condition additionally needs `ε+3p=W+2p≥0` and is
not established by this argument. Pressure is a constant tension in the
static inner region; choosing W does not specify an equation of state.

## Fixed constitutive laws and decision

The relaxed construction survives the analytic gate with the placement and
sign conditions above. A changed reference is necessary if the exterior Killing
action is kept, and charge of both signs is necessary for a regular field-free
axis with no other flux boundary. The construction also uses freely chosen
enthalpy and tension; that choice is sufficient, and is not shown to be
necessary. It supplies neither a material prediction nor
dynamical or collective stability.

Two fixed-law controls fail:

* Keeping the exterior single specific charge `α=2b²/Q>0` and a nonnegative
  rest-mass density forces `jᵗ=αρ uᵗ≥0` everywhere. The negative flux
  integral excludes a regular cap of that class, independently of pressure.
* A fixed differentiable strictly increasing barotropic law `p=P(ε)` cannot
  even preserve the exterior open collar: `p=0` there but
  `ε′=−8Q²R/[b²(R²−b²)³]≠0`, so `0=p′=P′(ε)ε′` is impossible
  if `P′>0`. More generally, strict monotonicity itself forbids P from
  being zero on the varying-density interval, even if its derivative vanishes
  at isolated points. The simple law `p=c_s² ε`, `c_s²>0`, fails already at a
  single positive-density collar point. Taking `c_s²=0` returns the
  pressureless case and does not cure the fixed-positive-charge obstruction.

**Go:** a bounded coordinate formalization of flux, matching moments and the
explicit fixed-law obstructions could be pursued. **No-go:** formalizing this
as existence for a specified ordinary material, the original flat reference,
a self-gravitating solution or a stable dynamical core. First specify a
compatible sign-changing charge model and EOS (with an exterior zero-pressure
interval), then recheck the full force balance. That would settle the material
question on the fixed background only: self-gravity needs a different metric
family, as shown above. The [magnetized-layer note](Magnetized_Layer_Certificate.md)
records a construction on main that includes gravity. #255's remaining independent
acceptance controls still gate any completed matter-matching claim.

Replay the bounded algebra with
`uv run python scripts/replay_smooth_core_constraints.py`. It checks the cap
metric and inverse, the null Ricci contractions, velocity normalization, general
acceleration, complete matter stress divergence, covariant Maxwell divergence,
exterior force balance, and the third moment with its second derivative.
There is no numerical evolution or simulation sweep.
