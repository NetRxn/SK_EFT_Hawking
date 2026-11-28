# Recovering endpoint directionality from a loaded circuit measurement

A mirrored pair of nonreciprocal SSH circuits has identical open-network spectra and opposite centered point-gap windings. The held-out 18-node model predicts an open-network impedance cross ratio of about $3.98\times10^{10}$. Both raw 50-ohm endpoint scattering amplitudes fall below the declared $10^{-8}$ floor. Complete scattering-matrix reconstruction can recover the impedance contrast at a certified accuracy. Adjacent transfers give a sparser estimate under the strict nearest-neighbor model. A directed end link can break that inference while leaving the adjacent estimate essentially unchanged.

## Source-scale comparison

Use the alternating bond capacitances in Eq. (2) and the reported component values $C_0=C_1=470$ pF, $C_2=1000$ pF, $C_3=C_4=680$ pF and $L_0=47$ μH. In the modeled open chain, every diagonal admittance is

$$
d = \frac{1}{20000}\,\mathrm S - i\omega\left(C_0+C_1+C_2+C_3+C_4-\frac{1}{\omega^2L_0}\right).
$$

The shunt conductance and balanced endpoint diagonals are fixed model inputs. The paper describes constructing an $N$-port scattering matrix by pairwise measurement with other ports terminated at 50 Ω. Its raw matrix records are available by request. The replay uses the ideal admittance coefficients and specified terminations, with hardware uncertainties and raw measurement validation left open. [Circuit source, Eq. (2), methods and data availability](https://doi.org/10.34133/2021/5608038)

The forward and reverse bond strengths alternate between $(C_1+C_3,C_1)$ and $(C_2+C_4,C_2)$ in the first realization. Transposition gives the second. The inverse endpoint cofactors give the ratio of the products of those bond strengths. The mirrored cross ratio of amplitudes is the square of that product ratio. Taking both acquisitions in the first orientation gives the same-orientation control with cross ratio one. Transposition also leaves the open-network spectrum unchanged.

For the clean periodic reference, subtract the common diagonal $d$. The determinant factors into the two Bloch off-diagonals. In article orientation the circle centered at $C_1+C_3$ has radius $C_2$ and excludes zero. The circle centered at $C_1$ has radius $C_2+C_4$ and winds once around zero. The transpose reverses the winding, so the combined determinant winding is zero. The reference point $d$ belongs to the admittance spectrum construction, while the loaded receiver below uses the fixed 50 Ω reference.

## Matched signal and calibration floor

Freeze the shorter 8-node case at $\omega=2{,}450{,}000$ rad/s and the 18-node holdout at $\omega=2{,}550{,}000$ rad/s. Both use $Z_0=50\,\Omega$ in every port. Let $Y$ be the ideal nodal admittance. The loaded scattering matrix and reconstructed open-network impedance are

$$
S=2(I+Z_0Y)^{-1}-I,\qquad
Z=Y^{-1}=2Z_0(I-S)^{-1}-Z_0 I .
$$

| Fixture | Weak / strong raw endpoint amplitude | Weak / strong open-network impedance in Ω | Ideal amplitude cross ratio |
| --- | ---: | ---: | ---: |
| 8-node calibration case | $3.55\times10^{-8}$ / $6.04\times10^{-6}$ | $43.53$ / $7397.58$ | $2.89\times10^4$ |
| 18-node holdout | $9.96\times10^{-19}$ / $1.99\times10^{-13}$ | $2.76$ / $550755.27$ | $3.98\times10^{10}$ |

The raw and reconstructed matrices have the same ideal cross ratio. Its large value does not establish that the individual raw inputs clear a receiver floor. An admissible additive error under the frozen floor can cancel the weakest raw holdout entry. The matrix reconstruction uses the entire set of scattering entries.

## Deterministic error certificate

Write $P=(I-S)^{-1}$. Let $R_i$ and $C_j$ be the absolute row and column sums of $P$, and $s$ its total absolute sum. For a complex scattering error with $|E_{ab}|\le\varepsilon$, the Neumann terms give

$$
|\Delta Z_{ij}|
\le\frac{2Z_0\varepsilon R_i C_j}{1-\varepsilon s},
\qquad \varepsilon s<1 .
$$

Indeed, the term with $k$ error factors has entry bound $\varepsilon^k R_i C_j s^{k-1}$ before multiplication by $2Z_0$. The replay bounds the modulus sums using outward dyadic rounding and lower-bounds each nominal endpoint amplitude before allocating 5% relative error. Both mirror settings have the same allowance by transposition.

An entrywise budget of $10^{-7}$ suffices for 5% amplitude accuracy on all four reconstructed holdout endpoints. At $10^{-6}$ an explicit admissible rank-one complex error increases the weakest amplitude by about 44.95%. Its entries are phase-aligned against the two sensitivity vectors and bounded individually before the exact Sherman–Morrison inverse update. This provides a counterexample within the deterministic error model. With the certified 5% per-port accuracy, each cross ratio lies between its ideal value times $(19/21)^2$ and times $(21/19)^2$, which separates the modeled mirrored and same-orientation runs.

## Sparse adjacent-port estimate and its topology check

For a strict path, the ratio between adjacent entries of an inverse
is the ratio of the corresponding two directed couplings. This follows
from the adjacent cofactors, whose determinants on the remaining two
path segments agree. It applies to $(I+Z_0Y)^{-1}$ and hence to the
off-diagonal scattering entries. The product of the adjacent mirrored
cross ratios equals the open endpoint cross ratio under that model.

At 18 nodes the smallest adjacent raw amplitude exceeds 0.112. A complex
entry-error budget of $5\times10^{-5}$ fits the relative limit $1/2000$
on each measured amplitude. Its propagated upper and lower factors
$(2001/1999)^{34}$ and its reciprocal lie within 5% of one. This uses
68 directed scattering entries across the two settings versus 648
entries in the complete matrices. These counts measure entries, and
the acquisition time depends on the instrument and switching protocol.

A directed extra end link challenges the path premise. In the table,
both columns give the ratio to the ideal open endpoint cross ratio.
The true value comes from the perturbed open impedance, while the local
estimate multiplies the perturbed adjacent scattering ratios. The
three real perturbations were frozen first. The two reactive values
are a separate stress at the largest frozen magnitude.

| Extra mutual admittance | Adjacent estimate / ideal | Actual endpoint / ideal |
| --- | ---: | ---: |
| $10^{-10}\,\mathrm S$ | 1.000000 | 1.000027 |
| $10^{-9}\,\mathrm S$ | 1.000000 | 0.999829 |
| $10^{-8}\,\mathrm S$ | 1.000000 | 0.956046 |
| $-i10^{-8}\,\mathrm S$ | 1.000000 | 1.651146 |
| $+i10^{-8}\,\mathrm S$ | 1.000000 | 0.669913 |

The certificate puts the adjacent estimate within $10^{-12}$ relative
of the ideal in all five cases. Both of the reactive cases move the
actual endpoint ratio well outside 5%. The sparser measurement therefore
requires independent qualification of the path. The complete inverse
route estimates the actual open endpoint response from its own measured
matrix, subject to the corresponding calibrated error bound.

In the reactive cases, every measured adjacent complex coefficient changes
by less than $7\times10^{-19}$. The weak endpoint scattering amplitude
rises to about $9.78\times10^{-7}$, above the declared floor, so a separately
calibrated end-link observation could detect these stresses. The smallest
real bypass stays below the same floor at that endpoint. The sentinel
bounds these tested cases, and broader cross-talk needs its own tests.

## Reproduce

```bash
uv run python docs/roadmaps/phase6cd_circuit/replay.py
```

Gaussian-rational inversion and integer square-root bounds certify the conditions. The reported decimals are display approximations. The next measurement would need full-matrix scattering calibration, actual boundary compensation and an absolute receiver floor measured independently of the holdout.
