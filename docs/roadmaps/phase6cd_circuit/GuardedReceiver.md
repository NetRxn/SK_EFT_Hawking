# One reflection at a second load guards the sparse endpoint estimate

On the [18-node circuit fixture](README.md) at 2,550,000 rad/s, collect the 34 directed adjacent scattering entries in each wiring with 50 Ω references and terminations. In each wiring, collect one additional complex reflection, $S_{00}$, with **every port referenced or terminated at 2500 Ω**. The drive and underlying linear admittance, including the defect, must stay fixed between the two loads. This protocol acquires **70 complex entries** across the two wirings.

Each wiring may have one defect total, either a directed extra admittance $s e_i e_j^\mathsf{T}$ or a two-terminal reciprocal bridge $s(e_i-e_j)(e_i-e_j)^\mathsf{T}$ with its tied diagonal changes. The link joins nonadjacent nodes and $|s|\le 10^{-8}$ S. The mirrored nominal wirings may have independent defects. This is a one-frequency circuit model with fixed nominal component values and prescribed loads.

## Measurement and guarantee

The adjacent entries allow $5\times10^{-5}$ absolute complex measurement error apiece. The guard requires each 2500 Ω reflection to have a true complex residual at most $2\times10^{-6}$ from its calculated nominal value, whose magnitude is about 0.2648153. An observed residual at most $10^{-6}$ and an absolute measurement error at most $10^{-6}$ suffice by the triangle inequality. The extra measurement uses its own physical loading and calibration.

If both guards pass, the product of the measured adjacent amplitude ratios divided by the true mirrored open endpoint ratio lies in $[1/F,F]$, with

$$
F=\left(\frac{2001}{1999}\right)^{34}\left(\frac{1003}{997}\right)^2
 \approx 1.04707445.
$$

The 50 Ω single-load guard certifies the same bound using **82 entries** and true residuals at most $10^{-8}$ at seven additional entries per wiring. Use the zero-indexed entries $(0,17),(0,12),(2,14),(4,16),(0,15),(2,17),(5,16)$ and their transposes in the mirrored wiring. The two-load guard allows a 200-fold larger absolute residual. Entry counts omit switching and calibration time.

## Exact certificate

Write the perturbation as $suv^\mathsf{T}$ and use the nominal loaded inverse $R_L=(I+LY)^{-1}$ at reference impedance $L$. Sherman–Morrison gives

$$
\Delta S_{ab}=-\frac{2Ls(R_Lu)_a(v^\mathsf{T}R_L)_b}{1+Ls\,v^\mathsf{T}R_Lu}.
$$

For a monitor at $(a,b)$, let $f=|(R_Lu)_a(v^\mathsf{T}R_L)_b|$ and $d=|v^\mathsf{T}R_Lu|$. A true residual bound $\varepsilon$ gives the strength constraint $|s|\le\varepsilon/(2Lf-L\varepsilon d)$ when the denominator is positive. The corresponding open-inverse update is $\Delta Z_{ab}=-s(Zu)_a(v^\mathsf{T}Z)_b/(1+s\,v^\mathsf{T}Zu)$ for $Z=Y^{-1}$.

The replay certifies a 0.003 relative amplitude error at each open endpoint. For the 12 directed and 12 bridge locations that require tightening the initial strength cap, the 2500 Ω monitor's sufficient true residual allowance exceeds $2.49\times10^{-6}$. The other locations already meet the endpoint tolerance at the initial cap. Transposition preserves $S_{00}$, so the same check applies to each wiring. The 50 Ω adjacent shift is uniformly below $2.1\times10^{-7}$, which leaves all measured adjacent amplitudes within $1/2000$ relative of nominal after calibration error is included.

## Matched controls

Each control adds the defect at $(0,15)$ and transposes it in the mirror. Exact inversions certify these values, which are rounded for display.

| Defect | Largest adjacent residual at 50 Ω | Largest endpoint residual at 50 Ω | True open ratio / nominal | Reflection residual at 2500 Ω |
| --- | ---: | ---: | ---: | ---: |
| Directed $+i10^{-8}$ S | $2.17\times10^{-17}$ | $7.18\times10^{-9}$ | 1.136724 | $5.96\times10^{-5}$ |
| Reciprocal bridge $-i10^{-8}$ S | $1.97\times10^{-7}$ | $2.95\times10^{-8}$ | 1.136721 | $6.56\times10^{-5}$ |

The directed control passes both raw endpoint checks and all adjacent checks even at $10^{-8}$. The bridge passes the ordinary adjacent error allowance and exceeds $10^{-8}$ at one raw endpoint. The 2500 Ω reflection detects both controls. Hardware use requires verifying that changing the load preserves the modeled admittance and qualifying the complex residual budget.

```bash
uv run python docs/roadmaps/phase6cd_circuit/guarded_replay.py
```
