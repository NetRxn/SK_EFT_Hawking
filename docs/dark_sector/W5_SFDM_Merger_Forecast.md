# Superfluid dark matter in merging clusters: lensing estimate

**Lean:** `lean/SKEFTHawking/SFDMMergerForecast.lean`
**Python:** `src/dark_sector/sfdm_merger_forecast.py`, `src/dark_sector/sfdm_sk_eft.py`
**Tests:** `tests/test_sfdm_merger_forecast.py`
**Figures:** `fig_sfdm_merger_compression`, `fig_sfdm_merger_count`

## What the estimate says

A front in a Berezhiani-Khoury condensate would raise the density by 58 to 77 percent for the five
mergers if the fluid is adiabatic and the two bodies are equal. The upper bound, for a much denser
partner and a fluid that loses all heat, is 128 to 202 percent. Whether a survey can see this depends
on the size of the compressed region, which is not known. The number of clusters needed for 3 sigma,
with shape noise only, for the lower and the upper compression:

| Shape | Euclid, lower | Euclid, upper | Roman, lower | Roman, upper |
|---|---|---|---|---|
| Cube of 100 kpc | 444 | 76 | 288 | 49 |
| Layer 100 kpc thick, 400 kpc wide, face-on | 28 | 5 | 18 | 4 |
| Same layer, edge-on | 7 | 2 | 5 | 1 |
| Cube of 400 kpc | 2 | 1 | 2 | 1 |

The estimate therefore supports no detection date and no verdict on detectability.

## What it assumes

1. **A steady plane front forms.** This is an assumption. Berezhiani and Khoury (arXiv:1507.01019,
   section 9) give sound speeds of about 1400 km/s for the Bullet's sub-cluster and 3500 km/s for its
   main cluster, against a relative speed of about 2700 km/s, and expect dissipation between the
   superfluid cores to be suppressed. They also expect faster encounters to excite particles out of
   the condensate, which is not a flow of one fluid.
2. **A condensate is present.** Equations (17) and (18) of the source give 59 percent at
   10^14 M_sun/h and zero at 10^15 M_sun/h, for free particles. The estimate applies to the
   sub-cluster only, and takes its normal component as unchanged.
3. **The size of the compressed region.** No source or simulation supplies it.
4. **Sources at redshift 1**, at the full survey density. For a distant lens this overestimates the signal.

## Calculation

- **Compression.** The pressure at given chemical potential gives `P = rho^3/(12 Lambda^2 m^6)`
  (`condensate_equation_of_state`), so the effective index is 3 (`effectiveIndex_polytropic`). Do not
  use index 2, which belongs to two-body interactions.
- **Speed of the front.** The Mach number of the front is not the infall speed over the sound speed. A
  front that gives the fluid the speed `w` satisfies `M^2 - 1 = 2 (w/c) M`
  (`front_mach_of_driven_speed`). Two equal bodies stop each other, so `w` is half the infall speed. A
  much denser partner is hardly slowed, and `w` is close to the infall speed.
- **Density excess.** `w/sqrt(w^2 + c^2)` for an adiabatic front (`excess_of_driven_speed`). Mass and
  momentum balance, with a pressure behind the front no lower than that of the cold fluid, give
  `c^2 (r^3 - 1)(r - 1) <= 3 w^2 r` for the ratio `r` (`compression_bound_driven`).
- **Distances.** Angular-diameter distances in a flat universe with `H0 = 67.4` and `Omega_m = 0.315`.
- **Signal-to-noise.** `kappa sqrt(n A) / sigma`, with unequal clusters added in quadrature. For a
  cube the value grows with the square of the side (`lensing_snr_scales`), so the number of clusters
  falls with its fourth power. The Hubble constant cancels, because the depth over the critical
  density and the angular size scale oppositely.

Projection effects, the lensing of the two halos and the search over positions are left out. Each
makes a detection harder.

## What would settle it

- A simulation of two condensates with a normal component, which would show whether a front forms and
  how large it is.
- A lensing template for that front, fitted together with the halos.

## Sources

- Berezhiani, Khoury (2015), Phys. Rev. D 92, 103510, arXiv:1507.01019
- Berezhiani, Cintia, De Luca, Khoury (2025), arXiv:2505.23900
