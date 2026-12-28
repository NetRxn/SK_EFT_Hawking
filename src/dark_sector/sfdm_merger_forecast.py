"""Lensing estimate for superfluid dark matter in merging galaxy clusters.

Estimates the weak-lensing signal of a compressed layer in a
Berezhiani-Khoury condensate, for five merging clusters and two surveys.

The estimate is conditional. It assumes that a hydrodynamic front forms in the
condensate. Berezhiani and Khoury do not derive such a front. For the Bullet
cluster they expect dissipation between the superfluid cores to be suppressed
(arXiv:1507.01019, section 9). The size of the compressed region is a free
input, because no source or simulation supplies it. For a cube the number of
clusters needed falls with the fourth power of the side.

- Compression: the equation of state P = K rho^3 has effective index 3. The
  front sets the condensate into motion at a speed that lies between half the
  infall speed, for two equal bodies, and the infall speed, for a much denser
  partner. The lower value of each range is adiabatic with equal bodies. The
  upper value has a dense partner and loses all heat.
- Distances: angular-diameter distances in a flat universe with matter and a
  cosmological constant, for sources at one redshift.
- Signal-to-noise: shape noise only. Clusters with unequal signal add in
  quadrature.

Lean refs
---------
- ``SFDMMergerForecast.condensate_equation_of_state``
- ``SFDMMergerForecast.effectiveIndex_polytropic``
- ``SFDMMergerForecast.density_jump_of_conservation`` / ``rh_density_jump_sfdm``
- ``SFDMMergerForecast.front_mach_of_driven_speed`` / ``excess_of_driven_speed``
- ``SFDMMergerForecast.compression_bound_driven``
- ``SFDMMergerForecast.lensing_snr_scales`` / ``three_sigma_iff``
- ``SFDMMergerForecast.merger_regime_depends_on_halo``

Source
------
- Berezhiani, Khoury (2015) PRD 92, 103510, arXiv:1507.01019
- Berezhiani, Cintia, De Luca, Khoury (2025) arXiv:2505.23900
"""

from __future__ import annotations

import math
from dataclasses import dataclass

from scipy.integrate import quad
from scipy.optimize import brentq

from src.dark_sector.sfdm_sk_eft import (
    C_LIGHT_KMS,
    C_S_KMS_FIDUCIAL,
    CONDENSATE_FRACTION,
    HaloMassClass,
)

# ---------------------------------------------------------------------------
# 1. Compression across a front
# ---------------------------------------------------------------------------

#: Effective index of ``P = K rho^3``. Lean: ``effectiveIndex_polytropic``.
GAMMA_SFDM: float = 3.0


def rankine_hugoniot_density_jump(mach: float, gamma: float = GAMMA_SFDM) -> float:
    """Adiabatic density ratio ``(g+1) M^2 / ((g-1) M^2 + 2)`` at front Mach number ``M``.

    Lean: ``SFDMMergerForecast.density_jump_of_conservation``.
    """
    if mach < 1.0:
        raise ValueError(f"Mach number must be at least 1, got {mach}")
    return (gamma + 1.0) * mach**2 / ((gamma - 1.0) * mach**2 + 2.0)


def front_mach(driven_speed: float) -> float:
    """Mach number of the front that sets the fluid into motion.

    ``driven_speed`` is the speed ``w`` given to the fluid, in units of its
    sound speed. The Mach number solves ``M^2 - 1 = 2 w M``.
    Lean: ``SFDMMergerForecast.front_mach_of_driven_speed``.
    """
    if driven_speed < 0:
        raise ValueError("Driven speed must be non-negative")
    return driven_speed + math.sqrt(driven_speed**2 + 1.0)


def adiabatic_excess(driven_speed: float) -> float:
    """Density excess ``w / sqrt(w^2 + 1)`` for index 3, ``w`` as in ``front_mach``.

    Assumes that the heated fluid keeps the index of the cold one.
    Lean: ``SFDMMergerForecast.excess_of_driven_speed``.
    """
    if driven_speed < 0:
        raise ValueError("Driven speed must be non-negative")
    return driven_speed / math.sqrt(driven_speed**2 + 1.0)


def maximum_excess(driven_speed: float) -> float:
    """Largest density excess for a pressure no lower than that of the cold fluid.

    Solves ``(r^3 - 1)(r - 1) = 3 w^2 r`` for the ratio ``r`` and returns
    ``r - 1``. This is the limit in which all heat is lost.
    Lean: ``SFDMMergerForecast.compression_bound_driven``.
    """
    if driven_speed < 0:
        raise ValueError("Driven speed must be non-negative")
    if driven_speed == 0:
        return 0.0
    w2 = driven_speed**2
    root = brentq(lambda r: (r**3 - 1.0) * (r - 1.0) - 3.0 * w2 * r, 1.0 + 1e-12, 2.0 + 3.0 * w2)
    return float(root) - 1.0


#: Driven speed over infall speed: two equal bodies, and a much denser partner.
DRIVEN_FRACTION_EQUAL: float = 0.5
DRIVEN_FRACTION_DENSE: float = 1.0


# ---------------------------------------------------------------------------
# 2. Lensing geometry
# ---------------------------------------------------------------------------

#: Hubble constant (km/s/Mpc) and matter fraction of Planck 2018.
H0_PLANCK: float = 67.4
OMEGA_M_PLANCK: float = 0.315

#: Redshift assumed for all source galaxies.
Z_SOURCE: float = 1.0

KPC_CM: float = 3.0857e21
MPC_CM: float = 3.0857e24
ARCMIN_PER_RAD: float = 180.0 * 60.0 / math.pi


def comoving_distance_mpc(z: float, h0: float = H0_PLANCK) -> float:
    """Comoving distance in a flat universe with a cosmological constant."""
    if z < 0:
        raise ValueError("Redshift must be non-negative")
    integral, _ = quad(
        lambda x: 1.0 / math.sqrt(OMEGA_M_PLANCK * (1 + x) ** 3 + 1.0 - OMEGA_M_PLANCK), 0.0, z
    )
    return C_LIGHT_KMS / h0 * integral


def lens_distances_mpc(
    z_lens: float, z_source: float = Z_SOURCE, h0: float = H0_PLANCK
) -> tuple[float, float, float]:
    """Angular-diameter distances ``(D_L, D_S, D_LS)`` in a flat universe."""
    if z_source <= z_lens:
        raise ValueError("Sources must lie behind the lens")
    chi_l, chi_s = comoving_distance_mpc(z_lens, h0), comoving_distance_mpc(z_source, h0)
    return chi_l / (1 + z_lens), chi_s / (1 + z_source), (chi_s - chi_l) / (1 + z_source)


def sigma_critical_g_cm2(D_L_mpc: float, D_S_mpc: float, D_LS_mpc: float) -> float:
    """Critical surface density ``c^2 D_S / (4 pi G D_L D_LS)`` in g/cm^2."""
    if min(D_L_mpc, D_S_mpc, D_LS_mpc) <= 0:
        raise ValueError("Distances must be positive")
    prefactor = (2.99792458e10) ** 2 / (4.0 * math.pi * 6.6743e-8)
    return prefactor * D_S_mpc / (D_L_mpc * D_LS_mpc * MPC_CM)


# ---------------------------------------------------------------------------
# 3. Signal-to-noise
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SurveySpec:
    """Weak-lensing survey. The density counts all sources, so using it for
    background sources overestimates the signal of a distant lens."""

    name: str
    n_gal_arcmin2: float
    shape_noise: float


EUCLID_WIDE = SurveySpec("Euclid Wide", 30.0, 0.26)
ROMAN_HLSS = SurveySpec("Roman HLSS", 50.0, 0.27)
SURVEYS: tuple[SurveySpec, ...] = (EUCLID_WIDE, ROMAN_HLSS)


def slab_convergence(delta_rho_g_cm3: float, depth_kpc: float, sigma_cr_g_cm2: float) -> float:
    """Convergence of a density excess over a depth along the line of sight.

    Lean: ``SFDMMergerForecast.slab_convergence``.
    """
    if sigma_cr_g_cm2 <= 0:
        raise ValueError("Critical surface density must be positive")
    return delta_rho_g_cm3 * depth_kpc * KPC_CM / sigma_cr_g_cm2


def lensing_snr(kappa: float, survey: SurveySpec, area_arcmin2: float) -> float:
    """Shape-noise signal-to-noise ``kappa sqrt(n A) / sigma``.

    Lean: ``SFDMMergerForecast.lensing_snr``.
    """
    if area_arcmin2 < 0:
        raise ValueError("Area must be non-negative")
    return kappa * math.sqrt(survey.n_gal_arcmin2 * area_arcmin2) / survey.shape_noise


def combined_snr(values: tuple[float, ...]) -> float:
    """Signal-to-noise of independent clusters with optimal weights."""
    return math.sqrt(sum(v * v for v in values))


def clusters_needed(values: tuple[float, ...], target: float = 3.0) -> int:
    """Clusters like the given ones needed to reach ``target``.

    The mean of the squared values enters, because clusters add in quadrature.
    Lean: ``SFDMMergerForecast.three_sigma_iff`` for equal clusters.
    """
    mean_square = sum(v * v for v in values) / len(values)
    if mean_square <= 0:
        raise ValueError("The signal is zero, so no number of clusters is enough")
    return math.ceil(target**2 / mean_square * (1.0 - 1e-12))


# ---------------------------------------------------------------------------
# 4. Merging clusters
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CanonicalMerger:
    """A merging cluster with redshift and infall speed (km/s)."""

    name: str
    redshift: float
    v_infall_kms: float


MERGER_BULLET = CanonicalMerger("Bullet", 0.296, 2700.0)
MERGER_EL_GORDO = CanonicalMerger("El Gordo", 0.870, 2500.0)
MERGER_PANDORA = CanonicalMerger("Abell 2744", 0.308, 3400.0)
MERGER_A520 = CanonicalMerger("Abell 520", 0.201, 2300.0)
MERGER_MACS_J0025 = CanonicalMerger("MACS J0025", 0.586, 2000.0)

#: Lean: ``SFDMMergerForecast.canonical_mergers``.
CANONICAL_MERGERS: tuple[CanonicalMerger, ...] = (
    MERGER_BULLET,
    MERGER_EL_GORDO,
    MERGER_PANDORA,
    MERGER_A520,
    MERGER_MACS_J0025,
)

#: Central density of the sub-cluster (g/cm^3).
RHO_SUBCLUSTER_G_CM3: float = 1.0e-25


@dataclass(frozen=True)
class FeatureShape:
    """Compressed region: depth along the line of sight, and width and height
    on the sky (kpc)."""

    label: str
    depth_kpc: float
    width_kpc: float
    height_kpc: float


#: Shapes for which results are listed. A layer 100 kpc thick and 400 kpc wide
#: is taken face-on and edge-on, between cubes of the two sizes.
FEATURE_SHAPES: tuple[FeatureShape, ...] = (
    FeatureShape("cube of 100 kpc", 100.0, 100.0, 100.0),
    FeatureShape("layer seen face-on", 100.0, 400.0, 400.0),
    FeatureShape("layer seen edge-on", 400.0, 100.0, 400.0),
    FeatureShape("cube of 400 kpc", 400.0, 400.0, 400.0),
)


def cube(side_kpc: float) -> FeatureShape:
    """Cube of the given side."""
    return FeatureShape(f"cube of {side_kpc:g} kpc", side_kpc, side_kpc, side_kpc)


def speed_ratio(
    merger: CanonicalMerger, halo_class: HaloMassClass = HaloMassClass.SUBCLUSTER
) -> float:
    """Infall speed over the sound speed of a halo.

    This is not the Mach number of a front. Lean: ``CanonicalMerger.speedRatio``.
    """
    return merger.v_infall_kms / C_S_KMS_FIDUCIAL[halo_class]


def all_canonical_mergers_supersonic() -> bool:
    """Whether each infall exceeds the sub-cluster sound speed.

    Lean: ``SFDMMergerForecast.all_canonical_mergers_supersonic``.
    """
    return all(speed_ratio(m) > 1.0 for m in CANONICAL_MERGERS)


@dataclass(frozen=True)
class MergerForecastResult:
    """Compression and signal for one merger and one shape.

    The ``_max`` entries take a dense partner and the limit in which all heat
    is lost. The others take equal bodies and the adiabatic ratio.
    """

    merger: CanonicalMerger
    shape: FeatureShape
    speed_ratio: float
    excess: float
    excess_max: float
    kappa: float
    kappa_max: float
    snr: dict[str, float]
    snr_max: dict[str, float]


def forecast_merger(
    merger: CanonicalMerger,
    shape: FeatureShape,
    halo_class: HaloMassClass = HaloMassClass.SUBCLUSTER,
    h0: float = H0_PLANCK,
) -> MergerForecastResult:
    """Signal of a compressed region of condensate."""
    if min(shape.depth_kpc, shape.width_kpc, shape.height_kpc) <= 0:
        raise ValueError("Feature size must be positive")
    ratio = speed_ratio(merger, halo_class)
    excess = adiabatic_excess(DRIVEN_FRACTION_EQUAL * ratio)
    excess_max = maximum_excess(DRIVEN_FRACTION_DENSE * ratio)
    d_l, d_s, d_ls = lens_distances_mpc(merger.redshift, h0=h0)
    sigma_cr = sigma_critical_g_cm2(d_l, d_s, d_ls)
    arcmin_per_kpc = ARCMIN_PER_RAD / (1000.0 * d_l)
    area = shape.width_kpc * shape.height_kpc * arcmin_per_kpc**2
    rho = CONDENSATE_FRACTION[halo_class] * RHO_SUBCLUSTER_G_CM3
    kappa = slab_convergence(rho * excess, shape.depth_kpc, sigma_cr)
    kappa_max = slab_convergence(rho * excess_max, shape.depth_kpc, sigma_cr)
    return MergerForecastResult(
        merger=merger,
        shape=shape,
        speed_ratio=ratio,
        excess=excess,
        excess_max=excess_max,
        kappa=kappa,
        kappa_max=kappa_max,
        snr={s.name: lensing_snr(kappa, s, area) for s in SURVEYS},
        snr_max={s.name: lensing_snr(kappa_max, s, area) for s in SURVEYS},
    )


def forecast_all(shape: FeatureShape, h0: float = H0_PLANCK) -> tuple[MergerForecastResult, ...]:
    """``forecast_merger`` for each merger."""
    return tuple(forecast_merger(m, shape, h0=h0) for m in CANONICAL_MERGERS)


@dataclass(frozen=True)
class DetectionRequirement:
    """Clusters needed for one shape and survey, at the lower and the upper end
    of the compression."""

    survey: str
    shape: FeatureShape
    n_low_compression: int
    n_high_compression: int


def detection_requirements(
    shapes: tuple[FeatureShape, ...] = FEATURE_SHAPES, target: float = 3.0
) -> tuple[DetectionRequirement, ...]:
    """Clusters needed for each shape and survey.

    Shape noise is the only noise. Projection effects, the lensing of the two
    halos and the search over positions are left out, so each number is a lower
    limit for its shape.
    """
    rows = []
    for shape in shapes:
        results = forecast_all(shape)
        for s in SURVEYS:
            rows.append(
                DetectionRequirement(
                    s.name,
                    shape,
                    clusters_needed(tuple(r.snr[s.name] for r in results), target),
                    clusters_needed(tuple(r.snr_max[s.name] for r in results), target),
                )
            )
    return tuple(rows)
