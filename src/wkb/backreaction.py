"""Backreaction of Hawking radiation on BEC acoustic black holes.

Acoustic black holes in BEC condensates cool as they radiate Hawking phonons.
This is the opposite of Schwarzschild black holes and structurally analogous to
near-extremal Reissner-Nordstrom evaporation. The conserved mass flux
J = rho * v * A plays the role of electric charge.

The calculation chain:
    1. Compute energy flux F_H from the exact WKB spectrum
    2. Backreaction: energy flux modifies the BEC density and sound speed
    3. Temperature evolution: T_H(t) decreases as the BH loses energy
    4. Cooling law: exponential when the horizon width follows the healing
       length, faster when it is fixed (``_kappa_from_density``)
    5. Platform-specific timescales for Steinhauer, Heidelberg, Trento

Key physics (Balbinot et al. 2005, 2025):
    - c_s = sqrt(g * n_BEC / m), so as density drops, c_s drops
    - kappa depends on the velocity gradient at the horizon,
      which weakens as the background flow is modified
    - The Hawking luminosity L_H ~ T_H^2, so the flux falls as T_H falls
    - kappa = 0 is never reached if kappa falls at least as fast as the
      density. For a horizon of fixed width the rate equation reaches zero
      density at tau_cool, but it stops applying earlier, once the healing
      length has grown to the horizon width

Assumptions: the radiated energy is taken from the interaction energy
g n^2 L / 2 at fixed length L and charged entirely to the density. The kinetic
energy of the flow is left out.

Scope of the 2005 Balbinot anchors (clarified 2026-08-15): PRD 71, 064019
computes a SONIC hole in a Laval nozzle at CONSTANT sound speed, and its
authors explicitly defer the condensate case ("the sound velocity c is not
constant, but proportional to rho^(1/2). This will be discussed elsewhere").
The condensate evolution implemented in THIS module is the project's own
computation; the 2005 papers supply the cooling SIGN and the near-extremal-RN
analogy, not the condensate equations. The Balbinot-group 2025 references
below are the condensate-side follow-ups.

References:
    - Balbinot, Fagnocchi, Fabbri, Procopio, PRL 94, 161302 (2005)
    - Balbinot, Fagnocchi, Fabbri, PRD 71, 064019 (2005)
    - Ciliberto, Balbinot, Fabbri, Pavloff, PRA 112, 063323 (2025)
    - Balbinot, Fabbri, Ciliberto, Pavloff, PRD 112, L121703 (2025)
    - Liberati, Tricella, Trombettoni, Appl. Sci. 10, 8868 (2020)
"""

from dataclasses import dataclass, field

import numpy as np

from src.wkb.spectrum import (
    PlatformParams,
    HawkingSpectrum,
    compute_spectrum,
    planck_occupation,
    steinhauer_platform,
    heidelberg_platform,
    trento_platform,
    ALL_PLATFORMS,
)
from src.core.formulas import (
    acoustic_cooling_half_life, acoustic_density_fraction,
    damping_rate, decoherence_parameter, fdr_noise_floor, hawking_temperature,
)


# ═══════════════════════════════════════════════════════════════════
# Physical constants (from single source of truth)
# ═══════════════════════════════════════════════════════════════════

from src.core.constants import HBAR as _HBAR, K_B as _K_B
from src.core.transonic_background import (
    BECParameters, heidelberg_K39, steinhauer_Rb87, trento_spin_sonic,
)


# ═══════════════════════════════════════════════════════════════════
# SI platform parameters for backreaction
# ═══════════════════════════════════════════════════════════════════

@dataclass
class SIPlatformParams:
    """Physical parameters for a BEC platform in SI units.

    These are the dimensional quantities needed for backreaction
    calculations, complementing the natural-unit PlatformParams used
    in the WKB spectrum computation.

    Attributes:
        name: Platform identifier.
        kappa_si: Surface gravity [s^-1].
        c_s_si: Sound speed [m/s].
        xi_si: Healing length [m].
        T_H_si: Hawking temperature [K].
        n_atoms: Total condensate atom number.
        n_1D: Quasi-1D linear density [m^-1].
        mass: Atomic mass [kg].
        chemical_potential: mu = g * n_1D [J].
        bec_lifetime: Experimental BEC lifetime [s].
        description: Human-readable description.
        kappa_density_exponent: p in kappa = kappa_0 (n/n_0)^p. A horizon
            width that follows the healing length gives p = 1; a width fixed
            by the trap gives p = 1/2.

    Raises:
        ValueError: if p is not positive, if mu differs from m c_s^2, or if
            T_H differs from hbar kappa / (2 pi k_B). The evolution recomputes
            c_s from mu and T_H from kappa, so a mismatch would appear as a
            jump at the first step (Lean for c_s:
            AcousticCoolingLaw.soundSpeed_restart).
    """
    name: str
    kappa_si: float
    c_s_si: float
    xi_si: float
    T_H_si: float
    n_atoms: int
    n_1D: float
    mass: float
    chemical_potential: float
    bec_lifetime: float
    description: str = ""
    kappa_density_exponent: float = 1.0

    def __post_init__(self):
        p = self.kappa_density_exponent
        if not (np.isfinite(p) and p > 0):
            raise ValueError(f"{self.name}: kappa_density_exponent must be positive")
        for label, given, derived in (
            ("chemical_potential", self.chemical_potential,
             self.mass * self.c_s_si**2),
            ("T_H_si", self.T_H_si, hawking_temperature(self.kappa_si)),
        ):
            if not np.isclose(given, derived, rtol=1e-6, atol=0.0):
                raise ValueError(
                    f"{self.name}: {label} = {given:.4g} is inconsistent with "
                    f"the other inputs, which give {derived:.4g}"
                )


def _si_params(
    background: BECParameters,
    *,
    name: str,
    kappa_si: float,
    n_atoms: int,
    bec_lifetime: float,
    description: str,
) -> SIPlatformParams:
    """Combine the canonical condensate state with horizon and lifetime inputs.

    Density, sound speed, healing length and chemical potential come from
    ``constants.EXPERIMENTS`` through ``transonic_background``.
    """
    return SIPlatformParams(
        name=name,
        kappa_si=kappa_si,
        c_s_si=float(background.sound_speed_upstream),
        xi_si=float(background.healing_length),
        T_H_si=float(hawking_temperature(kappa_si)),
        n_atoms=n_atoms,
        n_1D=background.density_upstream,
        mass=background.mass,
        chemical_potential=float(background.chemical_potential),
        bec_lifetime=bec_lifetime,
        description=description,
    )


def steinhauer_si() -> SIPlatformParams:
    """Steinhauer 87Rb BEC parameters in SI units.

    kappa = 290 s^-1 corresponds to the measured T_H of about 0.35 nK
    (Steinhauer, Nature 569, 688 (2019)). It is an input here because the
    transonic solver gives a much smaller gradient for the same condensate.
    """
    return _si_params(
        steinhauer_Rb87(),
        name="Steinhauer_Rb87",
        kappa_si=290.0,
        n_atoms=8000,
        bec_lifetime=0.1,
        description="Steinhauer 87Rb waterfall BEC (Technion)",
    )


def heidelberg_si() -> SIPlatformParams:
    """Projected Heidelberg 39K parameters in SI units.

    PROJECTED: the group's published work is analog cosmology (Viermann et
    al., Nature 611, 260 (2022); Sparn et al., PRL 133, 260201 (2024)). No
    sonic-horizon experiment gives kappa for this platform.
    """
    return _si_params(
        heidelberg_K39(),
        name="Heidelberg_K39",
        kappa_si=580.0,
        n_atoms=100000,
        bec_lifetime=1.0,
        description="Heidelberg 39K Feshbach-tunable BEC (projected)",
    )


def trento_si() -> SIPlatformParams:
    """Projected parameters of a 23Na condensate in one spin state, in SI units.

    PROJECTED: Berti et al., Comptes Rendus Physique (2025) is a theoretical
    proposal in dimensionless units. No experiment gives kappa here.
    """
    return _si_params(
        trento_spin_sonic(),
        name="Trento_Na23",
        kappa_si=200.0,
        n_atoms=500000,
        bec_lifetime=5.0,
        description="23Na BEC in one spin state (projected)",
    )


ALL_SI_PLATFORMS = {
    'steinhauer': steinhauer_si,
    'heidelberg': heidelberg_si,
    'trento': trento_si,
}


# ═══════════════════════════════════════════════════════════════════
# Energy flux from the Hawking spectrum
# ═══════════════════════════════════════════════════════════════════

@dataclass
class EnergyFlux:
    """Energy flux through the acoustic horizon from Hawking emission.

    The total energy flux is decomposed into contributions:
        F_total = F_hawking + F_noise
    where F_hawking includes dispersive and dissipative corrections.

    In 1+1D for a single massless scalar field, the Stefan-Boltzmann
    luminosity is L_H = (pi/12) * (k_B * T_H)^2 / hbar. The actual
    flux from the WKB spectrum differs due to EFT corrections.

    Attributes:
        F_total: Total energy flux [W = J/s].
        F_planck: Planck spectrum flux (no corrections) [W].
        F_dispersive: Contribution from dispersive corrections [W].
        F_dissipative: Contribution from dissipative corrections [W].
        F_noise: Contribution from FDR noise floor [W].
        omega_peak: Frequency of peak energy emission [s^-1].
        L_stefan_boltzmann: 1+1D Stefan-Boltzmann luminosity [W].
    """
    F_total: float
    F_planck: float
    F_dispersive: float
    F_dissipative: float
    F_noise: float
    omega_peak: float
    L_stefan_boltzmann: float


def hawking_luminosity_1d(T_H_kelvin: float) -> float:
    """1+1D Stefan-Boltzmann luminosity for a single scalar field.

    L_H = (pi/12) * (k_B * T_H)^2 / hbar

    This is the total power emitted by a 1+1D thermal body at
    temperature T_H through a single channel.

    Args:
        T_H_kelvin: Hawking temperature [K].

    Returns:
        Luminosity [W].
    """
    if T_H_kelvin <= 0:
        return 0.0
    kT = _K_B * T_H_kelvin
    return (np.pi / 12.0) * kT**2 / _HBAR


def compute_energy_flux(
    platform: PlatformParams,
    si_params: SIPlatformParams,
    n_points: int = 100,
    omega_max_factor: float = 8.0,
) -> EnergyFlux:
    """Compute the energy flux through the acoustic horizon.

    Integrates the Hawking spectrum weighted by hbar * omega:

        F = integral d(omega) / (2*pi) * hbar * omega * n(omega)

    using the full WKB spectrum including noise floor and
    EFT corrections through third order.

    The flux is decomposed by computing:
        F_planck: from planck_occupation only
        F_total: from full n_total (including corrections and noise)
        F_dispersive: from the difference due to dispersive corrections
        F_dissipative: from the dissipative contribution
        F_noise: from the noise floor contribution

    Args:
        platform: Natural-unit platform parameters.
        si_params: SI-unit platform parameters.
        n_points: Number of frequency points for integration.
        omega_max_factor: Upper integration limit in units of T_H.

    Returns:
        EnergyFlux with all contributions.
    """
    spectrum = compute_spectrum(
        platform,
        omega_min=0.05,
        omega_max_factor=omega_max_factor,
        n_points=n_points,
    )

    T_H = platform.T_H
    kappa = platform.kappa
    kappa_si = si_params.kappa_si

    # Convert from natural units to SI:
    # In natural units, kappa = 1, so omega_natural = omega_SI / kappa_SI
    # Energy per mode: hbar * omega_SI = hbar * kappa_SI * omega_natural
    # The flux integral in natural units gives a dimensionless number
    # that must be multiplied by (hbar * kappa_SI^2) / (2*pi) to get watts.

    omega_arr = spectrum.omega_array
    d_omega = omega_arr[1] - omega_arr[0] if len(omega_arr) > 1 else 1.0

    # Integrate omega * n(omega) for various contributions
    integrand_total = np.zeros(len(omega_arr))
    integrand_planck = np.zeros(len(omega_arr))
    integrand_noise = np.zeros(len(omega_arr))

    for i, point in enumerate(spectrum.points):
        omega = point.omega
        integrand_total[i] = omega * point.n_total
        integrand_planck[i] = omega * point.n_planck
        integrand_noise[i] = omega * point.n_noise

    # Trapezoidal integration (natural units)
    I_total = np.trapezoid(integrand_total, omega_arr)
    I_planck = np.trapezoid(integrand_planck, omega_arr)
    I_noise = np.trapezoid(integrand_noise, omega_arr)

    # Convert to SI watts: F = hbar * kappa_SI^2 / (2*pi) * I_natural
    conversion = _HBAR * kappa_si**2 / (2.0 * np.pi)
    F_total = conversion * I_total
    F_planck = conversion * I_planck
    F_noise = conversion * I_noise

    # Decompose the non-Planck, non-noise contribution
    F_corrected_hawking = F_total - F_noise
    F_correction = F_corrected_hawking - F_planck

    # Estimate dispersive vs dissipative split from the corrections
    # At leading order: dispersive correction ~ delta_disp * F_planck
    # dissipative correction ~ delta_diss * F_planck
    delta_disp = spectrum.points[len(spectrum.points) // 2].delta_disp
    delta_diss = spectrum.points[len(spectrum.points) // 2].delta_diss
    delta_total = abs(delta_disp) + abs(delta_diss)

    if delta_total > 0:
        F_dispersive = F_correction * abs(delta_disp) / delta_total
        F_dissipative = F_correction * abs(delta_diss) / delta_total
    else:
        F_dispersive = 0.0
        F_dissipative = 0.0

    # Peak emission frequency
    peak_idx = int(np.argmax(integrand_total))
    omega_peak_natural = omega_arr[peak_idx]
    omega_peak_si = omega_peak_natural * kappa_si

    # Stefan-Boltzmann luminosity
    L_sb = hawking_luminosity_1d(si_params.T_H_si)

    return EnergyFlux(
        F_total=F_total,
        F_planck=F_planck,
        F_dispersive=F_dispersive,
        F_dissipative=F_dissipative,
        F_noise=F_noise,
        omega_peak=omega_peak_si,
        L_stefan_boltzmann=L_sb,
    )


# ═══════════════════════════════════════════════════════════════════
# Backreaction evolution
# ═══════════════════════════════════════════════════════════════════

@dataclass
class BackreactionEvolution:
    """Time evolution of the acoustic black hole under backreaction.

    Tracks how the BEC background parameters change as energy is
    radiated away through the Hawking process. The evolution is
    quasi-static (adiabatic): at each timestep, the Hawking spectrum
    is recomputed for the updated background.

    The surface gravity decreases as energy is radiated. ``cooling_model``
    gives the closed form that the steps converge to.

    Attributes:
        times: Time array [s].
        T_H_values: Hawking temperature at each time [K].
        kappa_values: Surface gravity at each time [s^-1].
        n_BEC_values: Condensate density at each time [m^-1].
        c_s_values: Sound speed at each time [m/s].
        F_H_values: Energy flux at each time [W].
        extremality_parameter: kappa(t)/kappa(0) at each time.
        energy_radiated: Cumulative energy radiated [J].
    """
    times: np.ndarray
    T_H_values: np.ndarray
    kappa_values: np.ndarray
    n_BEC_values: np.ndarray
    c_s_values: np.ndarray
    F_H_values: np.ndarray
    extremality_parameter: np.ndarray
    energy_radiated: np.ndarray


def _sound_speed_from_density(n_1D: float, mass: float, g_int: float) -> float:
    """Compute sound speed from 1D density.

    c_s = sqrt(g_1D * n_1D / m)

    Args:
        n_1D: Quasi-1D linear density [m^-1].
        mass: Atomic mass [kg].
        g_int: 1D interaction strength [J*m].

    Returns:
        Sound speed [m/s].
    """
    if n_1D <= 0 or g_int <= 0:
        return 0.0
    return np.sqrt(g_int * n_1D / mass)


def _kappa_from_density(
    n_1D: float,
    n_1D_0: float,
    kappa_0: float,
    p: float,
) -> float:
    """Surface gravity at a depleted density: kappa = kappa_0 (n/n_0)^p.

    kappa is a velocity gradient. For a Mach profile of fixed shape it is c_s
    divided by the horizon width:

    - width proportional to the healing length, about hbar / (m c_s):
      kappa ~ m c_s^2 / hbar, proportional to n, so p = 1;
    - width fixed by the trap or nozzle: kappa ~ c_s, proportional to
      sqrt(n), so p = 1/2.

    Which one applies is a modelling choice. This module does not derive it.

    Args:
        n_1D: Current density [m^-1].
        n_1D_0: Initial density [m^-1].
        kappa_0: Initial surface gravity [s^-1].
        p: Density exponent.

    Returns:
        Surface gravity [s^-1].
    """
    if n_1D <= 0 or n_1D_0 <= 0:
        return 0.0
    return kappa_0 * (n_1D / n_1D_0) ** p


def backreaction_evolution(
    si_params: SIPlatformParams,
    t_max: float | None = None,
    n_steps: int = 500,
) -> BackreactionEvolution:
    """Compute the quasi-static backreaction evolution.

    At each timestep:
        1. Compute the Hawking luminosity L_H ~ (k_B * T_H)^2 / hbar
        2. Energy lost per timestep: dE = L_H * dt
        3. Density change: dn = -dE / (mu(n) * L_condensate), where
           mu(n) = g n is the chemical potential at the current density. This
           takes dE from the interaction energy g n^2 L_condensate / 2
        4. Update c_s, kappa, T_H from the new density

    The quasi-static approximation is valid when tau_BR >> 1/kappa,
    which is overwhelmingly satisfied for macroscopic BECs.

    This steps the equations above forward and assumes no closed form. In the
    limit of small steps the density is ``acoustic_density_fraction``, which is
    exp(-t/tau_cool) at p = 1 and 1 - t/tau_cool at p = 1/2. Balbinot et al. (2005), Eq. (Tsonic), gives a cooling law that
    is linear in t at short times, for a constant-sound-speed nozzle. It does
    not give an exponential, and it does not treat a condensate.

    Args:
        si_params: SI-unit platform parameters.
        t_max: Maximum evolution time [s]. If None, uses 5 * tau_cool.
        n_steps: Number of time steps.

    Returns:
        BackreactionEvolution with the full time history.
    """
    # Initial state
    kappa_0 = si_params.kappa_si
    c_s_0 = si_params.c_s_si
    n_0 = si_params.n_1D
    mass = si_params.mass
    mu = si_params.chemical_potential
    T_H_0 = si_params.T_H_si

    # Interaction strength from chemical potential: g_int = mu / n_1D
    g_int = mu / n_0 if n_0 > 0 else 0.0

    # Condensate length scale (order of magnitude)
    # L_cond ~ N_atoms / n_1D
    N = si_params.n_atoms
    L_cond = N / n_0 if n_0 > 0 else 1.0

    # Initial luminosity for timescale estimate
    L_H_0 = hawking_luminosity_1d(T_H_0)

    # Cooling timescale estimate
    tau_cool = N * mu / L_H_0 if L_H_0 > 0 else 1e10

    if t_max is None:
        t_max = 5.0 * tau_cool

    times = np.linspace(0, t_max, n_steps)
    dt = times[1] - times[0] if n_steps > 1 else t_max

    # Arrays for the evolution
    T_H_arr = np.zeros(n_steps)
    kappa_arr = np.zeros(n_steps)
    n_BEC_arr = np.zeros(n_steps)
    c_s_arr = np.zeros(n_steps)
    F_H_arr = np.zeros(n_steps)
    E_radiated_arr = np.zeros(n_steps)

    # Initial conditions
    n_current = n_0
    kappa_current = kappa_0
    c_s_current = c_s_0
    T_H_current = T_H_0
    E_radiated = 0.0

    for i in range(n_steps):
        # Record state
        T_H_arr[i] = T_H_current
        kappa_arr[i] = kappa_current
        n_BEC_arr[i] = n_current
        c_s_arr[i] = c_s_current
        E_radiated_arr[i] = E_radiated

        # Hawking luminosity at current temperature
        L_H = hawking_luminosity_1d(T_H_current)
        F_H_arr[i] = L_H

        if i < n_steps - 1:
            # Energy radiated in this timestep
            dE = L_H * dt

            # Each lost atom gives up mu(n) = g n
            mu_current = g_int * n_current
            if mu_current > 0 and L_cond > 0:
                n_current = max(n_current - dE / (mu_current * L_cond), 0.0)

            # Update sound speed
            c_s_current = _sound_speed_from_density(n_current, mass, g_int)

            # Update surface gravity
            kappa_current = _kappa_from_density(
                n_current, n_0, kappa_0, si_params.kappa_density_exponent,
            )

            # Update Hawking temperature
            T_H_current = hawking_temperature(kappa_current)

            # Cumulative energy radiated
            E_radiated += dE

    # Extremality parameter: kappa(t) / kappa(0)
    extremality = kappa_arr / kappa_0

    return BackreactionEvolution(
        times=times,
        T_H_values=T_H_arr,
        kappa_values=kappa_arr,
        n_BEC_values=n_BEC_arr,
        c_s_values=c_s_arr,
        F_H_values=F_H_arr,
        extremality_parameter=extremality,
        energy_radiated=E_radiated_arr,
    )


# ═══════════════════════════════════════════════════════════════════
# Cooling timescale
# ═══════════════════════════════════════════════════════════════════

@dataclass
class CoolingTimescale:
    """Characteristic timescales for acoustic black hole cooling.

    ``T_H_half_life`` is the halving time of the model that
    ``backreaction_evolution`` steps forward: tau_cool * ln(2) at p = 1, and
    3 tau_cool / 4 at p = 1/2.

    Attributes:
        tau_cool: Characteristic cooling timescale [s].
        T_H_half_life: Time at which T_H has fallen to half [s].
        final_T_H: Asymptotic T_H (formally zero) [K].
        E_total: Interaction energy N mu / 2 [J].
        L_H_initial: Initial Hawking luminosity [W].
        tau_over_lifetime: tau_cool / BEC lifetime.
        is_observable: Whether backreaction is observable within BEC lifetime.
        adiabaticity_ratio: tau_cool * kappa (should be >> 1).
    """
    tau_cool: float
    T_H_half_life: float
    final_T_H: float
    E_total: float
    L_H_initial: float
    tau_over_lifetime: float
    is_observable: bool
    adiabaticity_ratio: float


def cooling_timescale(si_params: SIPlatformParams) -> CoolingTimescale:
    """Compute the cooling timescale for an acoustic black hole.

    tau_cool = N * mu / L_H
             = N * mu / [(pi/12) * (k_B * T_H)^2 / hbar]

    This is twice the interaction energy E_total divided by the luminosity.

    The adiabatic ratio tau_cool * kappa >> 1 confirms the
    quasi-static approximation is valid.

    Observability criterion: tau_cool / t_BEC < 100, where
    t_BEC is the useful lifetime of the acoustic BH configuration.
    Even tau_cool / t_BEC ~ 100 would show ~1% density change.

    Args:
        si_params: SI-unit platform parameters.

    Returns:
        CoolingTimescale with all diagnostic quantities.
    """
    N = si_params.n_atoms
    mu = si_params.chemical_potential
    T_H = si_params.T_H_si
    kappa = si_params.kappa_si
    t_life = si_params.bec_lifetime

    E_total = N * mu / 2
    L_H = hawking_luminosity_1d(T_H)

    if L_H > 0:
        tau_cool = N * mu / L_H
    else:
        tau_cool = float('inf')

    T_H_half_life = acoustic_cooling_half_life(
        tau_cool, si_params.kappa_density_exponent)

    tau_over_lifetime = tau_cool / t_life if t_life > 0 else float('inf')

    # Observable if we can detect ~1% change within the BEC lifetime
    is_observable = tau_over_lifetime < 100.0

    # Adiabaticity ratio: should be >> 1 for quasi-static approximation
    adiabaticity_ratio = tau_cool * kappa

    return CoolingTimescale(
        tau_cool=tau_cool,
        T_H_half_life=T_H_half_life,
        final_T_H=0.0,
        E_total=E_total,
        L_H_initial=L_H,
        tau_over_lifetime=tau_over_lifetime,
        is_observable=is_observable,
        adiabaticity_ratio=adiabaticity_ratio,
    )


# ═══════════════════════════════════════════════════════════════════
# Platform backreaction summary
# ═══════════════════════════════════════════════════════════════════

@dataclass
class PlatformBackreaction:
    """Complete backreaction analysis for a single BEC platform.

    Attributes:
        platform_name: Platform identifier.
        si_params: SI-unit parameters.
        flux: Energy flux decomposition.
        timescale: Cooling timescale analysis.
        evolution: Time evolution of background fields.
    """
    platform_name: str
    si_params: SIPlatformParams
    flux: EnergyFlux
    timescale: CoolingTimescale
    evolution: BackreactionEvolution


def platform_backreaction(
    platform_key: str,
    evolution_steps: int = 500,
) -> PlatformBackreaction:
    """Compute complete backreaction analysis for one platform.

    Args:
        platform_key: One of 'steinhauer', 'heidelberg', 'trento'.
        evolution_steps: Number of timesteps for the evolution.

    Returns:
        PlatformBackreaction with flux, timescale, and evolution.
    """
    platform_factory = ALL_PLATFORMS[platform_key]
    platform = platform_factory()

    si_factory = ALL_SI_PLATFORMS[platform_key]
    si_params = si_factory()

    flux = compute_energy_flux(platform, si_params)
    timescale = cooling_timescale(si_params)
    evolution = backreaction_evolution(si_params, n_steps=evolution_steps)

    return PlatformBackreaction(
        platform_name=si_params.name,
        si_params=si_params,
        flux=flux,
        timescale=timescale,
        evolution=evolution,
    )


def all_platform_backreaction(
    evolution_steps: int = 200,
) -> dict[str, PlatformBackreaction]:
    """Compute backreaction analysis for all three BEC platforms.

    Returns:
        Dict mapping platform key to PlatformBackreaction.
    """
    results = {}
    for key in ALL_SI_PLATFORMS:
        results[key] = platform_backreaction(key, evolution_steps)
    return results


# ═══════════════════════════════════════════════════════════════════
# Analytic approximations
# ═══════════════════════════════════════════════════════════════════

def cooling_model(
    kappa_0: float,
    tau_cool: float,
    times: np.ndarray,
    p: float = 1.0,
) -> tuple[np.ndarray, np.ndarray]:
    """Closed-form cooling law, kappa(t) = kappa_0 (n(t)/n_0)^p.

    p = 1 gives kappa_0 exp(-t/tau_cool), and p = 1/2 gives
    kappa_0 sqrt(1 - t/tau_cool) until the condensate is used up.

    Lean: SKEFTHawking.AcousticCoolingLaw.surfaceGravity_exp,
      SKEFTHawking.AcousticCoolingLaw.surfaceGravity_sqrt
    Aristotle: manual

    Args:
        kappa_0: Initial surface gravity [s^-1].
        tau_cool: Cooling timescale [s].
        times: Time array [s].
        p: Density exponent of kappa.

    Returns:
        Tuple of (kappa_array, T_H_array in Kelvin).
    """
    kappa_arr = kappa_0 * acoustic_density_fraction(times, tau_cool, p) ** p
    return kappa_arr, hawking_temperature(kappa_arr)


def density_depletion_fraction(
    t: float,
    tau_cool: float,
    p: float = 1.0,
) -> float:
    """Fraction of the condensate density lost to Hawking radiation.

    This is close to t / tau_cool for t << tau_cool, whatever p is. It must
    stay small (< 0.1) for the Bogoliubov approximation to hold.

    Args:
        t: Time [s].
        tau_cool: Cooling timescale [s].
        p: Density exponent of kappa.

    Returns:
        Fractional density depletion (0 at t = 0).
    """
    return 1.0 - acoustic_density_fraction(t, tau_cool, p)
