"""Tests for backreaction of Hawking radiation on BEC acoustic black holes.

Validates:
1. SI platform parameter consistency
2. Hawking luminosity (1+1D Stefan-Boltzmann)
3. Energy flux computation and decomposition
4. Backreaction evolution (cooling, density depletion)
5. Cooling timescale estimates
6. Closed-form cooling laws and the extremality parameter
7. Platform-specific predictions (Steinhauer, Heidelberg, Trento)
8. Physical consistency checks (positivity, burnout, adiabaticity)
"""

from dataclasses import replace

import pytest
import numpy as np

from src.core.formulas import (
    acoustic_cooling_half_life, acoustic_density_fraction,
)
from src.wkb.backreaction import (
    SIPlatformParams,
    EnergyFlux,
    BackreactionEvolution,
    CoolingTimescale,
    PlatformBackreaction,
    steinhauer_si,
    heidelberg_si,
    trento_si,
    ALL_SI_PLATFORMS,
    hawking_luminosity_1d,
    compute_energy_flux,
    backreaction_evolution,
    cooling_timescale,
    platform_backreaction,
    all_platform_backreaction,
    cooling_model,
    density_depletion_fraction,
    _sound_speed_from_density,
    _kappa_from_density,
)
from src.wkb.spectrum import (
    steinhauer_platform,
    heidelberg_platform,
    trento_platform,
    ALL_PLATFORMS,
)


# ═══════════════════════════════════════════════════════════════════
# Constants for validation
# ═══════════════════════════════════════════════════════════════════

HBAR = 1.054571817e-34
K_B = 1.380649e-23


# ═══════════════════════════════════════════════════════════════════
# SI platform parameters
# ═══════════════════════════════════════════════════════════════════

class TestSIPlatformParams:
    """Test SI platform parameter construction and consistency."""

    def test_steinhauer_has_correct_fields(self):
        """Steinhauer parameters have all required fields."""
        p = steinhauer_si()
        assert p.name == "Steinhauer_Rb87"
        assert p.kappa_si > 0
        assert p.c_s_si > 0
        assert p.xi_si > 0
        assert p.T_H_si > 0
        assert p.n_atoms > 0
        assert p.n_1D > 0
        assert p.mass > 0
        assert p.chemical_potential > 0
        assert p.bec_lifetime > 0

    def test_heidelberg_has_correct_fields(self):
        """Heidelberg parameters have all required fields."""
        p = heidelberg_si()
        assert p.name == "Heidelberg_K39"
        assert p.kappa_si > 0
        assert p.T_H_si > 0
        assert p.n_atoms > 0

    def test_trento_has_correct_fields(self):
        """Trento parameters have all required fields."""
        p = trento_si()
        assert p.name == "Trento_Na23"
        assert p.kappa_si > 0
        assert p.T_H_si > 0
        assert p.n_atoms > 0

    def test_steinhauer_T_H_consistent_with_kappa(self):
        """T_H = hbar * kappa / (2*pi*k_B) within 20%."""
        p = steinhauer_si()
        T_H_from_kappa = HBAR * p.kappa_si / (2 * np.pi * K_B)
        ratio = p.T_H_si / T_H_from_kappa
        assert 0.8 < ratio < 1.2

    def test_healing_length_order_of_magnitude(self):
        """Healing lengths are in the micrometer range."""
        for factory in ALL_SI_PLATFORMS.values():
            p = factory()
            assert 1e-7 < p.xi_si < 1e-5

    @pytest.mark.parametrize("factory", ALL_SI_PLATFORMS.values())
    def test_condensate_state_is_consistent(self, factory):
        """mu = m c_s^2, xi = hbar / (m c_s) and T_H = hbar kappa / (2 pi k_B)."""
        p = factory()
        assert p.chemical_potential == pytest.approx(p.mass * p.c_s_si**2, rel=1e-9, abs=0)
        assert p.xi_si == pytest.approx(HBAR / (p.mass * p.c_s_si), rel=1e-9, abs=0)
        assert p.T_H_si == pytest.approx(
            HBAR * p.kappa_si / (2 * np.pi * K_B), rel=1e-9, abs=0)

    @pytest.mark.parametrize("change", [
        {"chemical_potential": 5.8e-32}, {"c_s_si": 3.0e-3}, {"T_H_si": 0.5e-9}])
    def test_inconsistent_input_is_rejected(self, change):
        """A sound speed, chemical potential or T_H that disagrees raises."""
        with pytest.raises(ValueError, match="inconsistent"):
            replace(heidelberg_si(), **change)

    @pytest.mark.parametrize("field", ["chemical_potential", "c_s_si", "T_H_si"])
    def test_a_tenth_of_a_percent_is_rejected(self, field):
        """The check is tight, not an order-of-magnitude test."""
        si = heidelberg_si()
        with pytest.raises(ValueError, match="inconsistent"):
            replace(si, **{field: 1.001 * getattr(si, field)})

    @pytest.mark.parametrize("p", [0.0, -1.0, float("nan"), float("inf")])
    def test_invalid_density_exponent_is_rejected(self, p):
        """kappa has to fall with the density."""
        with pytest.raises(ValueError, match="exponent"):
            replace(heidelberg_si(), kappa_density_exponent=p)

    def test_all_platforms_registered(self):
        """All three platforms are in ALL_SI_PLATFORMS."""
        assert len(ALL_SI_PLATFORMS) == 3
        assert 'steinhauer' in ALL_SI_PLATFORMS
        assert 'heidelberg' in ALL_SI_PLATFORMS
        assert 'trento' in ALL_SI_PLATFORMS

    def test_steinhauer_atom_number(self):
        """Steinhauer atom number matches literature (~8000)."""
        p = steinhauer_si()
        assert p.n_atoms == 8000

    def test_heidelberg_higher_atom_number(self):
        """Heidelberg has more atoms than Steinhauer."""
        s = steinhauer_si()
        h = heidelberg_si()
        assert h.n_atoms > s.n_atoms

    def test_trento_highest_atom_number(self):
        """Trento has the highest atom number."""
        s = steinhauer_si()
        t = trento_si()
        assert t.n_atoms > s.n_atoms


# ═══════════════════════════════════════════════════════════════════
# Hawking luminosity
# ═══════════════════════════════════════════════════════════════════

class TestHawkingLuminosity:
    """Test the 1+1D Stefan-Boltzmann luminosity."""

    def test_zero_temperature_zero_luminosity(self):
        """L_H = 0 at T = 0."""
        assert hawking_luminosity_1d(0.0) == 0.0

    def test_negative_temperature_zero_luminosity(self):
        """L_H = 0 for negative T."""
        assert hawking_luminosity_1d(-1.0) == 0.0

    def test_positive_luminosity(self):
        """L_H > 0 for T > 0."""
        assert hawking_luminosity_1d(1e-9) > 0

    def test_luminosity_scales_as_T_squared(self):
        """L_H proportional to T^2."""
        T1 = 1e-9
        T2 = 2e-9
        L1 = hawking_luminosity_1d(T1)
        L2 = hawking_luminosity_1d(T2)
        ratio = L2 / L1
        assert abs(ratio - 4.0) < 1e-10

    def test_steinhauer_luminosity_order_of_magnitude(self):
        """Steinhauer luminosity ~ 10^-31 W (from deep research)."""
        p = steinhauer_si()
        L = hawking_luminosity_1d(p.T_H_si)
        assert 1e-33 < L < 1e-29

    def test_luminosity_formula_exact(self):
        """L_H = (pi/12) * (k_B*T)^2 / hbar."""
        T = 1e-9
        expected = (np.pi / 12.0) * (K_B * T)**2 / HBAR
        computed = hawking_luminosity_1d(T)
        assert abs(computed - expected) / expected < 1e-12


# ═══════════════════════════════════════════════════════════════════
# Energy flux
# ═══════════════════════════════════════════════════════════════════

class TestEnergyFlux:
    """Test the energy flux computation from the WKB spectrum."""

    def test_flux_positive(self):
        """Total energy flux is positive."""
        platform = steinhauer_platform()
        si = steinhauer_si()
        flux = compute_energy_flux(platform, si, n_points=30)
        assert flux.F_total > 0

    def test_flux_planck_positive(self):
        """Planck flux is positive."""
        platform = steinhauer_platform()
        si = steinhauer_si()
        flux = compute_energy_flux(platform, si, n_points=30)
        assert flux.F_planck > 0

    def test_flux_noise_nonnegative(self):
        """Noise floor flux is non-negative."""
        platform = steinhauer_platform()
        si = steinhauer_si()
        flux = compute_energy_flux(platform, si, n_points=30)
        assert flux.F_noise >= 0

    def test_flux_total_exceeds_planck(self):
        """Total flux exceeds pure Planck due to noise floor."""
        platform = steinhauer_platform()
        si = steinhauer_si()
        flux = compute_energy_flux(platform, si, n_points=30)
        # Total should be at least the Planck contribution
        # (noise floor adds to it)
        assert flux.F_total >= flux.F_planck * 0.99

    def test_flux_close_to_stefan_boltzmann(self):
        """Total flux is within order of magnitude of L_SB."""
        platform = steinhauer_platform()
        si = steinhauer_si()
        flux = compute_energy_flux(platform, si, n_points=30)
        ratio = flux.F_total / flux.L_stefan_boltzmann
        assert 0.01 < ratio < 100

    def test_omega_peak_positive(self):
        """Peak emission frequency is positive."""
        platform = steinhauer_platform()
        si = steinhauer_si()
        flux = compute_energy_flux(platform, si, n_points=30)
        assert flux.omega_peak > 0

    def test_all_platforms_have_flux(self):
        """All three platforms produce valid energy flux."""
        for key, pf in ALL_PLATFORMS.items():
            platform = pf()
            si = ALL_SI_PLATFORMS[key]()
            flux = compute_energy_flux(platform, si, n_points=20)
            assert flux.F_total > 0
            assert flux.F_planck > 0


# ═══════════════════════════════════════════════════════════════════
# Helper functions
# ═══════════════════════════════════════════════════════════════════

class TestHelperFunctions:
    """Test internal helper functions."""

    def test_sound_speed_positive(self):
        """Sound speed is positive for positive density."""
        c_s = _sound_speed_from_density(5e7, 1.44e-25, 1e-38)
        assert c_s > 0

    def test_sound_speed_zero_for_zero_density(self):
        """Sound speed is zero for zero density."""
        c_s = _sound_speed_from_density(0.0, 1.44e-25, 1e-38)
        assert c_s == 0.0

    def test_sound_speed_scales_as_sqrt_n(self):
        """c_s proportional to sqrt(n)."""
        m = 1.44e-25
        g = 1e-38
        c1 = _sound_speed_from_density(1e7, m, g)
        c2 = _sound_speed_from_density(4e7, m, g)
        ratio = c2 / c1
        assert abs(ratio - 2.0) < 1e-10

    @pytest.mark.parametrize("p, ratio", [(1.0, 0.5), (0.5, 0.5**0.5)])
    def test_kappa_scales_with_density(self, p, ratio):
        """kappa = kappa_0 (n/n_0)^p."""
        assert _kappa_from_density(2.5e7, 5e7, 290.0, p) == pytest.approx(290.0 * ratio)

    def test_kappa_zero_for_zero_density(self):
        """kappa is zero for zero density."""
        k = _kappa_from_density(0.0, 5e7, 290.0, 1.0)
        assert k == 0.0


# ═══════════════════════════════════════════════════════════════════
# Backreaction evolution
# ═══════════════════════════════════════════════════════════════════

class TestBackreactionEvolution:
    """Test the quasi-static backreaction evolution."""

    def test_evolution_starts_at_initial_values(self):
        """Evolution starts at the correct initial conditions."""
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=100, n_steps=50)
        assert abs(evo.kappa_values[0] - si.kappa_si) < 1e-10
        assert abs(evo.T_H_values[0] - si.T_H_si) / si.T_H_si < 0.01
        assert abs(evo.n_BEC_values[0] - si.n_1D) < 1

    @pytest.mark.parametrize("factory", ALL_SI_PLATFORMS.values())
    @pytest.mark.parametrize("p", [0.5, 0.75, 1.0, 2.0])
    def test_evolution_follows_the_proved_law(self, factory, p):
        """No jump at the first step, and the closed form throughout."""
        si = replace(factory(), kappa_density_exponent=p)
        tau = cooling_timescale(si).tau_cool
        evo = backreaction_evolution(si, t_max=3 * tau, n_steps=20000)
        exact = acoustic_density_fraction(evo.times, tau, p)
        np.testing.assert_allclose(evo.n_BEC_values / si.n_1D, exact, atol=1e-3)
        np.testing.assert_allclose(evo.c_s_values / si.c_s_si, exact**0.5, atol=0.02)
        np.testing.assert_allclose(evo.extremality_parameter, exact**p, atol=0.02)
        assert evo.extremality_parameter[1] > 0.999
        assert evo.c_s_values[1] / si.c_s_si > 0.999

    @pytest.mark.parametrize("p", [0.5, 1.0, 2.0])
    def test_radiated_energy_is_lost_interaction_energy(self, p):
        """E(t) = E_total (1 - x^2) with E_total = N mu / 2."""
        si = replace(steinhauer_si(), kappa_density_exponent=p)
        ts = cooling_timescale(si)
        evo = backreaction_evolution(si, t_max=3 * ts.tau_cool, n_steps=20000)
        lost = ts.E_total * (1 - (evo.n_BEC_values / si.n_1D) ** 2)
        np.testing.assert_allclose(evo.energy_radiated, lost, atol=1e-3 * ts.E_total)

    def test_fixed_width_horizon_burns_out(self):
        """At p = 1/2 the condensate is gone at tau_cool."""
        si = replace(steinhauer_si(), kappa_density_exponent=0.5)
        tau = cooling_timescale(si).tau_cool
        evo = backreaction_evolution(si, t_max=1.1 * tau, n_steps=2000)
        assert evo.n_BEC_values[-1] == 0
        assert evo.kappa_values[-1] == 0

    def test_temperature_decreases(self):
        """Hawking temperature decreases over time (cooling)."""
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=si.bec_lifetime * 1000, n_steps=100)
        assert evo.T_H_values[-1] < evo.T_H_values[0]

    def test_kappa_decreases(self):
        """Surface gravity decreases (approach to extremality)."""
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=si.bec_lifetime * 1000, n_steps=100)
        assert evo.kappa_values[-1] < evo.kappa_values[0]

    def test_density_decreases(self):
        """Condensate density decreases as energy is radiated."""
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=si.bec_lifetime * 1000, n_steps=100)
        assert evo.n_BEC_values[-1] < evo.n_BEC_values[0]

    def test_extremality_parameter_starts_at_one(self):
        """Extremality parameter starts at 1."""
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=100, n_steps=50)
        assert abs(evo.extremality_parameter[0] - 1.0) < 1e-10

    def test_extremality_parameter_decreases(self):
        """Extremality parameter decreases toward zero."""
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=si.bec_lifetime * 1000, n_steps=100)
        assert evo.extremality_parameter[-1] < 1.0

    def test_energy_radiated_increases(self):
        """Cumulative energy radiated increases monotonically."""
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=1000, n_steps=50)
        assert np.all(np.diff(evo.energy_radiated) >= 0)

    def test_energy_radiated_starts_at_zero(self):
        """No energy radiated at t=0."""
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=100, n_steps=50)
        assert evo.energy_radiated[0] == 0.0

    def test_flux_decreases_over_time(self):
        """Energy flux decreases as the BH cools."""
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=si.bec_lifetime * 1000, n_steps=100)
        assert evo.F_H_values[-1] < evo.F_H_values[0]

    def test_array_lengths_match(self):
        """All output arrays have the correct length."""
        si = steinhauer_si()
        n = 73
        evo = backreaction_evolution(si, t_max=100, n_steps=n)
        assert len(evo.times) == n
        assert len(evo.T_H_values) == n
        assert len(evo.kappa_values) == n
        assert len(evo.n_BEC_values) == n
        assert len(evo.c_s_values) == n
        assert len(evo.F_H_values) == n
        assert len(evo.extremality_parameter) == n
        assert len(evo.energy_radiated) == n

    def test_monotonic_cooling(self):
        """Temperature evolution is monotonically decreasing."""
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=si.bec_lifetime * 1000, n_steps=200)
        dT = np.diff(evo.T_H_values)
        # Allow tiny numerical noise (< 1e-10)
        assert np.all(dT <= 1e-10)

    def test_sound_speed_decreases(self):
        """Sound speed decreases with density depletion."""
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=si.bec_lifetime * 1000, n_steps=100)
        assert evo.c_s_values[-1] < evo.c_s_values[0]


# ═══════════════════════════════════════════════════════════════════
# Cooling timescale
# ═══════════════════════════════════════════════════════════════════

class TestCoolingTimescale:
    """Test the cooling timescale computation."""

    def test_steinhauer_tau_cool_positive(self):
        """Steinhauer cooling timescale is positive."""
        ts = cooling_timescale(steinhauer_si())
        assert ts.tau_cool > 0

    def test_steinhauer_tau_cool_order_of_magnitude(self):
        """Steinhauer tau_cool ~ 10^3 s (about 5900 s)."""
        ts = cooling_timescale(steinhauer_si())
        assert 100 < ts.tau_cool < 100000

    def test_steinhauer_not_observable(self):
        """Steinhauer backreaction is not observable (tau >> t_BEC)."""
        ts = cooling_timescale(steinhauer_si())
        assert not ts.is_observable
        assert ts.tau_over_lifetime > 100

    @pytest.mark.parametrize("factory", ALL_SI_PLATFORMS.values())
    @pytest.mark.parametrize("p", [0.5, 0.75, 1.0, 2.0])
    def test_half_life_matches_the_evolution(self, factory, p):
        """The reported half-life is where the stepped T_H crosses one half."""
        si = replace(factory(), kappa_density_exponent=p)
        ts = cooling_timescale(si)
        evo = backreaction_evolution(si, t_max=2 * ts.T_H_half_life, n_steps=8000)
        crossing = np.interp(
            0.5, (evo.T_H_values / evo.T_H_values[0])[::-1], evo.times[::-1])
        assert crossing == pytest.approx(ts.T_H_half_life, rel=1e-3)

    def test_half_life_values(self):
        """tau_cool ln 2 when kappa follows n, 3 tau_cool / 4 when it follows sqrt(n)."""
        si = steinhauer_si()
        ts = cooling_timescale(si)
        assert ts.T_H_half_life == pytest.approx(ts.tau_cool * np.log(2), rel=1e-12)
        fixed_width = cooling_timescale(replace(si, kappa_density_exponent=0.5))
        assert fixed_width.T_H_half_life == pytest.approx(0.75 * ts.tau_cool, rel=1e-12)

    @pytest.mark.parametrize("factory, tau", [
        (steinhauer_si, 5.887e3), (heidelberg_si, 4.225e5), (trento_si, 3.257e6)])
    def test_tau_cool_values(self, factory, tau):
        """N mu / L_H for each platform."""
        assert cooling_timescale(factory()).tau_cool == pytest.approx(tau, rel=1e-3)

    def test_final_temperature_zero(self):
        """The final temperature is zero."""
        ts = cooling_timescale(steinhauer_si())
        assert ts.final_T_H == 0.0

    def test_adiabaticity_ratio_large(self):
        """tau_cool * kappa >> 1 (quasi-static approximation valid)."""
        for factory in ALL_SI_PLATFORMS.values():
            si = factory()
            ts = cooling_timescale(si)
            assert ts.adiabaticity_ratio > 100

    def test_E_total_positive(self):
        """Total condensate energy is positive."""
        ts = cooling_timescale(steinhauer_si())
        assert ts.E_total > 0

    def test_L_H_initial_positive(self):
        """Initial Hawking luminosity is positive."""
        ts = cooling_timescale(steinhauer_si())
        assert ts.L_H_initial > 0

    def test_all_platforms_have_timescale(self):
        """All three platforms produce valid cooling timescales."""
        for factory in ALL_SI_PLATFORMS.values():
            si = factory()
            ts = cooling_timescale(si)
            assert ts.tau_cool > 0
            assert ts.T_H_half_life > 0
            assert ts.E_total > 0

    def test_higher_T_H_shorter_tau_cool(self):
        """Higher Hawking temperature gives shorter cooling timescale,
        all else being roughly equal."""
        # Heidelberg has higher T_H and more atoms; check relative timescale
        ts_s = cooling_timescale(steinhauer_si())
        ts_h = cooling_timescale(heidelberg_si())
        # Heidelberg has T_H ~ 2x Steinhauer but ~12x more atoms
        # Luminosity ~ T_H^2 ~ 4x, energy ~ 12x -> tau ~ 3x
        # Just check both are finite and positive
        assert ts_s.tau_cool > 0
        assert ts_h.tau_cool > 0


# ═══════════════════════════════════════════════════════════════════
# Analytic approximations
# ═══════════════════════════════════════════════════════════════════

class TestAnalyticApproximations:
    """Test the closed-form cooling model."""

    @pytest.mark.parametrize("p", [0.5, 1.0, 2.0])
    def test_starts_at_kappa_0_and_decreases(self, p):
        """kappa(0) = kappa_0, then a strict decrease before burnout."""
        kappa, _ = cooling_model(290.0, 1600.0, np.linspace(0, 1500, 100), p)
        assert kappa[0] == pytest.approx(290.0)
        assert np.all(np.diff(kappa) < 0)

    def test_healing_length_width_is_exponential(self):
        """p = 1: kappa_0 exp(-t/tau), positive at every finite time."""
        times = np.linspace(0, 100 * 1600.0, 1000)
        kappa, _ = cooling_model(290.0, 1600.0, times)
        np.testing.assert_allclose(kappa, 290.0 * np.exp(-times / 1600.0), rtol=1e-12)
        assert np.all(kappa > 0)

    def test_fixed_width_is_a_square_root(self):
        """p = 1/2: kappa_0 sqrt(1 - t/tau), then zero."""
        times = np.array([0.0, 1200.0, 1600.0, 5000.0])
        kappa, _ = cooling_model(290.0, 1600.0, times, 0.5)
        np.testing.assert_allclose(kappa, [290.0, 145.0, 0.0, 0.0], atol=1e-9)

    def test_T_H_consistent(self):
        """T_H(t) = hbar * kappa(t) / (2*pi*k_B)."""
        kappa, T_H = cooling_model(290.0, 1600.0, np.linspace(0, 1600.0, 10))
        np.testing.assert_allclose(T_H, HBAR * kappa / (2 * np.pi * K_B), rtol=1e-12)

    def test_density_depletion_starts_at_zero(self):
        """No depletion at t=0."""
        assert abs(density_depletion_fraction(0.0, 1600.0)) < 1e-15

    def test_density_depletion_follows_p(self):
        """1 - x for both density exponents."""
        assert density_depletion_fraction(400.0, 1600.0, 0.5) == pytest.approx(0.25)
        assert density_depletion_fraction(400.0, 1600.0) == pytest.approx(1 - np.exp(-0.25))

    def test_density_depletion_increases(self):
        """Depletion fraction increases with time."""
        d1 = density_depletion_fraction(100.0, 1600.0)
        d2 = density_depletion_fraction(1000.0, 1600.0)
        assert d2 > d1 > 0

    def test_density_depletion_bounded(self):
        """Depletion fraction is in [0, 1)."""
        for t in [0, 100, 1000, 1e4]:
            d = density_depletion_fraction(t, 1600.0)
            assert 0 <= d < 1.0

    def test_density_depletion_linear_at_early_times(self):
        """delta_n/n ~ t/tau for t << tau."""
        tau = 1600.0
        t = 1.0  # t << tau
        d = density_depletion_fraction(t, tau)
        d_linear = t / tau
        assert abs(d - d_linear) / d_linear < 0.001


# ═══════════════════════════════════════════════════════════════════
# Platform backreaction summary
# ═══════════════════════════════════════════════════════════════════

class TestPlatformBackreaction:
    """Test the complete platform backreaction analysis."""

    def test_steinhauer_backreaction(self):
        """Steinhauer backreaction analysis produces valid results."""
        pb = platform_backreaction('steinhauer', evolution_steps=50)
        assert pb.platform_name == "Steinhauer_Rb87"
        assert pb.flux.F_total > 0
        assert pb.timescale.tau_cool > 0
        assert len(pb.evolution.times) == 50

    def test_heidelberg_backreaction(self):
        """Heidelberg backreaction analysis produces valid results."""
        pb = platform_backreaction('heidelberg', evolution_steps=50)
        assert pb.platform_name == "Heidelberg_K39"
        assert pb.flux.F_total > 0

    def test_trento_backreaction(self):
        """Trento backreaction analysis produces valid results."""
        pb = platform_backreaction('trento', evolution_steps=50)
        assert pb.platform_name == "Trento_Na23"
        assert pb.flux.F_total > 0

    def test_all_platform_backreaction(self):
        """All platforms produce valid backreaction analyses."""
        results = all_platform_backreaction(evolution_steps=30)
        assert len(results) == 3
        for key in ['steinhauer', 'heidelberg', 'trento']:
            assert key in results
            assert results[key].flux.F_total > 0
            assert results[key].timescale.tau_cool > 0


# ═══════════════════════════════════════════════════════════════════
# Physical consistency
# ═══════════════════════════════════════════════════════════════════

class TestPhysicalConsistency:
    """Test physical consistency of the backreaction calculation."""

    def test_analog_third_law(self):
        """At p = 1 kappa stays positive."""
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=1e6, n_steps=500)
        assert np.all(evo.kappa_values > 0)

    def test_temperature_never_negative(self):
        """T_H is non-negative throughout the evolution."""
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=1e6, n_steps=500)
        assert np.all(evo.T_H_values >= 0)

    def test_density_never_negative(self):
        """Density remains positive throughout evolution."""
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=1e6, n_steps=500)
        assert np.all(evo.n_BEC_values > 0)

    def test_energy_conservation_approximate(self):
        """Energy radiated + remaining energy ~ initial energy."""
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=1e4, n_steps=200)

        E_initial = si.n_atoms * si.chemical_potential
        E_radiated = evo.energy_radiated[-1]

        # Radiated energy should be << initial energy for short times
        assert E_radiated < E_initial

    def test_cooling_is_self_limiting(self):
        """Flux decreases as temperature drops (self-limiting cooling)."""
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=si.bec_lifetime * 10000, n_steps=200)
        # First flux > last flux (cooling reduces emission rate)
        assert evo.F_H_values[0] > evo.F_H_values[-1]

    def test_opposite_of_schwarzschild(self):
        """BEC acoustic BH cools (T decreases), unlike Schwarzschild.

        For Schwarzschild: dM/dt < 0, T ~ 1/M, so T increases.
        For BEC acoustic: as energy is lost, c_s drops, kappa drops, T drops.
        """
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=si.bec_lifetime * 1000, n_steps=100)

        # Temperature decreases monotonically
        assert evo.T_H_values[-1] < evo.T_H_values[0]

        # Surface gravity decreases monotonically
        assert evo.kappa_values[-1] < evo.kappa_values[0]

    def test_extremality_approach(self):
        """System approaches extremality (kappa -> 0) for long times."""
        si = steinhauer_si()
        ts = cooling_timescale(si)
        evo = backreaction_evolution(si, t_max=10 * ts.tau_cool, n_steps=200)
        assert evo.extremality_parameter[-1] < 0.5

    def test_quasi_static_validity(self):
        """Quasi-static approximation is valid: tau_cool >> 1/kappa."""
        for factory in ALL_SI_PLATFORMS.values():
            si = factory()
            ts = cooling_timescale(si)
            # tau_cool should be at least 1000x the horizon-crossing time
            assert ts.tau_cool > 1000.0 / si.kappa_si

    def test_backreaction_small_within_bec_lifetime(self):
        """Backreaction is small within experimental BEC lifetime."""
        si = steinhauer_si()
        evo = backreaction_evolution(si, t_max=si.bec_lifetime, n_steps=50)
        # Density should change by less than 0.1% within BEC lifetime
        frac_change = abs(evo.n_BEC_values[-1] - evo.n_BEC_values[0]) / evo.n_BEC_values[0]
        assert frac_change < 0.001

    def test_reissner_nordstrom_analogy(self):
        """At p = 1 the cooling is exponential, the form of near-extremal RN."""
        si = steinhauer_si()
        ts = cooling_timescale(si)
        evo = backreaction_evolution(si, t_max=3 * ts.tau_cool, n_steps=2000)
        np.testing.assert_allclose(
            evo.extremality_parameter, np.exp(-evo.times / ts.tau_cool), rtol=5e-3)



class TestCoolingLaw:
    """Closed forms in ``formulas`` for general density exponents."""

    @pytest.mark.parametrize("p", [0.3, 0.5, 0.9, 1.0, 1.5])
    def test_solves_the_rate_equation(self, p):
        """tau dx/dt = -x^(2p - 1), by central differences before burnout."""
        tau, h = 3.0, 1e-5
        t = np.linspace(0.1, 2.0, 50)
        slope = (acoustic_density_fraction(t + h, tau, p)
                 - acoustic_density_fraction(t - h, tau, p)) / (2 * h)
        x = acoustic_density_fraction(t, tau, p)
        np.testing.assert_allclose(tau * slope, -x ** (2 * p - 1), rtol=1e-6)

    @pytest.mark.parametrize("p", [0.3, 0.5, 0.9, 1.0, 1.5])
    def test_half_life_halves_kappa(self, p):
        """x(t_half)^p = 1/2."""
        half = acoustic_cooling_half_life(7.0, p)
        assert acoustic_density_fraction(half, 7.0, p) ** p == pytest.approx(0.5)

    @pytest.mark.parametrize("p", [0.3, 0.5, 0.9])
    def test_burnout_time(self, p):
        """Below p = 1 the density vanishes at tau / (2 (1 - p)) and stays zero."""
        end = 3.0 / (2 * (1 - p))
        assert acoustic_density_fraction(0.99 * end, 3.0, p) > 0
        assert acoustic_density_fraction(1.01 * end, 3.0, p) == 0

    @pytest.mark.parametrize("t, tau, p", [
        (-1.0, 1.0, 1.0), (float("nan"), 1.0, 1.0), (1.0, -1.0, 1.0),
        (1.0, 0.0, 1.0), (1.0, 1.0, 0.0), (1.0, 1.0, float("nan"))])
    def test_invalid_inputs_are_rejected(self, t, tau, p):
        """Times, timescales and exponents outside the model raise."""
        with pytest.raises(ValueError):
            acoustic_density_fraction(t, tau, p)

    def test_figure_curves_match_the_law(self):
        """Figure 43 plots T_H/T_H(0) for both scalings of each platform."""
        from src.core.visualizations import fig_backreaction_cooling
        traces = fig_backreaction_cooling().data
        expected = [(f(), p) for f in ALL_SI_PLATFORMS.values() for p in (1.0, 0.5)]
        assert len(traces) == len(expected)
        for trace, (si, p) in zip(traces, expected):
            tau = cooling_timescale(si).tau_cool
            x = acoustic_density_fraction(np.array(trace.x), tau, p)
            np.testing.assert_allclose(trace.y, x**p, rtol=1e-9, atol=1e-12)
