"""Tests for `src/strong_cp_de/` (Phase 6c Wave 1).

Mirrors `lean/SKEFTHawking/StrongCPTopologicalDE.lean`. Each test maps
to a Lean theorem one-to-one; cross-checks confirm Python ↔ Lean
numerical agreement on the Zhitnitsky DE prediction at PDG Λ_QCD.
"""

import math

import pytest

from src.strong_cp_de import (
    H_BothActiveGivesInconsistency,
    LAMBDA_QCD_GEV,
    NEUTRON_EDM_BOUND,
    RHO_DE_OBSERVED_EV4,
    ThetaVacuum,
    QUARK_MASS_COEFFICIENT,
    coefficient_for_observed_density,
    topological_de_eV4,
    combined_zhitnitsky_qtheory_exceeds_observation,
    zhitnitsky_de_eV4,
    zhitnitsky_within_three_orders_of_observation,
)


# === §1. Theta vacuum + EDM bound ===


def test_theta_vacuum_requires_edm_bound() -> None:
    """θ-vacuum requires |θ| ≤ 1e-9. Mirrors Lean `theta_small`."""
    # Allowed
    ThetaVacuum(theta=0.0)
    ThetaVacuum(theta=NEUTRON_EDM_BOUND)
    ThetaVacuum(theta=-NEUTRON_EDM_BOUND)
    # Rejected
    with pytest.raises(ValueError):
        ThetaVacuum(theta=1.0)
    with pytest.raises(ValueError):
        ThetaVacuum(theta=NEUTRON_EDM_BOUND * 1.1)


def test_cp_symmetric_vacuum_witness() -> None:
    """θ = 0 is the CP-symmetric vacuum.

    Mirrors Lean `cpSymmetricVacuum`.
    """
    cp_sym = ThetaVacuum(theta=0.0)
    assert cp_sym.theta == 0.0


def test_planck_natural_theta_rejected() -> None:
    """θ = 1 (Planck-natural) violates EDM bound by 9 orders.

    Mirrors Lean `theta_planck_natural_violates_edm_bound`.
    """
    with pytest.raises(ValueError):
        ThetaVacuum(theta=1.0)


# === §2. Zhitnitsky DE structural form ===


def test_zhitnitsky_DE_positive() -> None:
    """ρ_DE > 0 for any positive Λ_QCD.

    Mirrors Lean `zhitnitskyDE_positive`.
    """
    assert zhitnitsky_de_eV4(0.001) > 0
    assert zhitnitsky_de_eV4(LAMBDA_QCD_GEV) > 0
    assert zhitnitsky_de_eV4(1.0) > 0


def test_zhitnitsky_DE_at_pdg_lambda_within_3_orders() -> None:
    """The bare scale at Λ_QCD = 0.1 GeV, without the coefficient c_H² 8π/3.

    Mirrors Lean `zhitnitsky_DE_at_lambda_qcd_within_3_orders`.
    """
    assert zhitnitsky_within_three_orders_of_observation()
    # Lean `zhitnitskyDE_ratio_observed`.
    ratio = zhitnitsky_de_eV4(LAMBDA_QCD_GEV) / RHO_DE_OBSERVED_EV4
    assert 260 < ratio < 270


def test_zhitnitsky_DE_far_below_planck() -> None:
    """ρ_predicted ≪ Planck-natural M_P^4 ~ 1e112 eV⁴.

    Mirrors Lean `zhitnitsky_DE_far_below_planck`.
    """
    rho_planck_natural = 1.0e112
    assert zhitnitsky_de_eV4(LAMBDA_QCD_GEV) < rho_planck_natural / 1.0e100


def test_zhitnitsky_DE_pdg_value_concrete() -> None:
    """Concrete numerical: at Λ_QCD = 0.1 GeV, ρ_predicted ≈ 6.71e-9 eV⁴."""
    assert abs(zhitnitsky_de_eV4(0.1) - 6.71e-9) < 1.0e-11


# === §3. Anomaly-matching chain ===


def test_anomaly_matching_chain_witness_at_cp_symmetric() -> None:
    """Witness: CP-symmetric vacuum + PDG Λ_QCD satisfies all 3 pillars.

    Mirrors Lean `IsAnomalyMatchingCompatible_witness`. (Pillars (a) and (b)
    are structural in Python; pillar (c) is a bound on the bare scale.)
    """
    cp_sym = ThetaVacuum(theta=0.0)
    # Pillar (a): structurally always true (Z16 anomaly cancellation upstream)
    # Pillar (b): theta within bound
    assert abs(cp_sym.theta) <= NEUTRON_EDM_BOUND
    # Pillar (c): the bare scale is below 1e-7 eV⁴
    assert zhitnitsky_within_three_orders_of_observation()


# === §4. Correctness-push: both-active inconsistency ===


def test_both_active_inconsistency_witness() -> None:
    """Combined Zhitnitsky + ANY positive q-theory contribution strictly
    exceeds Zhitnitsky alone at PDG Λ_QCD.

    Mirrors Lean `combined_zhitnitsky_qtheory_exceeds_observation`.
    Threshold tightened so that q-theory positivity is load-bearing.
    """
    # Any positive q-theory addition pushes combined above Zhitnitsky alone
    assert combined_zhitnitsky_qtheory_exceeds_observation(rho_qtheory=1.0e-12)
    assert combined_zhitnitsky_qtheory_exceeds_observation(rho_qtheory=1.0e-10)


def test_both_active_combined_far_exceeds_observation() -> None:
    """The bare scale alone is more than 200 times the observed density."""
    rho_zhit = zhitnitsky_de_eV4(LAMBDA_QCD_GEV)
    ratio = rho_zhit / RHO_DE_OBSERVED_EV4
    assert ratio > 200
    assert ratio < 300


def test_both_active_holds_predicate() -> None:
    """Tracked predicate `H_BothActiveGivesInconsistency` returns True iff
    combined ρ strictly exceeds Zhitnitsky alone at PDG Λ_QCD.

    Critically: Zhitnitsky alone (with ZERO q-theory) does NOT satisfy
    the predicate — q-theory positivity is load-bearing.
    """
    rho_zhit_alone = zhitnitsky_de_eV4(LAMBDA_QCD_GEV)
    # Combined STRICTLY ABOVE Zhitnitsky alone: holds.
    h_above = H_BothActiveGivesInconsistency(
        rho_de_combined=rho_zhit_alone + 1.0e-12
    )
    assert h_above.holds
    # Zhitnitsky alone (no q-theory addition): does NOT hold.
    h_at = H_BothActiveGivesInconsistency(rho_de_combined=rho_zhit_alone)
    assert not h_at.holds
    # Below Zhitnitsky alone: does NOT hold.
    h_below = H_BothActiveGivesInconsistency(rho_de_combined=1.0e-12)
    assert not h_below.holds


def test_negative_qtheory_rejected() -> None:
    """Anti-pattern: q-theory contribution must be physically positive."""
    with pytest.raises(ValueError):
        combined_zhitnitsky_qtheory_exceeds_observation(rho_qtheory=-1.0)


# === Anti-pattern audit ===


def test_observed_density_follows_from_planck_2018() -> None:
    from scripts.paper_tables.sources import de_sitter_vacuum_scales
    assert RHO_DE_OBSERVED_EV4 == pytest.approx(
        de_sitter_vacuum_scales()['vacuum_scale'] ** 4, rel=2e-3)


# === The full estimate, with its coefficient ===


def test_full_estimate_is_the_bare_scale_times_its_prefactor() -> None:
    """The bare scale rounds 1/M_P², so the two agree to a part in a thousand."""
    assert topological_de_eV4(1.0) == pytest.approx(
        8 * math.pi / 3 * zhitnitsky_de_eV4(LAMBDA_QCD_GEV), rel=2e-3)


def test_full_estimate_reproduces_the_published_value() -> None:
    """The estimate of arXiv:2506.14182 is (3.4 meV)^4 for the quark-mass coefficient."""
    assert topological_de_eV4(QUARK_MASS_COEFFICIENT) ** 0.25 == pytest.approx(3.4e-3, abs=0.05e-3)


def test_lean_bounds_on_the_full_estimate() -> None:
    """Mirrors `topologicalDE_at_quark_mass_suppression` and `coefficient_of_observed`."""
    assert 5 < topological_de_eV4(QUARK_MASS_COEFFICIENT) / RHO_DE_OBSERVED_EV4 < 6
    c_h = coefficient_for_observed_density()
    assert 0.021 < c_h < 0.022
    assert topological_de_eV4(c_h) == pytest.approx(RHO_DE_OBSERVED_EV4)
