"""Phase 6e Wave 1: tests for the Seeley-DeWitt heat-kernel expansion.

Mirrors ``lean/SKEFTHawking/HeatKernelExpansion.lean``. Validates:
- closed-form a_0 / a_2 / a_4 coefficients (Christensen-Duff)
- Decision Gate E.2: a_2 calibration to Phase 6a.1 G_N_sakharov (exact
  at α_ADW = 1/2 for one numerical count; a Dirac field is two
  two-component fields)
- positivity / sign structure
- linearity in N_f
- Gauss-Bonnet local-algebra identity
"""

from __future__ import annotations

import math

import pytest

from src.core.constants import GRAV_PARAMS, HEAT_KERNEL_PARAMS
from src.core.formulas import (
    G_N_from_seeley_dewitt,
    gauss_bonnet_density,
    heat_kernel_a2_matches_GN_sakharov,
    seeley_dewitt_a0,
    seeley_dewitt_a2_R_coefficient,
    seeley_dewitt_a4_basis,
)
from src.heat_kernel import (
    SeeleyDeWittCoefficients,
    a2_calibration_passes,
    a2_calibration_relative_error,
    a4_basis,
    gauss_bonnet_combination,
    higher_curvature_dirac_signs,
    seeley_dewitt_coefficients,
)
from src.heat_kernel.a4_computation import coefficient_overall_factor
from src.heat_kernel.a2_computation import G_N_linearized_at_alpha, planck_anchor_match


FOUR_PI_SQ = (4.0 * math.pi) ** 2



def _approx(expected, rel=None, abs=None, **kw):
    """``pytest.approx`` with no absolute tolerance for a nonzero scalar.

    The default absolute tolerance is 1e-12, which makes any two values of
    order 1e-30 compare equal; the Newton constants here are that small.
    """
    if abs is None and isinstance(expected, (int, float)) and expected != 0:
        abs = 0.0
        if rel is None:
            rel = 1e-9
    return pytest.approx(expected, rel=rel, abs=abs, **kw)


# ════════════════════════════════════════════════════════════════════
# §1: Leading coefficient a_0
# ════════════════════════════════════════════════════════════════════


class TestA0:
    def test_a0_closed_form(self):
        """Lean: a0_dirac (definition)."""
        for N_f in [1.0, 4.0, 15.0, 45.0]:
            assert seeley_dewitt_a0(N_f) == _approx(
                4 * N_f / FOUR_PI_SQ
            )

    def test_a0_pos(self):
        """Lean: a0_dirac_pos."""
        for N_f in [0.1, 1.0, 15.0, 1000.0]:
            assert seeley_dewitt_a0(N_f) > 0

    def test_a0_linear(self):
        """Lean: a0_dirac_linear."""
        a0_3 = seeley_dewitt_a0(3.0)
        a0_15 = seeley_dewitt_a0(15.0)
        # 15 = 5 * 3
        assert a0_15 == _approx(5.0 * a0_3)

    def test_a0_at_unit_species(self):
        """a_0(1) = 4/(4π)² = 1/(4π²)."""
        assert seeley_dewitt_a0(1.0) == _approx(1.0 / (4.0 * math.pi**2))


# ════════════════════════════════════════════════════════════════════
# §2: Einstein-Hilbert coefficient a_2
# ════════════════════════════════════════════════════════════════════


class TestA2:
    def test_a2_closed_form(self):
        """Lean: a2_R_coefficient (definition)."""
        for N_f in [1.0, 15.0, 45.0]:
            # Vassilevich Eq. (4.27) with tr_V 𝟙 = 4 N_f, E = -R/4:
            # (1/6)(4 N_f)(-1/2) = -N_f/3.  (Was -N_f/12 — the untraced
            # value — before the 2026-08-15 correction.)
            assert seeley_dewitt_a2_R_coefficient(N_f) == _approx(
                -N_f / (3.0 * FOUR_PI_SQ)
            )

    def test_a2_negative(self):
        """Lean: a2_R_coefficient_neg."""
        for N_f in [0.5, 15.0, 100.0]:
            assert seeley_dewitt_a2_R_coefficient(N_f) < 0

    def test_a2_zero_iff_no_species(self):
        """Lean: a2_R_coefficient_eq_zero_iff."""
        assert seeley_dewitt_a2_R_coefficient(0.0) == 0.0
        assert seeley_dewitt_a2_R_coefficient(1e-6) != 0.0


# ════════════════════════════════════════════════════════════════════
# §3: Decision Gate E.2 — calibration to G_N_sakharov
# ════════════════════════════════════════════════════════════════════


class TestG_N_Calibration:
    def test_G_N_closed_form(self):
        """Lean: G_N_from_a2 (definition)."""
        Lambda, N_f = 1e16, 15
        assert G_N_from_seeley_dewitt(Lambda, N_f) == _approx(
            6 * math.pi / (N_f * Lambda**2)
        )

    def test_calibration_exact_at_alpha_half(self):
        """Lean: G_N_from_a2_eq_half_G_N_sakharov.

        At α_ADW = 1/2 the Dirac value matches the two-component form
        evaluated at the same count exactly: 6π/(N_f Λ²) against
        (1/2)·12π/(N_f Λ²).
        """
        for Lambda in [1e10, 1e16, 1e19]:
            for N_f in [1, 15, 45]:
                assert a2_calibration_relative_error(Lambda, N_f, 0.5) == 0.0
                assert a2_calibration_passes(Lambda, N_f, 0.5)

    def test_calibration_not_exact_at_alpha_one(self):
        """At α_ADW = 1 with the Dirac count the mismatch is a factor of two.

        Ratchet against dropping the one half of the squared operator or
        the spinor trace: rel err = |6π − 12π| / 12π = 1/2 exactly, which
        distinguishes 6π from both 3π (3/4) and 12π (0).
        """
        for Lambda in [1e10, 1e16]:
            for N_f in [1, 15]:
                assert a2_calibration_relative_error(
                    Lambda, N_f, 1.0) == _approx(0.5, rel=1e-12)

    def test_calibration_fails_at_alpha_far_from_half(self):
        """Lean: a2_matches_GNemerg_iff_alpha_ADW_half (→ direction).

        At α_ADW well outside the band around 1/2, the heat-kernel
        calibration disagrees with the linearized form.
        """
        # alpha = 5 → rel err = |0.5 - 5|/5 = 0.9 > 0.5
        assert not a2_calibration_passes(1e16, 15, 5.0)
        # alpha = 0.05 → rel err = |0.5 - 0.05|/0.05 = 9.0 > 0.5
        assert not a2_calibration_passes(1e16, 15, 0.05)

    def test_calibration_boundary_at_tolerance(self):
        """At α_ADW = 1, rel err = 0.5 exactly = tolerance (≤ → True)."""
        rel_err = a2_calibration_relative_error(1e16, 15, 1.0)
        assert rel_err == _approx(0.5, rel=1e-12)
        assert a2_calibration_passes(1e16, 15, 1.0)

    def test_explicit_tolerance_override(self):
        """Tighten tolerance to reject α = 0.75 (rel err = 1/3)."""
        # default tol 0.5 → 0.75 passes
        assert a2_calibration_passes(1e16, 15, 0.75)
        # tighter tol 0.1 → fails
        assert not a2_calibration_passes(1e16, 15, 0.75, tolerance=0.1)


# ════════════════════════════════════════════════════════════════════
# §4: SeeleyDeWittCoefficients dataclass
# ════════════════════════════════════════════════════════════════════


class TestSDCoefficientsBundle:
    def test_dataclass_fields(self):
        sd = seeley_dewitt_coefficients(15)
        assert isinstance(sd, SeeleyDeWittCoefficients)
        assert sd.N_f == 15.0
        assert sd.a0 == seeley_dewitt_a0(15)
        assert sd.a2_R_coef == seeley_dewitt_a2_R_coefficient(15)

    def test_rejects_nonpositive_N_f(self):
        with pytest.raises(ValueError):
            seeley_dewitt_coefficients(0)
        with pytest.raises(ValueError):
            seeley_dewitt_coefficients(-1)

    def test_asdict_roundtrip(self):
        sd = seeley_dewitt_coefficients(45)
        d = sd.asdict()
        assert set(d.keys()) == {
            "N_f", "a0", "a2_R_coef", "a4_R_sq", "a4_Ricci_sq", "a4_Riemann_sq"
        }


# ════════════════════════════════════════════════════════════════════
# §5: a_4 higher-curvature basis
# ════════════════════════════════════════════════════════════════════


class TestA4Basis:
    def test_a4_keys(self):
        """Lean: a4_R_sq_coef, a4_Ricci_sq_coef, a4_Riemann_sq_coef."""
        a4 = a4_basis(15)
        assert set(a4.keys()) == {"R_sq", "Ricci_sq", "Riemann_sq"}

    def test_a4_signs(self):
        """Lean: a4_R_sq_coef_pos, a4_Ricci_sq_coef_neg,
        a4_Riemann_sq_coef_neg.

        The R² and Ricci² signs flipped on 2026-08-15: the published
        Dirac triple is (+30, -48, -42)/(12·180), not (-5, +7, -12).
        """
        signs = higher_curvature_dirac_signs(15)
        assert signs["R_sq"] == "pos"
        assert signs["Ricci_sq"] == "neg"
        assert signs["Riemann_sq"] == "neg"

    def test_a4_signs_invariant_in_N_f(self):
        """Signs do not depend on the species count (only the magnitude)."""
        for N_f in [0.5, 15.0, 1000.0]:
            signs = higher_curvature_dirac_signs(N_f)
            assert signs == {"R_sq": "pos", "Ricci_sq": "neg", "Riemann_sq": "neg"}

    def test_a4_rejects_nonpositive_N_f(self):
        with pytest.raises(ValueError):
            higher_curvature_dirac_signs(0)

    def test_a4_riemann_canonical_value(self):
        """a_4 Riemann² coefficient = -42/(12·180) · N_f / (4π)²."""
        for N_f in [1.0, 15.0]:
            expected = N_f * (-42.0 / (12.0 * 180.0)) / FOUR_PI_SQ
            assert seeley_dewitt_a4_basis(N_f)["Riemann_sq"] == _approx(expected)

    def test_a4_reproduces_dirac_weyl_anomaly_coefficients(self):
        """Lean: HigherCurvatureStructure.a4_density_eq_dirac_weyl_anomaly_form.

        The published-value anchor.  Decomposing the a_4 triple in the
        Weyl basis (W² = Riem² − 2Ric² + R²/3, E₄ = Riem² − 4Ric² + R²)
        must return the textbook four-component-Dirac conformal-anomaly
        coefficients c = 1/20 and a = 11/360 — and, because a massless
        Dirac field is conformal, NO independent R² term.

        This is the check the pre-correction triple fails: it decomposes
        to c' = 18/... inconsistently and leaves a non-zero R² residue.
        """
        for N_f in [1.0, 15.0, 27.0]:
            d = seeley_dewitt_a4_basis(N_f)
            k = FOUR_PI_SQ / N_f
            cR, cRic, cRiem = (d["R_sq"] * k, d["Ricci_sq"] * k,
                               d["Riemann_sq"] * k)
            # Solve a_4 = A·R² + B·W² + C·E₄ from the Riem² and Ric² rows.
            C = (cRic + 2.0 * cRiem) / (-2.0)   # from -2B - 4C = cRic, B+C = cRiem
            B = cRiem - C
            A = cR - B / 3.0 - C
            assert math.isclose(A, 0.0, abs_tol=1e-15)
            assert math.isclose(B, -1.0 / 20.0, rel_tol=1e-12)
            assert math.isclose(C, 11.0 / 360.0, rel_tol=1e-12)


# ════════════════════════════════════════════════════════════════════
# §6: Gauss-Bonnet local-algebra identity
# ════════════════════════════════════════════════════════════════════


class TestGaussBonnet:
    def test_gauss_bonnet_density_unit(self):
        """𝒢 = R² − 4 R_μν² + R_μνρσ²; density at (1,1,1) = -2."""
        assert gauss_bonnet_density(1.0, 1.0, 1.0) == -2.0

    def test_gauss_bonnet_dirac_a4_combination(self):
        """Lean: a4_gauss_bonnet_combination.

        c_R² − 4 c_Ricci² + c_Riem²
            = N_f · (+180/(12·180)) / (4π)²
            = +N_f / (12 (4π)²)
        """
        for N_f in [1.0, 15.0, 45.0]:
            gb = gauss_bonnet_combination(N_f)
            expected = N_f * (180.0 / (12.0 * 180.0)) / FOUR_PI_SQ
            assert gb == _approx(expected, rel=1e-12)

    def test_gauss_bonnet_simplified_form(self):
        """The combination = +N_f / (12 (4π)²)."""
        for N_f in [1.0, 15.0]:
            gb = gauss_bonnet_combination(N_f)
            simplified = N_f / (12.0 * FOUR_PI_SQ)
            assert gb == _approx(simplified, rel=1e-12)


# ════════════════════════════════════════════════════════════════════
# §7: Quantitative anchors / Lean norm_num parity
# ════════════════════════════════════════════════════════════════════


class TestQuantitativeAnchors:
    def test_GUT_anchor_value(self):
        """Lean: G_N_from_a2_at_GUT_inverse."""
        # G_N(GUT, 15) = 6π/(15·10³²) for a nominal count of 15 Dirac fields
        Lambda, N_f = 1e16, 15
        assert G_N_from_seeley_dewitt(Lambda, N_f) == _approx(
            6.0 * math.pi / (N_f * Lambda**2), rel=1e-12
        )
        assert 1.0 / G_N_from_seeley_dewitt(Lambda, N_f) == _approx(
            15.0 * Lambda**2 / (6.0 * math.pi), rel=1e-12
        )

    def test_GUT_inverse_below_planck_squared(self):
        """Lean: G_N_from_a2_inverse_at_GUT_below_planck_squared.

        1/G_N(GUT, 15) = 15·10³²/(6π) ≈ 7.96e31.
        Should be (much) smaller than 10³⁸ = M_Pl_anchor².
        """
        Lambda, N_f = 1e16, 15
        inv_G = 1.0 / G_N_from_seeley_dewitt(Lambda, N_f)
        assert inv_G < (1e19) ** 2

    def test_planck_anchor_match_dict(self):
        """Anchor introspection produces the expected fields."""
        anchor = planck_anchor_match()
        assert "Lambda_UV_GeV" in anchor
        assert "G_N_heat_kernel_GeV_m2" in anchor
        assert anchor["G_N_heat_kernel_GeV_m2"] > 0
        # At Planck Λ + 3-gen N_f, the heat-kernel G_N is within order of
        # magnitude of CODATA G_N (sanity).
        assert anchor["rel_diff"] < 5.0  # generous OOM band


# ════════════════════════════════════════════════════════════════════
# §8: Constants / provenance consistency
# ════════════════════════════════════════════════════════════════════


class TestConstantsConsistency:
    def test_dirac_trace_dim_is_four(self):
        """tr 𝟙_4 = 4 in 4D Dirac-spinor representation."""
        assert HEAT_KERNEL_PARAMS["DIRAC_TRACE_DIM"] == 4

    def test_a0_rational_is_four(self):
        assert HEAT_KERNEL_PARAMS["A0_DIRAC_RATIONAL"] == 4.0

    def test_a2_R_coef_is_neg_one_third(self):
        """Traced Vassilevich Eq. (4.27) value; was -1/12 (untraced)."""
        assert HEAT_KERNEL_PARAMS["A2_DIRAC_R_COEF"] == _approx(-1.0 / 3.0)

    def test_a2_carries_the_same_fibre_trace_as_a0(self):
        """Lean: a2_R_coefficient_eq_gilkey_trace.

        The defect this replaced: a_0 took tr_V 𝟙 = 4 N_f and a_2 did
        not.  Assert the Gilkey/Vassilevich assembly relating them,
        (1/6)(6·E_R + 1)·a_0 with E_R = -1/4, rather than either value
        alone — so the pair cannot drift apart again.
        """
        for N_f in [1.0, 15.0, 27.0]:
            assert seeley_dewitt_a2_R_coefficient(N_f) == _approx(
                (1.0 / 6.0) * (6.0 * (-0.25) + 1.0) * seeley_dewitt_a0(N_f),
                rel=1e-12,
            )

    def test_four_pi_sq_consistency(self):
        assert HEAT_KERNEL_PARAMS["FOUR_PI_SQ"] == _approx(FOUR_PI_SQ)

    def test_eh_prefactor_consistency(self):
        """6 · (4π)² appears in `1/(16π G_N) = N_f Λ² / (6 (4π)²)` for
        N_f Dirac fields: the traced a_2 with the one half of the squared
        Dirac operator."""
        assert HEAT_KERNEL_PARAMS["EH_PREFACTOR_SIX_FOUR_PI_SQ"] == _approx(
            6.0 * FOUR_PI_SQ
        )
        assert (
            HEAT_KERNEL_PARAMS["EH_PREFACTOR_TWELVE_FOUR_PI_SQ"]
            == HEAT_KERNEL_PARAMS["EH_PREFACTOR_SIX_FOUR_PI_SQ"]
        )

    def test_dirac_value_is_two_component_form_at_twice_the_count(self):
        """N Dirac fields induce the constant of 2N two-component fields.
        Fails for a 3π or a 12π Dirac value."""
        from src.core.formulas import G_N_sakharov
        for Lambda, N in [(1e16, 15.0), (1e19, 24.0), (3.0, 1.0)]:
            assert G_N_from_seeley_dewitt(Lambda, N) == _approx(
                G_N_sakharov(Lambda, 2.0 * N), rel=1e-14
            )
            assert G_N_from_seeley_dewitt(Lambda, N) == _approx(
                0.5 * G_N_sakharov(Lambda, N), rel=1e-14
            )

    def test_matching_condition_fixes_the_constant(self):
        """1/(16π G) = −½ Λ² a_2ᴿ, the condition proved in Lean as
        inv_G_N_from_a2_eq_half_cutoff_sq_a2."""
        import math
        for Lambda, N in [(1e16, 15.0), (2.0, 3.0)]:
            lhs = 1.0 / (16.0 * math.pi * G_N_from_seeley_dewitt(Lambda, N))
            rhs = -0.5 * Lambda ** 2 * seeley_dewitt_a2_R_coefficient(N)
            assert lhs == _approx(rhs, rel=1e-13)

    def test_factor_two_count_error_is_detectable(self):
        """The default ±50% band admits α_ADW = 1 at its edge, so it cannot
        see a factor-two count error; a tighter band does."""
        assert not a2_calibration_passes(1e16, 15, 1.0, tolerance=0.4)
        assert a2_calibration_passes(1e16, 15, 0.5, tolerance=1e-12)

    def test_match_tolerance_consistent_with_GRAV(self):
        """The HK calibration band should reuse the GRAV_PARAMS band."""
        assert (
            HEAT_KERNEL_PARAMS["A2_GN_MATCH_TOLERANCE"]
            == GRAV_PARAMS["G_N_MATCH_TOLERANCE"]
        )

    def test_gauss_bonnet_signature(self):
        """Gauss-Bonnet weights (1, -4, 1) on (R², Ricci², Riem²)."""
        assert HEAT_KERNEL_PARAMS["GAUSS_BONNET_R_SQ"] == 1.0
        assert HEAT_KERNEL_PARAMS["GAUSS_BONNET_RICCI_SQ"] == -4.0
        assert HEAT_KERNEL_PARAMS["GAUSS_BONNET_RIEMANN_SQ"] == 1.0

    def test_four_pi_sq_inv_helper(self):
        """coefficient_overall_factor = 1/(4π)²."""
        assert coefficient_overall_factor() == _approx(1.0 / FOUR_PI_SQ)


# ════════════════════════════════════════════════════════════════════
# §9: Linearized side parity
# ════════════════════════════════════════════════════════════════════


class TestLinearizedSideParity:
    def test_G_N_linearized_matches_heat_kernel_at_half_alpha(self):
        """At one numerical count the two-component form matches the Dirac
        heat-kernel value at α = 1/2, and is twice it at α = 1."""
        Lambda, N_f = 1e16, 15
        hk = G_N_from_seeley_dewitt(Lambda, N_f)
        assert G_N_linearized_at_alpha(Lambda, N_f, 0.5) == _approx(hk, rel=1e-12)
        assert G_N_linearized_at_alpha(Lambda, N_f, 1.0) == _approx(2.0 * hk, rel=1e-12)
        assert G_N_linearized_at_alpha(Lambda, 2 * N_f, 1.0) == _approx(hk, rel=1e-12)

    def test_G_N_linearized_scales_with_alpha(self):
        """G_N_emerg = α · G_N_sakharov; linear in α."""
        Lambda, N_f = 1e16, 15
        base = G_N_linearized_at_alpha(Lambda, N_f, 1.0)
        assert G_N_linearized_at_alpha(Lambda, N_f, 2.5) == _approx(2.5 * base)
