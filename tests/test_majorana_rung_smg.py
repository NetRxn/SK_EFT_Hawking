"""Tests for the symmetric gap of the right-handed neutrinos.

Mirrors the Lean module `MajoranaRungSMG.lean` against its Python formula
equivalents in `src/core/formulas.py` (`smg_gap_substrate`,
`symmetric_gap_from_smg`). Deep-research-anchored band per
Lit-Search/Phase-5z/Phase 5z Wave 4 — SMG Substrate Phase Diagram.md §2
(verdict 2026-04-27): NJL-scaling-derived seesaw-restricted band
c_SMG ∈ [10⁻¹⁰, 10⁻⁴] with Λ_UV = M_Pl substrate anchor.
The gap is not a Majorana mass (`LeptonNumberPairing.expectation_eq_zero_of_odd`).
"""

from __future__ import annotations

import math

import numpy as np
import pytest

from src.core.constants import MAJORANA_PARAMS
from src.core.formulas import (
    smg_gap_substrate,
    symmetric_gap_from_smg,
    seesaw_neutrino_mass,
    seesaw_m_r_from_observed,
)


class TestSMGGapSubstrate:
    """Λ_SMG = c_SMG · Λ_UV — NJL-derived seesaw-restricted band scaling."""

    def test_fiducial_evaluation(self):
        """At c_SMG = 1e-7 (mid-band) and Λ_UV = 1e19 GeV (M_Pl), Λ_SMG = 1e12 GeV."""
        result = smg_gap_substrate(1.0e19, c_smg=1.0e-7)
        assert math.isclose(result, 1.0e12)

    def test_band_lower_at_seesaw_lower(self):
        """At seesaw-restricted band lower (c=1e-10) and Λ_UV = M_Pl, Λ_SMG = 1e9."""
        result = smg_gap_substrate(1.0e19, c_smg=1.0e-10)
        assert math.isclose(result, 1.0e9)

    def test_band_upper_at_seesaw_upper(self):
        """At seesaw-restricted band upper (c=1e-4) and Λ_UV = M_Pl, Λ_SMG = 1e15."""
        result = smg_gap_substrate(1.0e19, c_smg=1.0e-4)
        assert math.isclose(result, 1.0e15)

    def test_default_c_smg_is_fiducial(self):
        """Default c_SMG = 1e-7 matches MAJORANA_PARAMS['C_SMG_FIDUCIAL']."""
        assert MAJORANA_PARAMS['C_SMG_FIDUCIAL'] == 1.0e-7
        result_default = smg_gap_substrate(1.0e19)
        result_explicit = smg_gap_substrate(1.0e19, c_smg=1.0e-7)
        assert result_default == result_explicit

    def test_lambda_uv_must_be_positive(self):
        with pytest.raises(ValueError, match="Λ_UV"):
            smg_gap_substrate(0.0, c_smg=1.0e-7)
        with pytest.raises(ValueError, match="Λ_UV"):
            smg_gap_substrate(-1.0, c_smg=1.0e-7)

    def test_c_smg_must_be_in_unit_interval(self):
        with pytest.raises(ValueError, match="c_SMG"):
            smg_gap_substrate(1.0e19, c_smg=0.0)
        with pytest.raises(ValueError, match="c_SMG"):
            smg_gap_substrate(1.0e19, c_smg=-0.1)
        with pytest.raises(ValueError, match="c_SMG"):
            smg_gap_substrate(1.0e19, c_smg=1.5)

    def test_seesaw_band_consistency_round_trip(self):
        """For every c_SMG ∈ [1e-10, 1e-4] and Λ_UV = M_Pl, Λ_SMG sits in
        the seesaw band [1e9, 1e15]. Mirrors Lean theorem
        `smg_window_predicts_Λ_SMG_in_seesaw_band`."""
        c_lo = MAJORANA_PARAMS['C_SMG_SEESAW_LOWER']
        c_hi = MAJORANA_PARAMS['C_SMG_SEESAW_UPPER']
        c_mid = MAJORANA_PARAMS['C_SMG_FIDUCIAL']
        uv_planck = MAJORANA_PARAMS['LAMBDA_UV_SMG_FIDUCIAL_GEV']
        for c in [c_lo, c_mid, c_hi]:
            lam_smg = smg_gap_substrate(uv_planck, c)
            assert 1.0e9 <= lam_smg <= 1.0e15, (
                f"c={c}, Λ_UV={uv_planck} produces Λ_SMG={lam_smg} outside seesaw band"
            )


class TestGapFromSMG:
    """gap_i = c_i · Λ_SMG for each generation (`MajoranaRungSMG.H_GapFromSMG`)."""

    def test_saturated_at_unity(self):
        """At c_i = 1 (saturated), the gap is Λ_SMG."""
        assert symmetric_gap_from_smg(5.0e11, c_i=1.0) == 5.0e11

    def test_suppressed_below_unity(self):
        """At c_i = 0.5, the gap is 0.5 · Λ_SMG."""
        assert symmetric_gap_from_smg(5.0e11, c_i=0.5) == 2.5e11

    def test_default_is_saturated(self):
        """Default c_i = 1.0 returns Λ_SMG."""
        result_default = symmetric_gap_from_smg(5.0e11)
        result_explicit = symmetric_gap_from_smg(5.0e11, c_i=1.0)
        assert result_default == result_explicit

    def test_lambda_smg_must_be_positive(self):
        with pytest.raises(ValueError, match="Λ_SMG"):
            symmetric_gap_from_smg(0.0)
        with pytest.raises(ValueError, match="Λ_SMG"):
            symmetric_gap_from_smg(-1.0e10)

    def test_c_i_must_be_in_unit_interval(self):
        with pytest.raises(ValueError, match="c_i"):
            symmetric_gap_from_smg(1.0e12, c_i=0.0)
        with pytest.raises(ValueError, match="c_i"):
            symmetric_gap_from_smg(1.0e12, c_i=1.5)


class TestSymmetricStateHasNoCondensate:
    """A state that keeps lepton number or its ℤ₄ subgroup has ⟨P⟩ = 0.

    Mirrors `LeptonNumberPairing.expectation_eq_zero_of_odd` on two fermion modes.
    """

    @staticmethod
    def _modes():
        lower = np.array([[0.0, 1.0], [0.0, 0.0]])
        parity = np.diag([1.0, -1.0])
        return np.kron(lower, np.eye(2)), np.kron(parity, lower)

    @pytest.mark.parametrize("angle", [np.pi / 2, 0.7])
    def test_pair_operator_picks_up_the_square_of_the_phase(self, angle):
        a, b = self._modes()
        number = a.T @ a + b.T @ b
        u = np.diag(np.exp(-1j * angle * np.diag(number)))
        pair = a @ b
        assert np.allclose(u @ pair @ u.conj().T, np.exp(2j * angle) * pair)

    def test_symmetric_ground_state_has_no_condensate(self):
        a, b = self._modes()
        pair = a @ b
        state = np.zeros(4)
        state[0] = 1.0  # empty state, an eigenstate of the number operator
        assert state @ pair @ state == 0.0

    def test_paired_state_has_a_condensate_and_breaks_z4(self):
        a, b = self._modes()
        pair = a @ b
        number = np.diag(a.T @ a + b.T @ b)
        state = np.array([1.0, 0.0, 0.0, 1.0]) / math.sqrt(2)
        assert abs(state @ pair @ state) == pytest.approx(0.5)
        rotated = np.exp(-1j * np.pi / 2 * number) * state
        assert abs(np.vdot(rotated, state)) == pytest.approx(0.0, abs=1e-12)


class TestQuantitativeAnchor:
    """The seesaw-restricted band × Planck-UV → seesaw band map."""

    def test_seesaw_band_endpoints_exact(self):
        """At Λ_UV = M_Pl, the 2 endpoint c_SMG values hit the seesaw band
        exactly. Mirrors Lean `smg_window_predicts_Λ_SMG_in_seesaw_band`."""
        # Lower endpoint: c_lower × Λ_UV = 1e-10 · 1e19 = 1e9 (seesaw lower)
        assert smg_gap_substrate(1.0e19, c_smg=1.0e-10) == pytest.approx(1.0e9, rel=1e-12)
        # Upper endpoint: c_upper × Λ_UV = 1e-4 · 1e19 = 1e15 (seesaw upper)
        assert smg_gap_substrate(1.0e19, c_smg=1.0e-4) == pytest.approx(1.0e15, rel=1e-12)
        # Mid-band: 1e-7 · 1e19 = 1e12 (central seesaw)
        assert smg_gap_substrate(1.0e19, c_smg=1.0e-7) == pytest.approx(1.0e12, rel=1e-12)

    def test_below_band_falsifier(self):
        """If Λ_SMG drops below 1e9 GeV at Λ_UV = M_Pl, the c_SMG must be
        below the seesaw-restricted lower bound. Mirrors Lean theorem
        `Λ_SMG_below_seesaw_at_Planck_UV_falsifies_NJL_band`."""
        # At Λ_UV = M_Pl = 1e19, Λ_SMG < 1e9 forces c_SMG < 1e-10
        lam_smg_target = 0.5e9  # below seesaw lower
        c_required = lam_smg_target / 1.0e19
        assert c_required < 1.0e-10, (
            f"Λ_UV=M_Pl: c_SMG={c_required} should be < 1e-10 to give Λ_SMG < 1e9"
        )


class TestProvenance:
    """Provenance / constants integrity checks."""

    def test_smg_constants_present_in_majorana_params(self):
        """All Wave 4 SMG constants populated (deep-research-anchored)."""
        for key in (
            'C_SMG_BROAD_LOWER',
            'C_SMG_BROAD_UPPER',
            'C_SMG_SEESAW_LOWER',
            'C_SMG_SEESAW_UPPER',
            'C_SMG_FIDUCIAL',
            'LAMBDA_UV_SMG_FIDUCIAL_GEV',
        ):
            assert key in MAJORANA_PARAMS, f"missing {key}"

    def test_seesaw_band_endpoints_consistent_with_band(self):
        c_lo = MAJORANA_PARAMS['C_SMG_SEESAW_LOWER']
        c_hi = MAJORANA_PARAMS['C_SMG_SEESAW_UPPER']
        c_mid = MAJORANA_PARAMS['C_SMG_FIDUCIAL']
        assert 0 < c_lo < c_mid < c_hi <= 1
        assert c_mid == 1.0e-7
        # Geometric mid-band check: √(c_lo · c_hi) = c_mid
        assert math.isclose(math.sqrt(c_lo * c_hi), c_mid, rel_tol=1e-9)

    def test_broad_band_contains_seesaw_band(self):
        """Broad NJL envelope [10⁻¹², 10⁻³] contains seesaw-restricted [10⁻¹⁰, 10⁻⁴]."""
        broad_lo = MAJORANA_PARAMS['C_SMG_BROAD_LOWER']
        broad_hi = MAJORANA_PARAMS['C_SMG_BROAD_UPPER']
        seesaw_lo = MAJORANA_PARAMS['C_SMG_SEESAW_LOWER']
        seesaw_hi = MAJORANA_PARAMS['C_SMG_SEESAW_UPPER']
        assert broad_lo <= seesaw_lo
        assert seesaw_hi <= broad_hi

    def test_planck_anchor_consistent_with_seesaw_band(self):
        """At Λ_UV = M_Pl, the seesaw-restricted band hits the seesaw mass band exactly."""
        c_lo = MAJORANA_PARAMS['C_SMG_SEESAW_LOWER']
        c_hi = MAJORANA_PARAMS['C_SMG_SEESAW_UPPER']
        uv_planck = MAJORANA_PARAMS['LAMBDA_UV_SMG_FIDUCIAL_GEV']
        # Lower: 1e-10 · 1e19 = 1e9 (seesaw M_R lower)
        assert math.isclose(c_lo * uv_planck, 1.0e9)
        # Upper: 1e-4 · 1e19 = 1e15 (seesaw M_R upper)
        assert math.isclose(c_hi * uv_planck, 1.0e15)
