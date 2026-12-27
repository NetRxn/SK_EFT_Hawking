"""Tests for Rokhlin bridge: "16 convergence" and with/without ν_R constraints.

Lean module: RokhlinBridge.lean (14 theorems, 0 axioms, 0 sorry)
"""

import pytest
from src.core.formulas import (
    rokhlin_sixteen_convergence,
    generation_constraints_with_without_nu_R,
)
from src.core.constants import SM_FERMION_DATA


class TestSixteenConvergence:
    """Test the four independent appearances of 16."""

    def test_all_sixteen(self):
        """All four contexts give 16."""
        info = rokhlin_sixteen_convergence()
        assert info['sm_weyl'] == 16
        assert info['z16_bordism'] == 16
        assert info['rokhlin_signature'] == 16
        assert info['kitaev_16fold'] == 16
        assert info['all_equal'] is True

    def test_bott_decomposition(self):
        """16 = 8 × 2 (Bott period × Pfaffian)."""
        info = rokhlin_sixteen_convergence()
        assert info['bott_decomposition']['period'] == 8
        assert info['bott_decomposition']['pfaffian'] == 2
        assert info['bott_decomposition']['product'] == 16

    def test_sm_weyl_matches_fermion_data(self):
        """SM Weyl count from constants matches the "16"."""
        total = sum(f['components'] for f in SM_FERMION_DATA.values())
        assert total == rokhlin_sixteen_convergence()['sm_weyl']


class TestWithWithoutNuR:
    """Test generation constraints with and without right-handed neutrinos."""

    def test_n3_with_nu_R(self):
        """N_f=3 with ν_R: passes both constraints."""
        r = generation_constraints_with_without_nu_R(3)
        assert r['with_nu_R']['all_ok'] is True

    def test_n3_without_nu_R(self):
        """N_f=3 without ν_R: fails Z₁₆ (3 is not divisible by 16)."""
        r = generation_constraints_with_without_nu_R(3)
        assert r['without_nu_R']['z16_ok'] is False
        assert r['without_nu_R']['all_ok'] is False

    def test_n8_without_nu_R(self):
        """N_f=8 without ν_R: 120 fermions pass 24 | n and fail 16 | n."""
        r = generation_constraints_with_without_nu_R(8)
        assert r['without_nu_R']['modular_ok'] is True
        assert r['without_nu_R']['z16_ok'] is False
        assert r['without_nu_R']['bosonic_ok'] is False
        assert r['without_nu_R']['all_ok'] is False

    def test_n16_without_nu_R(self):
        """N_f=16 without ν_R: 240 fermions pass every condition."""
        r = generation_constraints_with_without_nu_R(16)
        assert r['without_nu_R']['bosonic_ok'] is True
        assert r['without_nu_R']['z16_ok'] is True
        assert r['without_nu_R']['modular_ok'] is True
        assert r['without_nu_R']['all_ok'] is True

    @pytest.mark.parametrize('scenario, key', [
        ('with_nu_R', 'minimal_with_nu_R'),
        ('without_nu_R', 'minimal_without_nu_R'),
    ])
    def test_reported_minimum_is_the_first_count_that_passes(self, scenario, key):
        """The reported minimum equals a direct search from N_f = 1."""
        first = next(n for n in range(1, 200)
                     if generation_constraints_with_without_nu_R(n)[scenario]['all_ok'])
        assert generation_constraints_with_without_nu_R(1)[key] == first

    def test_minima(self):
        """3 with ν_R, 16 without."""
        r = generation_constraints_with_without_nu_R(1)
        assert (r['minimal_with_nu_R'], r['minimal_without_nu_R']) == (3, 16)

    def test_each_condition_without_nu_R(self):
        """`without_nuR_conditions`: 16 | N_f, 8 | N_f and 16 | N_f."""
        for n in range(1, 200):
            c = generation_constraints_with_without_nu_R(n)['without_nu_R']
            assert c['z16_ok'] == (n % 16 == 0)
            assert c['modular_ok'] == (n % 8 == 0)
            assert c['bosonic_ok'] == (n % 16 == 0)

    def test_each_condition_with_nu_R(self):
        """`with_nuR_conditions`: always, 3 | N_f and 3 | N_f."""
        for n in range(1, 200):
            c = generation_constraints_with_without_nu_R(n)['with_nu_R']
            assert c['z16_ok'] is True
            assert c['modular_ok'] == c['bosonic_ok'] == (n % 3 == 0)

    def test_z16_always_cancels_with_nu_R(self):
        """With ν_R, Z₁₆ anomaly cancels for ALL N_f."""
        for n in range(1, 100):
            r = generation_constraints_with_without_nu_R(n)
            assert r['with_nu_R']['z16_ok'] is True

    def test_only_mod3_pass_with_nu_R(self):
        """With ν_R, only multiples of 3 satisfy all constraints."""
        for n in range(1, 50):
            r = generation_constraints_with_without_nu_R(n)
            assert r['with_nu_R']['all_ok'] == (n % 3 == 0)

    def test_only_mod16_pass_without_nu_R(self):
        """Without ν_R, only multiples of 16 satisfy all constraints."""
        for n in range(1, 100):
            r = generation_constraints_with_without_nu_R(n)
            assert r['without_nu_R']['all_ok'] == (n % 16 == 0)

    def test_three_generations_need_more_than_fifteen_components(self):
        """N_f=3 passes with ν_R and fails without it."""
        r = generation_constraints_with_without_nu_R(3)
        assert r['with_nu_R']['all_ok'] is True
        assert r['without_nu_R']['all_ok'] is False
