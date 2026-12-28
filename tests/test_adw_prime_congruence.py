"""Checks for scripts/research/adw_prime_congruence.py.

Reference note: docs/references/ADW_Cosmological_Covering_Reference.md, section 7, item 15.
"""

from __future__ import annotations

import importlib.util
import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]


def _load():
    path = ROOT / "scripts" / "research" / "adw_prime_congruence.py"
    spec = importlib.util.spec_from_file_location("adw_prime_congruence", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


pc = _load()


def test_one_link_weights_rebuild_the_known_values():
    """The two-site value has an independent control: direct extraction in the replay script."""
    assert pc.two_site_value() == Fraction(-135, 16) == pc.replay.two_site_direct()["c2"]
    assert pc.sixteen_site_value() == Fraction(26811829601909037, 2**46)


def test_exceptional_primes():
    factors = pc.odd_prime_factors(pc.sixteen_site_value().numerator)
    assert factors == {3: 11, 7: 1, 373: 1, 2089: 1, 27749: 1}
    product = 1
    for prime, power in factors.items():
        assert all(prime % d for d in range(2, int(prime**0.5) + 1))
        product *= prime**power
    assert product == 26811829601909037
    assert pc.odd_prime_factors(-135) == {3: 3, 5: 1}
    assert pc.odd_prime_factors(9) == {3: 2}
    with pytest.raises(ValueError):
        pc.odd_prime_factors(0)


@pytest.mark.parametrize("p, tori", [(11, 1), (13, 3)])
def test_congruence_on_real_tori(p, tori):
    totals, quotient = pc.all_linear_residues(p)
    assert len(totals) == tori
    assert set(totals) == {quotient}
    # The residue is not zero, and a wrong site sign would show.
    assert quotient not in (0, -quotient % p)


def test_congruence_needs_an_index_that_is_a_power_of_p():
    """18 sites cover two with index 9, which gives no congruence modulo 5.

    Modulo 3 every all-linear total is 0, so the congruence that does hold is empty."""
    totals = [
        pc.embedded.all_linear_total(pc.embedded.Torus(form), 14)["total"]
        for form in pc.embedded.bipartite_tori(18)
    ]
    assert sorted(totals) == [-18192384, 768384]
    assert any((t + 384) % 5 for t in totals)
