"""The vacuum-scale table of D5 and paper 17 against the Lean intervals it quotes."""

import math
import re
from pathlib import Path

import pytest

from scripts.paper_tables.sources import (
    DE_SITTER_SCALE_INTERVALS, de_sitter_vacuum_rows, de_sitter_vacuum_scales)
from src.core.constants import FLRW_PARAMS
from src.core.formulas import de_sitter_vacuum_density, hubble_squared_flrw, photon_energy_density

ROOT = Path(__file__).resolve().parents[1]
LEAN = (ROOT / 'lean/SKEFTHawking/DeSitterVacuumScale.lean').read_text()
BOX = DE_SITTER_SCALE_INTERVALS


def _statement(name: str) -> str:
    return re.search(rf'theorem {name}\b.*?:= by', LEAN, re.S).group(0)


def test_intervals_are_the_ones_the_theorems_assume():
    gap = _statement('scale_gap')
    bounds = {(v, side): float(x) for x, v, side in
              [(x, v, 'low') for x, v in re.findall(r'([\d.e-]+) ≤ (\w)\b', gap)]
              + [(x, v, 'high') for v, x in re.findall(r'(\w) ≤ ([\d.e-]+)\)', gap)]}
    assert (bounds['H', 'low'], bounds['H', 'high']) == BOX['hubble']
    assert (bounds['s', 'low'], bounds['s', 'high']) == BOX['vacuum_scale']
    assert tuple(float(f'1e{n}') for n in re.findall(r'10 \^ (\d+)', gap)) == BOX['ratio']
    for name in ('scale_prefactor_gt', 'density_prefactor_gt'):
        assumed = re.search(r'\(hH₁.*?hs₂ : [^)]*\)', _statement(name), re.S).group(0)
        assert assumed.split() == re.search(r'\(hH₁.*?hs₂ : [^)]*\)', gap, re.S).group(0).split(), name
    assert '(10 : ℝ) ^ 30 < c' in _statement('scale_prefactor_gt')
    assert f"(10 : ℝ) ^ {-round(math.log10(BOX['quartic_fraction_max']))} < c" in _statement(
        'density_prefactor_gt')
    photon = _statement('photon_density_lt')
    assert float(re.search(r'([\d.e-]+) ≤ s\)', photon).group(1)) == BOX['vacuum_scale'][0]
    assert float(re.search(r'T ≤ ([\d.e-]+)\)', photon).group(1)) == BOX['photon_temperature_max']
    assert float(re.search(r'10 \^ (\d+)', photon).group(1)) == -math.log10(BOX['photon_fraction_max'])


def test_measured_values_satisfy_the_hypotheses_and_the_conclusions():
    v = de_sitter_vacuum_scales()
    for key in ('hubble', 'vacuum_scale', 'ratio'):
        low, high = BOX[key]
        assert low <= v[key] <= high, key
    assert v['photon_temperature'] <= BOX['photon_temperature_max']
    assert v['quartic_fraction'] < BOX['quartic_fraction_max']
    assert v['photon_fraction'] < BOX['photon_fraction_max']


def test_density_is_the_friedmann_density_of_the_supplied_rate():
    v = de_sitter_vacuum_scales()
    density = de_sitter_vacuum_density(v['temperature'], v['g_n'])
    assert hubble_squared_flrw(density, v['g_n']) == pytest.approx(v['hubble'] ** 2, rel=1e-6, abs=0)
    # An independent route: the tabulated critical density in SI units.
    joule_per_ev, hbar_c = 1.602176634e-19, 1.973269804e-7
    si = FLRW_PARAMS['RHO_CRIT_KG_M3'] * 299792458.0 ** 2 / joule_per_ev * hbar_c ** 3
    assert density == pytest.approx(si, rel=1e-4, abs=0)


def test_photon_density_matches_the_measured_radiation_density():
    # Photons at 2.7255 K carry about 0.26 eV/cm^3.
    ev_per_cm3 = photon_energy_density(2.7255 * 8.617333e-5) / (1.973269804e-5 ** 3)
    assert ev_per_cm3 == pytest.approx(0.2606, rel=2e-3)


@pytest.mark.parametrize('paper', ['D5', 'paper17_dark_sector'])
def test_paper_inputs_the_rendered_table(paper):
    folder = ROOT / 'papers' / paper
    assert r'\input{tables/vacuum_scales.tex}' in (folder / 'paper_draft.tex').read_text()
    table = (folder / 'tables/vacuum_scales.tex').read_text()
    for row in de_sitter_vacuum_rows():
        assert row['value'] in table and row['interval'] in table
