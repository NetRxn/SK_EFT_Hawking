"""Scalar specs for paper43_einstein_cartan.

Each SCALARS entry is rendered into papers/paper43_einstein_cartan/tables/<id>.tex:

    uv run python scripts/render_paper_tables.py --paper paper43_einstein_cartan
"""
from __future__ import annotations

from math import floor, log10

from src.core.constants import EINSTEIN_CARTAN_PARAMS, MICRO_MACRO_PARAMS
from src.core.formulas import torsion_amplitude_ec


LEAN_PLANCK_CUTOFF_GEV = 1.2e19  # planckMassGeV in the Lean theorem


def _torsion(cutoff_gev: float) -> float:
    n_s = EINSTEIN_CARTAN_PARAMS['COSMOLOGICAL_SPIN_DENSITY_GEV3']
    return torsion_amplitude_ec(cutoff_gev, 16, 1.0, n_s)


def _sci(x: float, sig: int = 3) -> str:
    e = int(floor(log10(abs(x))))
    return f'{x / 10 ** e:.{sig - 1}f} \\times 10^{{{e}}}'


SCALARS = {
    'torsion_at_lean_cutoff': {
        'description': '|T_EC| at the cutoff of the Lean theorem, N_f = 16, GeV',
        'value': lambda: _sci(_torsion(LEAN_PLANCK_CUTOFF_GEV)),
    },
    'torsion_at_planck_mass': {
        'description': '|T_EC| at the Planck mass, N_f = 16, GeV',
        'value': lambda: _sci(_torsion(MICRO_MACRO_PARAMS['M_PLANCK_GEV'])),
    },
    'torsion_at_1TeV': {
        'description': '|T_EC| at a cutoff of 1 TeV, N_f = 16, GeV',
        'value': lambda: _sci(_torsion(1.0e3), sig=2),
    },
}

TABLES: dict = {}
