"""Scalar specs for paper42b_cc_emergent.

Each SCALARS entry is rendered into papers/paper42b_cc_emergent/tables/<id>.tex:

    uv run python scripts/render_paper_tables.py --paper paper42b_cc_emergent
"""
from __future__ import annotations

from math import floor, log10

from src.core.constants import MICRO_MACRO_PARAMS
from src.core.formulas import cc_problem_ratio


LEAN_PLANCK_CUTOFF_GEV = 1.2e19  # planckMassGeV in the Lean theorem


def _sci(x: float, sig: int = 3) -> str:
    e = int(floor(log10(abs(x))))
    return f'{x / 10 ** e:.{sig - 1}f} \\times 10^{{{e}}}'


SCALARS = {
    'ratio_at_lean_cutoff': {
        'description': 'Λ^emerg/Λ_obs at the cutoff of the Lean theorem, N_f = 16',
        'value': lambda: _sci(cc_problem_ratio(LEAN_PLANCK_CUTOFF_GEV, 16), sig=2),
    },
    'ratio_at_planck_mass': {
        'description': 'Λ^emerg/Λ_obs at the Planck mass, N_f = 16',
        'value': lambda: _sci(cc_problem_ratio(MICRO_MACRO_PARAMS['M_PLANCK_GEV'], 16), sig=2),
    },
    'planck_cutoff_fourth_power': {
        'description': 'Fourth power of the Lean cutoff, GeV⁴',
        'value': lambda: _sci(LEAN_PLANCK_CUTOFF_GEV ** 4),
    },
    'resolution_cutoff': {
        'description': 'Cutoff at which Λ^emerg = Λ_obs for N_f = 16, GeV',
        'value': lambda: _sci(cc_problem_ratio(1.0, 16) ** -0.25),
    },
}

TABLES: dict = {}
