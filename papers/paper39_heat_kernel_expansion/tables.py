"""Scalar specs for paper39_heat_kernel_expansion.

Each SCALARS entry is rendered into a single-line .tex snippet under
papers/paper39_heat_kernel_expansion/tables/ for in-equation `\\input{}`.

Regenerate after any change to formulas/parameters or this spec:

    uv run python scripts/render_paper_tables.py --paper paper39_heat_kernel_expansion
"""
from __future__ import annotations

from math import floor, log10, sqrt

from src.core.constants import GRAV_PARAMS
from src.core.formulas import G_N_from_seeley_dewitt

N_F_EXAMPLE = 15
M_P = GRAV_PARAMS['M_PLANCK_GEV']


def _format_sci(x: float, sig: int = 3) -> str:
    """Format `x` as ``M.NN \\times 10^{E}`` LaTeX scientific notation."""
    e = int(floor(log10(abs(x))))
    return f'{x / 10 ** e:.{sig - 1}f} \\times 10^{{{e}}}'


SCALARS = {
    'planck_mass_gev': {
        'description': 'Planck mass in GeV.',
        'value': lambda: _format_sci(M_P),
    },
    'planck_mass_sq_gev2': {
        'description': 'Planck mass squared in GeV^2.',
        'value': lambda: _format_sci(M_P ** 2),
    },
    'cutoff_over_planck_mass': {
        'description': 'Cutoff over Planck mass at which the induced constant '
                       'of 15 Dirac fields equals the observed one, '
                       'sqrt(6 pi / 15).',
        # G_N(Lambda = 1) = 6 pi / N_f, so the ratio is its square root.
        'value': lambda: f'{sqrt(G_N_from_seeley_dewitt(1.0, N_F_EXAMPLE)):.2f}',
    },
    'inverse_g_n_at_gut_cutoff_gev2': {
        'description': '1/G_N in GeV^2 for 15 Dirac fields and a cutoff of '
                       '10^16 GeV.',
        'value': lambda: _format_sci(
            1.0 / G_N_from_seeley_dewitt(GRAV_PARAMS['LAMBDA_UV_GUT_GEV'],
                                         N_F_EXAMPLE)),
    },
}

TABLES: dict = {}
