"""Table + scalar specs for paper40_higher_curvature.

Each TABLES entry is rendered by scripts/render_paper_tables.py into
papers/paper40_higher_curvature/tables/<id>.tex.

Each SCALARS entry is rendered into a single-line .tex snippet
(no `\\begin{tabular}` envelope) suitable for in-equation `\\input{}`.

Regenerate after any change to formulas/parameters or this spec:

    uv run python scripts/render_paper_tables.py --paper paper40_higher_curvature
"""
from __future__ import annotations

from src.core.formulas import (
    higher_curvature_R_sq_coefficient,
    higher_curvature_Ricci_sq_coefficient,
    higher_curvature_Riemann_sq_coefficient,
    higher_curvature_microscopic_stelle,
)


def _largest_at(nf: int) -> float:
    return max(
        abs(higher_curvature_R_sq_coefficient(nf)),
        abs(higher_curvature_Ricci_sq_coefficient(nf)),
        abs(higher_curvature_Riemann_sq_coefficient(nf)),
    )


def _format_sci(x: float, sig: int = 4) -> str:
    """Format `x` as ``M.NNN \\times 10^{E}`` LaTeX scientific notation."""
    if x == 0:
        return '0'
    from math import floor, log10
    e = int(floor(log10(abs(x))))
    m = x / (10 ** e)
    return f'{m:.{sig - 1}f} \\times 10^{{{e}}}'


def _beta_at(nf: int) -> float:
    return abs(higher_curvature_microscopic_stelle(nf)[1])


SCALARS = {
    'c_ric_at_Nf_24': {
        'description': 'paper40 §4: |c_Ric(N_f=24)| = 24/(45·(4π)²), the largest '
                       'coefficient in the basis {R², Ric², Riem²} at the Dirac count '
                       'of the Standard Model with right-handed neutrinos.',
        'value': lambda: _format_sci(_largest_at(24), sig=3),
    },
    'beta_at_Nf_24': {
        'description': 'paper40 §4: |β(N_f=24)| = 24/(20·(4π)²), the coefficient of C².',
        'value': lambda: _format_sci(_beta_at(24), sig=2),
    },
}


# No tabular output for paper40: only scalar inline-equation values.
TABLES: dict = {}
