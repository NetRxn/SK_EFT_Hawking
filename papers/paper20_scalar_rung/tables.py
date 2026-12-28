"""Table and inline values of paper 20: coupling needed for the observed Higgs mass.

Regenerate with ``uv run python scripts/render_paper_tables.py --paper paper20_scalar_rung``.
Each inline value ends in ``%`` so that TeX drops the newline at the end of the file.
"""

import numpy as np

from scripts.paper_tables import Col
from src.scalar_rung import required_excess_coupling

_CUTOFFS_GEV = (1e3, 1e4, 1e8, 1e16, 1e19)


def _sci(value: float) -> str:
    exponent = int(np.floor(np.log10(value)))
    return rf"{value / 10.0 ** exponent:.1f}\times10^{{{exponent}}}"


def _excess(cutoff: float) -> str:
    return _sci(float(required_excess_coupling(cutoff)))


def _tuning_rows() -> list[dict]:
    return [{"cutoff": rf"$10^{{{round(np.log10(c))}}}$", "excess": f"${_excess(c)}$"}
            for c in _CUTOFFS_GEV]


TABLES = {
    "tuning": {
        "description": "Relative excess of the coupling over its critical value for m_H = 125.20 GeV",
        "columns": [
            Col("cutoff", r"Cutoff $\Lambda$ [GeV]", align="l"),
            Col("excess", r"$(G-G_c)/G_c$"),
        ],
        "rows": _tuning_rows,
    },
}

SCALARS = {
    name: {
        "description": f"(G - G_c)/G_c at a cutoff of {cutoff:.0e} GeV for m_H = 125.20 GeV",
        "value": lambda c=cutoff: _excess(c) + "%",
    }
    for name, cutoff in (("excess_1tev", 1e3), ("excess_10tev", 1e4), ("excess_gut", 1e16))
}
