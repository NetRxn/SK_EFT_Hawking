"""Canonical table specifications for D11."""

from scripts.paper_tables import Col

from src.core.formulas import haldane_lattice_chern

# (m, continuum value, certifying mesh side), each a theorem in
# lean/SKEFTHawking/TopologicalBand/HaldaneChernComparison.lean:
#   haldanePauliChern_{one,five,six} and haldane_lattice_eq_continuum_{one,five,six}.
_CERTIFIED = ((1, -1, 6), (5, -1, 18), (6, 0, 10))


def _signed(value: int) -> str:
    return f"${value}$" if value < 0 else rf"$\phantom{{-}}{value}$"


def _haldane_rows() -> list[dict[str, str]]:
    # The 4x4 column is computed; the theorems are haldaneFrame_latticeChern_eq_neg_one,
    # haldane_massInversion_not_sufficient_at_N4 and haldane_trivial_phase_chern_zero.
    return [
        {
            "mass": f"${mass}$",
            "continuum": _signed(continuum),
            "mesh": rf"${side}\times{side}$",
            "coarse": _signed(haldane_lattice_chern(float(mass), 4)),
        }
        for mass, continuum, side in _CERTIFIED
    ]


TABLES = {
    "haldane_chern": {
        "description": "Continuum and lattice Chern numbers of the Haldane model",
        "columns": [
            Col("mass", "$m$", align="c"),
            Col("continuum", "$C(m)$", align="c"),
            Col("mesh", "Mesh", align="c"),
            Col("coarse", r"$4\times4$ value", align="c"),
        ],
        "rows": _haldane_rows,
    },
}
