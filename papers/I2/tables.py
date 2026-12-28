"""Table specs for the three I2 manuscript tables.

Central charges come from `su2k_topological_central_charge`. Closed forms for
the quantum dimensions and twists are typeset by hand, and each one is compared
numerically with the function in `src/core/formulas.py` before the row is
emitted, so a wrong entry raises instead of being printed.

The status table transcribes which statements the cited Lean modules contain.
"""

import cmath
import math
from fractions import Fraction

from scripts.paper_tables import Col
from src.core.formulas import (
    fibonacci_twist,
    ising_twist,
    su2k_quantum_dim,
    su2k_topological_central_charge,
    su2k_twist,
)

_PHI = (1 + math.sqrt(5)) / 2
_C7 = 2 * math.cos(math.pi / 7)

# level -> (typeset dimensions, their values, field)
_LEVELS = {
    1: (r"$1,\,1$", (1, 1), r"$\Q$"),
    2: (r"$1,\,\sqrt2,\,1$", (1, math.sqrt(2), 1), r"$\Q(\sqrt2)$"),
    3: (r"$1,\,\varphi,\,\varphi,\,1$", (1, _PHI, _PHI, 1), r"$\Q(\sqrt5)$"),
    4: (r"$1,\,\sqrt3,\,2,\,\sqrt3,\,1$",
        (1, math.sqrt(3), 2, math.sqrt(3), 1), r"$\Q(\sqrt3)$"),
    5: (r"$1,\,c_7,\,c_7^2-1,\,c_7^2-1,\,c_7,\,1$",
        (1, _C7, _C7**2 - 1, _C7**2 - 1, _C7, 1), r"$\Q(c_7)$"),
}


def _check(label: str, typeset, computed) -> None:
    if abs(complex(typeset) - complex(computed)) > 1e-9:
        raise ValueError(f"{label}: typeset {typeset} but formulas give {computed}")


def _charge(k: int) -> str:
    c = Fraction(su2k_topological_central_charge(k)).limit_denominator(1000)
    return f"${c.numerator}$" if c.denominator == 1 else f"${c.numerator}/{c.denominator}$"


def _level_rows() -> list[dict]:
    rows = []
    for k, (tex, values, field) in _LEVELS.items():
        for j, value in enumerate(values):
            _check(f"SU(2)_{k} dimension {j}", value, su2k_quantum_dim(k, j))
        rows.append({"k": f"${k}$", "c": _charge(k), "dims": tex, "field": field})
    return rows


def _model_rows() -> list[dict]:
    for j, value in enumerate((1, cmath.exp(3j * math.pi / 8), -1)):
        _check(f"SU(2)_2 twist {j}", value, su2k_twist(2, j))
    for a, value in enumerate((1, cmath.exp(1j * math.pi / 8), -1)):
        _check(f"Ising twist {a}", value, ising_twist(a))
    _check("Fibonacci twist", cmath.exp(4j * math.pi / 5), fibonacci_twist())
    return [
        {"model": r"$\SU(2)_k$, all $k$", "term": r"\texttt{su2kModular}",
         "dims": "$S_{0i}/S_{00}$", "twists": "$e^{2\\pi i j(j+2)/(4(k+2))}$",
         "c": "$3k/(k+2)$"},
        {"model": r"$\SU(2)_2$", "term": r"\texttt{su2k2Modular}",
         "dims": r"$1,\sqrt2,1$", "twists": r"$1,\,e^{3\pi i/8},\,-1$",
         "c": _charge(2)},
        {"model": "Ising", "term": r"\texttt{isingModular}",
         "dims": r"$1,\sqrt2,1$", "twists": r"$1,\,e^{\pi i/8},\,-1$",
         "c": "$1/2$"},
        {"model": "Fibonacci", "term": r"\texttt{fibModular}",
         "dims": r"$1,\varphi$", "twists": r"$1,\,e^{4\pi i/5}$",
         "c": "$14/5$"},
    ]


def _status_rows() -> list[dict]:
    rows = [
        ("Simple objects", "$k+1$", "$3$", "$2$"),
        (r"All conditions of Definition~\ref{def:sdmd}", "every $k$", "yes", "yes"),
        ("Pentagon for $F$", "not included", "yes", "yes"),
        ("Hexagon for $R$", "not included", "yes", "yes"),
        ("Hexagon for $R^{-1}$", "not included", "not stated", "yes"),
        ("$F$ of hexagon proved equal to $F$ of pentagon", "not included", "no", "no"),
        ("Field used for $F$ in the pentagon", "none", r"$\Q(\sqrt2)$", r"$\Q(\sqrt5)$"),
        ("Field used in the hexagon", "none", r"$\Q(\zeta_{16})$", r"$\Q(\zeta_5)$"),
    ]
    return [dict(zip(("item", "su2k", "ising", "fib"), r)) for r in rows]


TABLES = {
    "su2k_levels": {
        "description": "SU(2)_k central charges and quantum dimensions, k = 1 to 5",
        "columns": [
            Col("k", "$k$", align="c"),
            Col("c", "$c$", align="c"),
            Col("dims", "Quantum dimensions $d_i=S_{0i}/S_{00}$", align="l"),
            Col("field", "Field of the $d_i$", align="l"),
        ],
        "rows": _level_rows,
    },
    "modular_models": {
        "description": "Terms of SelfDualModularData",
        "columns": [
            Col("model", "Model", align="l"),
            Col("term", "Lean term", align="l"),
            Col("dims", "Dimensions", align="l"),
            Col("twists", "Twists", align="l"),
            Col("c", "$c$", align="c"),
        ],
        "rows": _model_rows,
    },
    "proof_status": {
        "description": "What is proved for each model",
        "columns": [
            Col("item", "", align="l"),
            Col("su2k", r"$\SU(2)_k$", align="c"),
            Col("ising", "Ising", align="c"),
            Col("fib", "Fibonacci", align="c"),
        ],
        "rows": _status_rows,
    },
}
