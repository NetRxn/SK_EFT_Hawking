"""Generated tables of the equivalence-principle paper."""

from scripts.paper_tables import Col
from scripts.paper_tables.sources import free_fall_rows, nuclear_energy_rows

TABLES = {
    "free_fall_limits": {
        "description": "Limits on a composition-dependent potential from tests of free fall",
        "columns": [
            Col("source", "Source of field", align="l"),
            Col("bodies", "Bodies"),
            Col("measured", r"$\eta$"),
            Col("product", r"$\delta\,|s_1-s_2|$"),
            Col("share", r"$\delta$"),
            Col("reference", "Ref."),
        ],
        "rows": free_fall_rows,
    },
    "nuclear_energies": {
        "description": "Nuclear energies per unit rest energy, in units of 1e-3",
        "columns": [
            Col("term", "Energy", align="l"),
            Col("ti", "Ti"),
            Col("pt", "Pt"),
            Col("difference", r"Pt $-$ Ti"),
        ],
        "rows": nuclear_energy_rows,
    },
}
