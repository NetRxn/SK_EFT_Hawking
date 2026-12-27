"""Canonical table specifications for paper 17."""

from scripts.paper_tables import Col
from scripts.paper_tables.sources import de_sitter_vacuum_rows, distance_ratio_rows

TABLES = {
    "vacuum_scales": {
        "description": "De Sitter temperature against the observed vacuum density",
        "columns": [
            Col("quantity", "Quantity", align="l"),
            Col("value", "Value"),
            Col("interval", "Interval"),
        ],
        "rows": de_sitter_vacuum_rows,
    },
    "distance_ratios": {
        "description": "DESI DR2 distance ratios against the bound for matter-like expansion",
        "columns": [
            Col("z", "$z$", align="l"),
            Col("measured", "Measured"),
            Col("bound", "Least value"),
            Col("gap", "Difference"),
        ],
        "rows": distance_ratio_rows,
    },
}
