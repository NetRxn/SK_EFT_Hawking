"""Generated tables of the equivalence-principle paper."""

from scripts.paper_tables import Col
from scripts.paper_tables.sources import free_fall_rows

TABLES = {
    "free_fall_limits": {
        "description": "Limits on a composition-dependent potential from tests of free fall",
        "columns": [
            Col("source", "Source of field"),
            Col("bodies", "Bodies"),
            Col("product", r"$\delta\,|s_1-s_2|$"),
            Col("share", r"$\delta$"),
            Col("reference", "Ref."),
        ],
        "rows": free_fall_rows,
    },
}
