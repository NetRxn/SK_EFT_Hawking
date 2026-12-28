"""Generated table of the vestigial-metric lattice paper."""

from scripts.paper_tables import Col
from scripts.paper_tables.sources import metric_order_rows

TABLES = {
    "metric_order": {
        "description": "Invariant order parameters over their values for independent links",
        "columns": [
            Col("size", "$L$"),
            Col("ratio", r"$m/\sqrt{g}$"),
            Col("diagonal", "Diagonal metric"),
            Col("link", "Product on one link"),
        ],
        "rows": metric_order_rows,
    },
}
