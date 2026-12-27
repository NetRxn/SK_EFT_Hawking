"""Canonical table specifications for D5."""

from scripts.paper_tables import Col
from scripts.paper_tables.sources import (dark_energy_comparison_rows, dark_matter_candidate_rows,
                                          de_sitter_vacuum_rows,
                                          distance_ratio_rows, everpresent_rows,
                                          fr_comparison_rows, free_fall_rows, merger_cluster_rows,
                                          nuclear_energy_rows)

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
    "dark_energy_comparisons": {
        "description": "Published comparisons of holographic and entropic dark energy with LambdaCDM",
        "columns": [
            Col("horizon", "Horizon", align="l"),
            Col("model", "Entropy", align="l"),
            Col("data", "Data", align="l"),
            Col("statistic", "Statistic", align="l"),
            Col("value", "Value"),
            Col("source", "Ref."),
        ],
        "rows": dark_energy_comparison_rows,
    },
    "fr_comparisons": {
        "description": "Published fits of f(R) models to distances, compared with LambdaCDM",
        "columns": [
            Col("form", "Model", align="l"),
            Col("data", "Data", align="l"),
            Col("b", "$b$"),
            Col("deviation", "$1-f'(R_0)$"),
            Col("aic", r"$\Delta$AIC"),
            Col("bic", r"$\Delta$BIC"),
            Col("source", "Ref."),
        ],
        "rows": fr_comparison_rows,
    },
    "everpresent_histories": {
        "description": "Simulated causal-set histories against the DESI DR2 distances",
        "columns": [
            Col("alpha", r"$\alpha$"),
            Col("completed", "Completed"),
            Col("best", r"Lowest $\chi^2$"),
            Col("as_good", r"$<10.54$"),
            Col("below_20", r"$<20$"),
            Col("below_30", r"$<30$"),
        ],
        "rows": everpresent_rows,
    },
    "merger_clusters": {
        "description": "Merging clusters needed for 3 sigma, by shape of the compressed region",
        "columns": [
            Col("shape", "Compressed region", align="l"),
            Col("euclid", "Euclid Wide"),
            Col("roman", "Roman HLSS"),
        ],
        "rows": merger_cluster_rows,
    },
    "dark_matter_candidates": {
        "description": "Anomaly index and extra radiation of five dark-matter candidates",
        "columns": [
            Col("candidate", "Candidate", align="l"),
            Col("index", "Index"),
            Col("radiation", r"$\Delta N_{\rm eff}$"),
            Col("result", "Result", align="l"),
        ],
        "rows": dark_matter_candidate_rows,
    },
}
