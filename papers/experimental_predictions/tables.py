"""Table specs for the experimental prediction tables."""

from scripts.paper_tables import Col
from scripts.paper_tables.sources import (
    kappa_regime_rows, spectral_prediction_rows, wkb_platform_rows,
)

_PLATFORMS = ['Steinhauer', 'Heidelberg', 'Trento']

TABLES = {
    'table1_parameters': {
        'description': 'Parameters of the three condensates in units with c_s = kappa = 1',
        'rows': lambda: wkb_platform_rows(_PLATFORMS),
        'columns': [
            Col('quantity', '', align='l'),
            Col('Steinhauer', r'Steinhauer ($^{87}$Rb)'),
            Col('Heidelberg', r'Heidelberg ($^{39}$K)'),
            Col('Trento', r'Trento ($^{23}$Na)'),
        ],
    },
    'table2_spectrum': {
        'description': 'Occupation numbers at representative frequencies',
        'rows': lambda: spectral_prediction_rows(_PLATFORMS),
        'columns': [
            Col('platform', '', align='l'),
            Col('omega', r'$\omega/T_H$'),
            Col('total', r'$n_\text{total}$'),
            Col('planck', r'$n_\text{Planck}$'),
            Col('deviation', r'$n_\text{total}/n_\text{Planck} - 1$'),
            Col('disp', r'$\delta_\text{disp}$'),
            Col('diss', r'$\delta_\text{diss} = n_\text{noise}$'),
            Col('dominant', 'Largest effect', align='l'),
        ],
    },
    'table3_kappa_scaling': {
        'description': 'Surface gravity relative to its crossover value',
        'rows': lambda: kappa_regime_rows(_PLATFORMS),
        'columns': [
            Col('platform', '', align='l'),
            Col('ratio', r'$\kappa_\text{nom}/\kappa_\text{cross}$'),
            Col('regime', 'Regime'),
            Col('dominant', 'Larger correction', align='l'),
        ],
    },
}
