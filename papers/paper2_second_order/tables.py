"""Table specs for paper2_second_order.

Table 1 (platform corrections) evaluates δ^(2) at the root of the
Bogoliubov dispersion relation.

Table 2 (correction hierarchy reference) is autogen'd from the
canonical taxonomy in scripts/paper_tables/sources.py.
"""

from scripts.paper_tables import Col
from scripts.paper_tables.sources import correction_types, second_order_rows


TABLES = {
    'table1_corrections': {
        'description': 'First- and second-order corrections for three BEC configurations',
        'rows': lambda: second_order_rows(['Steinhauer', 'Heidelberg', 'Trento']),
        'columns': [
            Col('label',  'Configuration',                    align='l'),
            Col('D',      '$D$',                              align='c'),
            Col('disp',   r'$\delta_{\text{disp}}$',          align='c'),
            Col('diss',   r'$\delta_{\text{diss}}(\kappa)$',  align='c'),
            Col('second', r'$\delta^{(2)}(\kappa)$',          align='c'),
            Col('second_5', r'$\delta^{(2)}(5\kappa)$',       align='c'),
        ],
    },
    'table2_hierarchy': {
        'description': 'EFT correction hierarchy — types, scalings, frequency-dep, parity',
        'rows': correction_types,
        'columns': [
            Col('correction', 'Correction',           align='l'),
            Col('scaling',    'Scaling',              align='c'),
            Col('omega_dep',  r'$\omega$-dep.',       align='c'),
            Col('parity',     'Parity',               align='c'),
        ],
    },
}
