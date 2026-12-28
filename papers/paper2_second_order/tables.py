"""Table specs for paper2_second_order."""

from scripts.paper_tables import Col
from scripts.paper_tables.sources import moving_gas_rows


TABLES = {
    'table1_gas_velocity': {
        'description': 'Velocity of the gas relative to the horizon for three model flows',
        'rows': lambda: moving_gas_rows(['Steinhauer', 'Heidelberg', 'Trento']),
        'columns': [
            Col('parameter',  '',             align='l'),
            Col('Steinhauer', r'$^{87}$Rb',   align='c'),
            Col('Heidelberg', r'$^{39}$K',    align='c'),
            Col('Trento',     r'$^{23}$Na',   align='c'),
        ],
    },
}
