"""Table of E2: outgoing sound in the bilayer-graphene nozzle."""
from math import pi, sqrt

from scripts.paper_tables import Col
from src.core.constants import HBAR, K_B
from src.graphene.horizon_noise import (
    coldest_fluid, electron_liquid_viscosity, fermi_temperature, kinetic_sound_temperature,
    outgoing_sound_temperature, scattering_constant)

SOUND_SPEED = 4.4e5          # m/s, Geurs et al., arXiv:2509.16321
MEAN_FREE_PATH = 100e-9      # m, electron-electron, same source
ELECTRON_TEMPERATURE = 150.0  # K, high bias, same source
DENSITY = 1e16               # 1/m^2
FRICTION = (sqrt(2) * SOUND_SPEED / 200e-9, 700 * SOUND_SPEED / 40e-6)  # 1/s, from the resistance and from the simulation


def _column(t_hawking: float) -> dict[str, str]:
    gradient = 2 * pi * K_B * t_hawking / HBAR
    nu = electron_liquid_viscosity(SOUND_SPEED, MEAN_FREE_PATH)
    t_fermi = fermi_temperature(DENSITY, SOUND_SPEED)
    a = scattering_constant(MEAN_FREE_PATH, ELECTRON_TEMPERATURE, t_fermi, SOUND_SPEED)
    law = outgoing_sound_temperature(ELECTRON_TEMPERATURE, nu, gradient, SOUND_SPEED)
    kinetic = kinetic_sound_temperature(ELECTRON_TEMPERATURE, MEAN_FREE_PATH, gradient, SOUND_SPEED)
    low, high = (rate / gradient for rate in FRICTION)
    return {
        r'Hawking temperature $T_H$ (K)': f'{t_hawking:.1f}',
        r'gradient $\kappa$ ($10^{12}\,$s$^{-1}$)': f'{gradient / 1e12:.2g}',
        r'length $c/\kappa$ (\si{\micro\meter})': f'{SOUND_SPEED / gradient * 1e6:.2f}',
        r'$\nu\kappa/c^2$': f'{nu * gradient / SOUND_SPEED**2:.2g}',
        r'$T_{\rm out}$, viscous damping (K)': f'{law:.3g}',
        r'$T_{\rm out}$, kinetic theory (K)': f'{kinetic:.3g}',
        r'lowest $T_e$ of Eq.~\eqref{eq:window} (K)': f'{coldest_fluid(t_hawking, t_fermi, a):.3g}',
        r'friction rate $\gamma_{mr}/\kappa$ at high bias': f'{low:.2g} to {high:.2g}',
    }


def nozzle_rows() -> list[dict[str, str]]:
    measured, steeper = _column(0.5), _column(2.4)
    return [{'quantity': key, 'measured': measured[key], 'steeper': steeper[key]} for key in measured]


TABLES = {
    'table1_nozzle': {
        'description': 'Outgoing sound in a bilayer-graphene nozzle with electrons at 150 K',
        'rows': nozzle_rows,
        'columns': [
            Col('quantity', '', align='l'),
            Col('measured', r'Ref.~\cite{Geurs2025}', align='c'),
            Col('steeper', 'steeper', align='c'),
        ],
    },
}
