"""Scalar and table specs for the D12 bundle (derived-numeral provenance).

Every derived numeral quoted in `papers/D12/paper_draft.tex` is a value of a
`src/core/formulas.py` function at a stated operating point. Each SCALARS entry
renders to `papers/D12/tables/<id>.tex`, which the draft pulls in as
`\\input{tables/<id>.tex}\\unskip`. Regenerate after any change to formulas,
constants or this spec:

    uv run python scripts/render_paper_tables.py --paper D12

Every value line ends in a literal `%` so that TeX swallows the file's trailing
newline; `\\unskip` at the call site guards against the same space.
"""

from __future__ import annotations

import math
from pathlib import Path
from collections.abc import Callable

from scripts.paper_tables import Col
from src.core.constants import (
    OPTICAL_TES_BATH_TEMPERATURE,
    OPTICAL_TES_DEVICES,
    OPTICAL_TES_PHOTON_ENERGY,
    OPTICAL_TES_SHUNT_RESISTANCE,
    WALTER2017_READOUT,
)
from src.core.formulas import (
    calorimeter_energy_variance_floor,
    decayed_average_error,
    energy_variance_floor_with_load,
    folklore_gap_exponent,
    folklore_miss_floor,
    gaussian_q,
    link_factor_long_mean_free_path,
    phonon_psd_gradient_factor,
    poisson_avg_error_floor,
)


def _bisect(f: Callable[[float], float], lo: float, hi: float,
            tol: float = 1e-12) -> float:
    """Root of `f` by bisection; `f(lo)` and `f(hi)` must straddle zero."""
    flo = f(lo)
    if flo == 0.0:
        return lo
    if flo * f(hi) > 0:
        raise ValueError(f'root not bracketed on [{lo}, {hi}]')
    for _ in range(400):
        mid = 0.5 * (lo + hi)
        fmid = f(mid)
        if fmid == 0.0 or (hi - lo) < tol:
            return mid
        if flo * fmid < 0:
            hi = mid
        else:
            lo, flo = mid, fmid
    return 0.5 * (lo + hi)


def _fmt(x: float, places: int) -> str:
    return f'{x:.{places}f}%'


# ── Decay before detection ──────────────────────────────────────────────────

_Q1 = gaussian_q(1.0)
_P_EQUAL = 2.0 * _Q1   # p / 2 = Q(1)

SCALARS = {
    'decay_equal_probability': {
        'description': 'D12: decay probability p at which p/2 equals the detector error Q(1).',
        'value': lambda: _fmt(_P_EQUAL, 3),
    },
    'decay_equal_time': {
        'description': 'D12: t/T1 at which (1 - exp(-t/T1))/2 = Q(1).',
        'value': lambda: _fmt(-math.log1p(-_P_EQUAL), 3),
    },
    'decay_equal_error': {
        'description': 'D12: average error p/2 + (1 - p) Q(1) at p = 2 Q(1).',
        'value': lambda: _fmt(decayed_average_error(_P_EQUAL, _Q1), 3),
    },
    'decay_equal_max': {
        'description': 'D12: the larger of p/2 and Q(1) at p = 2 Q(1).',
        'value': lambda: _fmt(max(0.5 * _P_EQUAL, _Q1), 3),
    },
    'walter_average_error': {
        'description': 'D12: average error (1 - F)/2 of the readout of Walter et al., in units of 1e-3.',
        'value': lambda: _fmt(1e3 * (1.0 - WALTER2017_READOUT['fidelity']) / 2.0, 1),
    },
    'walter_relaxation_floor': {
        'description': 'D12: (1 - exp(-t/T1))/2 with t set to the integration time, in units of 1e-3.',
        'value': lambda: _fmt(-0.5e3 * math.expm1(
            -WALTER2017_READOUT['t_integration'] / WALTER2017_READOUT['T1']), 1),
    },
}


def _composite_rows() -> list[dict[str, str]]:
    rows = []
    for z in (1.0, 2.0, 3.0):
        q = gaussian_q(z)
        for p in (0.01, 0.1, 0.3):
            rows.append({
                'z': f'{z:.0f}', 'p': f'{p:.2f}', 'det': f'{q:.4f}',
                'err': f'{decayed_average_error(p, q):.4f}',
                'max': f'{max(0.5 * p, q):.4f}',
            })
    return rows


# ── Photon counting ─────────────────────────────────────────────────────────

_NB_BRIGHT, _NA_BRIGHT = 50.0, 60.0


def _ook(n_a: float, n_b: float) -> float:
    """exp(-(N_a - N_b)) / 2: average error of the click counter at N_b = 0."""
    return 0.5 * folklore_miss_floor(n_a, n_b)


SCALARS['vacuum_form_crossover'] = {
    'description': 'D12: N_a at which exp(-(N_a - N_b))/2 falls below the proved average-error '
                   'floor, at N_b = 50 (the exponent gap equals log 2).',
    'value': lambda: _fmt(_bisect(
        lambda na: folklore_gap_exponent(na, _NB_BRIGHT) - math.log(2.0),
        _NB_BRIGHT + 1e-9, 4.0 * _NB_BRIGHT), 2),
}
SCALARS['vacuum_form_ratio'] = {
    'description': 'D12: proved average-error floor over exp(-(N_a - N_b))/2 at (N_b, N_a) = (50, 60).',
    'value': lambda: _fmt(poisson_avg_error_floor(_NA_BRIGHT, _NB_BRIGHT)
                          / _ook(_NA_BRIGHT, _NB_BRIGHT), 0),
}

# ── Thermal-link factor for a diffusive link ────────────────────────────────

_R_WORKED, _N_INDEX = 2.0, 4.0

SCALARS['gamma_worked'] = {
    'description': 'D12: diffusive-link factor gamma(r = 2, n = 4).',
    'value': lambda: _fmt(phonon_psd_gradient_factor(_R_WORKED, _N_INDEX), 2),
}
SCALARS['gamma_limit_decimal'] = {
    'description': 'D12: n/(2n+1) at n = 4, the limit of the diffusive-link factor as r grows.',
    'value': lambda: _fmt(_N_INDEX / (2.0 * _N_INDEX + 1.0), 2),
}

# ── Energy resolution of published optical sensors ──────────────────────────

_K_B = 1.380649e-23          # J/K, exact in the SI
_E_CHARGE = 1.602176634e-19  # C, exact in the SI
_FWHM = 2.0 * math.sqrt(2.0 * math.log(2.0))


def _link(d: dict) -> float:
    return link_factor_long_mean_free_path(d['T'] / OPTICAL_TES_BATH_TEMPERATURE, d['n'])


def _sigma_mev(d: dict, xi: float) -> float:
    var = calorimeter_energy_variance_floor(
        _K_B, d['T'], d['C'], _link(d), d['alpha'], d['loop_gain'], xi)
    return math.sqrt(var) / _E_CHARGE * 1e3


def _fwhm_mev(d: dict, xi: float) -> float:
    return _FWHM * _sigma_mev(d, xi)


def _load_width_ratio(d: dict) -> float:
    """Width with the Johnson noise of the shunt over the width without it, at
    xi = 1 and with the shunt at the bath temperature. The conductance G cancels."""
    johnson = 1.0 / (d['alpha'] * d['loop_gain'])
    load = johnson * (OPTICAL_TES_BATH_TEMPERATURE * OPTICAL_TES_SHUNT_RESISTANCE
                      / (d['T'] * d['R_normal'] * d['bias_fraction']))
    args = (_link(d), johnson)
    return math.sqrt(energy_variance_floor_with_load(*args, load, d['loop_gain'], 1.0)
                     / energy_variance_floor_with_load(*args, 0.0, d['loop_gain'], 1.0))


def _saturation_ev(d: dict) -> float:
    """C T (1 + beta) / alpha in eV, the energy scale of the linear regime."""
    return d['C'] * d['T'] * (1.0 + d['beta']) / d['alpha'] / _E_CHARGE


def _energy_for_error(d: dict, error: float) -> float:
    """Least deposited energy in meV for which Q(E / (2 sigma_E)) <= error."""
    return 2.0 * _sigma_mev(d, 1.0) * _bisect(lambda z: gaussian_q(z) - error, 0.0, 10.0)


def _resolution_rows() -> list[dict[str, str]]:
    return [{
        'device': name.removeprefix('TES_'),
        'floor': f"{_fwhm_mev(d, 1.0):.1f}",
        'floor_beta': f"{_fwhm_mev(d, 1.0 + 2.0 * d['beta']):.1f}",
        'model': f"{d['fwhm_device_model']:.0f}",
        'noise': f"{d['fwhm_from_noise']:.0f}",
        'measured': f"{d['fwhm_measured']:.0f}",
    } for name, d in OPTICAL_TES_DEVICES.items()]


def _regime_rows() -> list[dict[str, str]]:
    return [{
        'device': name.removeprefix('TES_'),
        'sigma': f"{_sigma_mev(d, 1.0):.1f}",
        'e2': f"{_energy_for_error(d, 1e-2):.0f}",
        'e4': f"{_energy_for_error(d, 1e-4):.0f}",
        'load': f"{100.0 * (_load_width_ratio(d) - 1.0):.2f}",
        'esat': f"{_saturation_ev(d):.2f}",
        'fraction': f"{OPTICAL_TES_PHOTON_ENERGY / _saturation_ev(d):.2f}",
    } for name, d in OPTICAL_TES_DEVICES.items()]


def _ratio(name: str, with_beta: bool) -> str:
    d = OPTICAL_TES_DEVICES[name]
    xi = 1.0 + 2.0 * d['beta'] if with_beta else 1.0
    return _fmt(d['fwhm_measured'] / _fwhm_mev(d, xi), 1)


for _name in OPTICAL_TES_DEVICES:
    for _tag, _beta in (('proved', False), ('beta', True)):
        SCALARS[f'resolution_ratio_{_tag}_{_name.removeprefix("TES_").lower()}'] = {
            'description': f'D12: measured width of sensor {_name} over the limit at '
                           + ('xi = 1 + 2 beta.' if _beta else 'xi = 1.'),
            'value': lambda n=_name, b=_beta: _ratio(n, b),
        }

# A superconducting-qubit transition for comparison with the optical sensors.
_MICROWAVE_HZ = 5.0e9
_H_PLANCK = 6.62607015e-34   # J s, exact in the SI
_MICROWAVE_MEV = _H_PLANCK * _MICROWAVE_HZ / _E_CHARGE * 1e3

SCALARS['microwave_quantum_uev'] = {
    'description': 'D12: energy of a 5 GHz photon in micro-electronvolts.',
    'value': lambda: _fmt(1e3 * _MICROWAVE_MEV, 1),
}
SCALARS['microwave_error'] = {
    'description': 'D12: floor Q(E/(2 sigma_E)) of sensor MC for a 5 GHz photon, at xi = 1.',
    'value': lambda: _fmt(gaussian_q(
        _MICROWAVE_MEV / (2.0 * _sigma_mev(OPTICAL_TES_DEVICES['TES_MC'], 1.0))), 3),
}

_MODULES = [
    (('Detection.TwoStepReadout',),
     'Decay before detection; pulse decision floor; combined theorem; closed form of the resolution limit'),
    (('Detection.ColoredMatchedFilter',),
     'Matched filter and error floor for frequency-dependent noise; sensor spectrum'),
    (('Detection.NoiseCovariance',), 'Covariance condition for adding variances'),
    (('Detection.GaussianThreshold',), 'Gaussian tail, threshold errors, tail bounds'),
    (('Detection.MatchedFilter', 'Detection.FilterFloors'),
     'White noise in the time domain'),
    (('Electrothermal.ETFModel', 'Electrothermal.ETFResponsivity'),
     'Sensor model, stability, responsivity'),
    (('Electrothermal.InductiveStability',), 'Stability with inductance'),
    (('Electrothermal.EnergyResolution', 'Electrothermal.LoadResolution'),
     'Circuit equations at finite frequency; resolution limits; combined floor with load noise and its attainment'),
    (('Electrothermal.BolometricFloors', 'Electrothermal.GeneralLinkFloors'),
     'White-noise floors with link, sensor and load noise'),
    (('Detection.PoissonDiscrimination', 'Detection.PoissonFalseAlarm'), 'Photon counting'),
    (('QuantumNetwork.ReadoutRelaxationBound',), 'Definition of the average assignment error'),
    (('Detection.NEPAlgebra',), 'Predicate for adding variances'),
]

_CHAIN = ('Detection.TwoStepReadout', 'Detection.ColoredMatchedFilter',
          'Electrothermal.EnergyResolution', 'Electrothermal.LoadResolution')


def _module_rows() -> list[dict[str, str]]:
    """The modules the paper names. A renamed or removed module is an error."""
    root = Path(__file__).resolve().parents[2] / 'lean' / 'SKEFTHawking'
    for names, _ in _MODULES:
        for name in names:
            if not (root / (name.replace('.', '/') + '.lean')).is_file():
                raise FileNotFoundError(f'no Lean module {name}')
    return [{'module': ', '.join(rf'\thm{{{n}}}' for n in names), 'content': text}
            for names, text in _MODULES]


def _lines(names) -> str:
    root = Path(__file__).resolve().parents[2] / 'lean' / 'SKEFTHawking'
    return f"{sum(len((root / (n.replace('.', '/') + '.lean')).read_text().splitlines()) for n in names)}%"


SCALARS['module_lines'] = {
    'description': 'D12: lines of Lean in the modules of the module table.',
    'value': lambda: _lines([n for names, _ in _MODULES for n in names]),
}
SCALARS['chain_lines'] = {
    'description': 'D12: lines of Lean in the four modules of the frequency-domain chain.',
    'value': lambda: _lines(_CHAIN),
}

TABLES = {
    'modules': {
        'description': 'D12: Lean modules used in the paper',
        'columns': [
            Col('module', 'Module', align=r'p{0.42\textwidth}'),
            Col('content', 'Content', align=r'p{0.50\textwidth}'),
        ],
        'rows': _module_rows,
    },
    'decay_and_noise': {
        'description': 'D12: average error with decay before detection, against the larger single term',
        'columns': [
            Col('z', r'$E/2\sigma_E$', align='r'),
            Col('p', '$p$', align='r'),
            Col('det', r'$P_{\rm det}$', align='r'),
            Col('err', r'$P_e$', align='r'),
            Col('max', r'$\max(p/2,P_{\rm det})$', align='r'),
        ],
        'rows': _composite_rows,
    },
    'energy_resolution': {
        'description': 'D12: energy-resolution limit against published optical sensors',
        'columns': [
            Col('device', 'Sensor', align='l'),
            Col('floor', r'$\xi=1$', align='r'),
            Col('floor_beta', r'$\xi=1+2\beta$', align='r'),
            Col('model', 'Model', align='r'),
            Col('noise', 'Noise', align='r'),
            Col('measured', 'Pulses', align='r'),
        ],
        'rows': _resolution_rows,
    },
    'sensor_regime': {
        'description': 'D12: decision energies, load contribution and linear range of the same sensors',
        'columns': [
            Col('device', 'Sensor', align='l'),
            Col('sigma', r'$\sigma_E$ (meV)', align='r'),
            Col('e2', r'$E_{0.01}$ (meV)', align='r'),
            Col('e4', r'$E_{0.0001}$ (meV)', align='r'),
            Col('load', r'Load (\%)', align='r'),
            Col('esat', r'$E_{\rm sat}$ (eV)', align='r'),
            Col('fraction', r'$0.8\,\mathrm{eV}/E_{\rm sat}$', align='r'),
        ],
        'rows': _regime_rows,
    },
}
