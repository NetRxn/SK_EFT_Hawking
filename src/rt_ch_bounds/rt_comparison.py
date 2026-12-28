"""Classical RT vs W3 Kaul-Majumdar microscopic entropy.

Mirrors `RTCasiniHuertaBounds` Lean theorems
`rt_kaulMajumdar_gap_at_reduced_area_two`,
`rt_eq_kaulMajumdar_iff_trivial_reduced_area` (correctness-push;
its contrapositive supersedes the prior
`rt_classical_inconsistent_with_kaul_majumdar`, removed in the
2026-04-28 cross-wave strengthening pass),
`kaulMajumdar_not_H_RT`, and the W3 cross-bridge
`sen_4d_disagrees_with_kaul_majumdar`.
"""

from __future__ import annotations

import math

from src.core.formulas import log_area_to_log_radius_coefficient


def classical_rt_entropy(area: float, G_N: float) -> float:
    """Classical Ryu-Takayanagi entropy `S = A/(4 G_N)`.

    Mirrors the H_RT_Formula_Valid tracked Prop's content.
    """
    if area <= 0 or G_N <= 0:
        raise ValueError(
            f"Classical RT requires positive area and G_N, "
            f"got A = {area}, G_N = {G_N}"
        )
    return area / (4.0 * G_N)


def kaul_majumdar_entropy(area: float, G_N: float, c0: float = 0.0) -> float:
    """Phase 6a Wave 3 Kaul-Majumdar microscopic entropy.

    `S = A/(4 G_N) - (3/2) log(A/(4 G_N)) + c0`.

    Mirrors `BHEntropyMicroscopic.kaulMajumdarS`.
    """
    if area <= 0 or G_N <= 0:
        raise ValueError(
            f"Kaul-Majumdar entropy requires positive area and G_N, "
            f"got A = {area}, G_N = {G_N}"
        )
    reduced = area / (4.0 * G_N)
    return reduced - 1.5 * math.log(reduced) + c0


def rt_kaul_majumdar_gap(area: float, G_N: float) -> float:
    """Universality-failure gap: classical-RT minus W3 Kaul-Majumdar.

    Equals `(3/2) log(A/(4 G_N))`.  Vanishes only at the knife-edge case
    `A = 4 G_N` (reduced area = 1).

    Mirrors the universality-gap formula derived in
    `rt_kaulMajumdar_gap_at_reduced_area_two`: at reduced area = 2 (i.e.
    `A = 8 G_N`), the gap equals `(3/2) log 2 ≈ 1.040`.
    """
    return classical_rt_entropy(area, G_N) - kaul_majumdar_entropy(area, G_N, c0=0.0)


def sen_4d_log_coeff() -> float:
    """Sen's coefficient of ln(a) for 4D Schwarzschild, `212/45 - 3`.

    The horizon area is proportional to a^2, and the entropy counts singlet
    states per unit of mass (arXiv:1205.0971, Eq. (1.5)).
    """
    return 212.0 / 45.0 - 3.0


def kaul_majumdar_log_coeff_radius() -> float:
    """The loop-gravity coefficient of ln(a) in the same ensemble.

    -(3/2) ln(A) is -3 ln(a) per unit of area, and -2 ln(a) per unit of mass
    (arXiv:1205.0971, Eqs. (4.1)-(4.3)).
    """
    return log_area_to_log_radius_coefficient(-1.5)


SEN_KAUL_MAJUMDAR_COEFF_GAP = sen_4d_log_coeff() - kaul_majumdar_log_coeff_radius()  # 167/45
