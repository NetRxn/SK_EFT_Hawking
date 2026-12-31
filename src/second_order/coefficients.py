"""Second-Order SK-EFT: Frequency-Dependent Corrections to Dissipative Hawking Radiation.

Extends the Phase 1 first-order SK-EFT (2 free parameters: γ₁, γ₂)
to second order in the derivative expansion.

Results (from second_order_enumeration.py, validated against Phase 1 Lean):

    Order 1 (L=2): 2 transport coefficients (γ₁, γ₂)
        - ψ_a · ∂²_t ψ_r  and  ψ_a · ∂²_x ψ_r
        - Lean-verified: FirstOrderKMS → 9 coefficients reduced to 2

    Order 2 (L=3): 2 NEW transport coefficients (γ_{2,1}, γ_{2,2})
        - ψ_a · ∂³_x ψ_r      (m=0, n=3) — cubic spatial dispersion
        - ψ_a · ∂²_t ∂_x ψ_r  (m=2, n=1) — temporal-spatial damping
        - Both require broken spatial parity (odd n) → only present with
          background flow (BEC transonic configuration)
        - With parity: ZERO new coefficients at this order

    General formula: floor((N+1)/2) + 1 at order N

Legacy correction convention:
    This module implements the algebra of the historical truncated SK model,
    not a derivation of the physical KMS symmetry or damping. See #763/#766.
    Its dimensionless second-order correction is

        δ^(2)(k, ω) = [γ_{2,1} k³ + γ_{2,2} (ω/c_s)² k] / κ.

    The two normalized coefficients have units of length³/time. Under the
    strict truncated-noise assumption γ_{2,2} = -γ_{2,1}, this vanishes on
    the acoustic shell k = ω/c_s. A supplied dispersive wavenumber need not
    be on that shell. This identity does not establish a physical Hawking
    temperature shift or select a wavenumber in an inhomogeneous flow.

Lean formalization:
    SecondOrderSK.lean provides:
    - SecondOrderCoeffs, SecondOrderDissipativeCoeffs structures
    - SecondOrderKMS: T-reversal kills 2 of 4 candidate monomials
    - secondOrder_uniqueness: proven (direct from SecondOrderKMS)
    - secondOrder_count: 2 new coefficients (sorry, for Aristotle)
    - secondOrder_count_with_parity: 0 with parity (sorry, for Aristotle)

References:
    - Crossley-Glorioso-Liu, JHEP 2017 (arXiv:1511.03646)
    - Jain-Kovtun, JHEP 2024 (arXiv:2309.00511)
    - Glorioso-Liu, JHEP 2018 (arXiv:1612.07705)
"""

from dataclasses import dataclass
from typing import Optional

import numpy as np

from src.core.constants import HBAR, K_B
from src.core.formulas import hawking_temperature


# ═══════════════════════════════════════════════════════════════════
# Transport coefficient data structures
# ═══════════════════════════════════════════════════════════════════

@dataclass
class FirstOrderCoeffs:
    """First-order SK-EFT transport coefficients (Phase 1, Lean-verified).

    Physical meaning:
        gamma_1: Coefficient of ψ_a · (∂²_t - ∂²_x)ψ_r = ψ_a · □ψ_r.
            This is the "sound cone" damping — it damps the wave operator.
            Microscopically related to Beliaev damping rate.

        gamma_2: Coefficient of ψ_a · ∂²_t ψ_r.
            This is "anomalous density" damping — it breaks the (∂_t, ∂_x)
            symmetry of the wave operator. Physically related to the
            anomalous density fluctuations ⟨ψ̂ψ̂⟩.

    Constraints:
        gamma_1 ≥ 0, gamma_2 ≥ 0 (from positivity / second law)

    FDR (from FirstOrderKMS, Lean-verified via Aristotle run 270e77a0):
        In Lean coefficient labels: i₁·β = -r₂,  i₂·β = r₁+r₂
        With identification γ₁ = -r₂, γ₂ = r₁+r₂:
            i₁ = γ₁/β  (noise coefficient for ψ_a²)
            i₂ = γ₂/β  (noise coefficient for (∂_t ψ_a)²)
            i₃ = 0      (no (∂_x ψ_a)² noise at first order)
    """
    gamma_1: float  # ψ_a · □ψ_r
    gamma_2: float  # ψ_a · ∂²_t ψ_r

    def __post_init__(self):
        if self.gamma_1 < 0:
            raise ValueError(f"gamma_1 must be ≥ 0 (got {self.gamma_1})")
        if self.gamma_2 < 0:
            raise ValueError(f"gamma_2 must be ≥ 0 (got {self.gamma_2})")


@dataclass
class SecondOrderCoeffs:
    """Second-order SK-EFT transport coefficients (Phase 2, new result).

    At derivative level 3, the four candidate monomials are:
        ψ_a · ∂³_x ψ_r       (m=0, n=3) — SURVIVES (m even)
        ψ_a · ∂_t ∂²_x ψ_r   (m=1, n=2) — KILLED (m odd, T-reversal)
        ψ_a · ∂²_t ∂_x ψ_r   (m=2, n=1) — SURVIVES (m even)
        ψ_a · ∂³_t ψ_r        (m=3, n=0) — KILLED (m odd, T-reversal)

    After T-reversal: 2 surviving coefficients.
    Both have odd n → require broken spatial parity (background flow).

    Physical meaning:
        gamma_2_1: Coefficient of ψ_a · ∂³_x ψ_r.
            Cubic spatial dispersion/damping. Generates ω³ corrections
            in the dispersion relation. Analogous to third-order dispersion
            in nonlinear optics.

        gamma_2_2: Coefficient of ψ_a · ∂²_t ∂_x ψ_r.
            Flow-dependent temporal-spatial damping. Mixes time and space
            derivatives in a parity-breaking way. Generates ω²k corrections
            where k is set by the background flow gradient.

    The signs of γ_{2,1} and γ_{2,2} are NOT constrained by positivity alone
    at this order (positivity constraints at second order involve the full
    imaginary sector including first-order terms). This is an important
    difference from first order.
    """
    gamma_2_1: float  # ψ_a · ∂³_x ψ_r  (cubic spatial)
    gamma_2_2: float  # ψ_a · ∂²_t ∂_x ψ_r  (temporal-spatial)


@dataclass
class ThirdOrderCoeffs:
    """Third-order SK-EFT transport coefficients (Phase 3, new result).

    At derivative level 4, the five candidate monomials are:
        ψ_a · ∂⁴_x ψ_r       (m=0, n=4) — SURVIVES (m even)
        ψ_a · ∂_t ∂³_x ψ_r   (m=1, n=3) — KILLED (m odd, T-reversal)
        ψ_a · ∂²_t ∂²_x ψ_r  (m=2, n=2) — SURVIVES (m even)
        ψ_a · ∂³_t ∂_x ψ_r   (m=3, n=1) — KILLED (m odd, T-reversal)
        ψ_a · ∂⁴_t ψ_r        (m=4, n=0) — SURVIVES (m even)

    After T-reversal: 3 surviving coefficients.
    ALL THREE have even n → parity-preserving (exist without background flow).
    This is qualitatively different from second order where ALL monomials
    required broken parity.

    Parity alternation theorem:
        At odd EFT order N, derivative level L = N+1 is even, so
        n = L - m is always even when m is even → all monomials are
        parity-preserving. At even N, the opposite: all require broken parity.

    Physical meaning:
        gamma_3_1: Coefficient of ψ_a · ∂⁴_x ψ_r.
            Quartic spatial dispersion/damping. Mirrors the Bogoliubov
            superluminal dispersion relation ℏ²k⁴/4m². This is where the
            EFT makes contact with the microscopic UV physics.
            Generates k⁴ corrections to the damping rate.

        gamma_3_2: Coefficient of ψ_a · ∂²_t ∂²_x ψ_r.
            Mixed temporal-spatial term. Generates ω²k² cross-corrections.
            Probes the interplay between temporal evolution and spatial
            structure at the fourth-derivative level.

        gamma_3_3: Coefficient of ψ_a · ∂⁴_t ψ_r.
            Quartic temporal damping. Pure time-evolution correction.
            Generates ω⁴ corrections to the damping rate. This is the
            highest purely temporal term at this order.

    Spectral correction: δ^(3)(ω) ∝ ω⁴ — EVEN in frequency.
    (Second-order was ∝ ω³, ODD in frequency.)
    This alternation continues: odd N → even ω-power, even N → odd ω-power.

    Units: [m⁴/s] (one additional spatial derivative beyond second order).

    Lean: thirdOrder_count (Aristotle run 3eedcabb), cumulative_count_through_3
    """
    gamma_3_1: float  # ψ_a · ∂⁴_x ψ_r   (quartic spatial)
    gamma_3_2: float  # ψ_a · ∂²_t ∂²_x ψ_r  (mixed temporal-spatial)
    gamma_3_3: float  # ψ_a · ∂⁴_t ψ_r   (quartic temporal)


@dataclass
class FullCoeffs:
    """Combined first + second order transport coefficients.

    Total: 4 free parameters (2 first-order + 2 second-order).
    Through order 2, the SK-EFT for a BEC with background flow has
    4 independent dissipative transport coefficients.

    With spatial parity (no flow): only 2 (the first-order ones).
    """
    first: FirstOrderCoeffs
    second: SecondOrderCoeffs

    @property
    def n_total(self) -> int:
        """Total number of transport coefficients through second order."""
        return 4


@dataclass
class FullCoeffsThrough3:
    """Combined first + second + third order transport coefficients.

    Total: 7 free parameters (2 + 2 + 3).
    Through order 3, the SK-EFT has 7 independent dissipative transport
    coefficients. With spatial parity: 5 (2 first-order + 0 second + 3 third).

    The parity alternation theorem explains this pattern:
    - Order 1 (odd): 2 coefficients, all parity-preserving
    - Order 2 (even): 2 coefficients, all require broken parity
    - Order 3 (odd): 3 coefficients, all parity-preserving

    Lean: cumulative_count_through_3 (Aristotle run 3eedcabb)
    """
    first: FirstOrderCoeffs
    second: SecondOrderCoeffs
    third: ThirdOrderCoeffs

    @property
    def n_total(self) -> int:
        """Total number of transport coefficients through third order."""
        return 7

    @property
    def n_parity_preserving(self) -> int:
        """Coefficients that survive spatial parity (no background flow)."""
        return 5  # 2 (first) + 0 (second) + 3 (third)


# ═══════════════════════════════════════════════════════════════════
# SK action construction
# ═══════════════════════════════════════════════════════════════════

def first_order_action_re(gamma_1: float, gamma_2: float,
                          psi_a: float, dtt_psi_r: float,
                          dxx_psi_r: float) -> float:
    """Real part of the first-order SK action (dissipative response).

    L_re^(1) = γ₁ · ψ_a · (∂²_t - ∂²_x)ψ_r + γ₂ · ψ_a · ∂²_t ψ_r

    This matches firstOrderDissipativeAction in SKDoubling.lean.
    """
    return gamma_1 * psi_a * (dtt_psi_r - dxx_psi_r) + \
           gamma_2 * psi_a * dtt_psi_r


def first_order_action_im(gamma_1: float, gamma_2: float, beta: float,
                          psi_a: float, dt_psi_a: float) -> float:
    """Imaginary part of the first-order SK action (noise).

    L_im^(1) = (γ₁/β) · ψ_a² + (γ₂/β) · (∂_t ψ_a)²

    Fixed by FDR relative to L_re^(1).
    """
    return (gamma_1 / beta) * psi_a**2 + (gamma_2 / beta) * dt_psi_a**2


def second_order_action_re(gamma_2_1: float, gamma_2_2: float,
                           psi_a: float, dxxx_psi_r: float,
                           dttx_psi_r: float) -> float:
    """Real part of the second-order SK action correction.

    L_re^(2) = γ_{2,1} · ψ_a · ∂³_x ψ_r + γ_{2,2} · ψ_a · ∂²_t ∂_x ψ_r

    Both monomials break spatial parity (odd n).
    """
    return gamma_2_1 * psi_a * dxxx_psi_r + \
           gamma_2_2 * psi_a * dttx_psi_r


def third_order_action_re(gamma_3_1: float, gamma_3_2: float, gamma_3_3: float,
                          psi_a: float, dxxxx_psi_r: float,
                          dttxx_psi_r: float, dtttt_psi_r: float) -> float:
    """Real part of the third-order SK action correction.

    L_re^(3) = γ_{3,1} · ψ_a · ∂⁴_x ψ_r
             + γ_{3,2} · ψ_a · ∂²_t ∂²_x ψ_r
             + γ_{3,3} · ψ_a · ∂⁴_t ψ_r

    All three monomials are parity-PRESERVING (even n).
    This is the parity alternation: odd-order corrections exist universally.
    """
    return (gamma_3_1 * psi_a * dxxxx_psi_r +
            gamma_3_2 * psi_a * dttxx_psi_r +
            gamma_3_3 * psi_a * dtttt_psi_r)


# ═══════════════════════════════════════════════════════════════════
# Frequency-dependent corrections
# ═══════════════════════════════════════════════════════════════════

def hawking_correction_first_order(
    gamma_1: float,
    gamma_2: float,
    kappa: float,
    c_s: float,
) -> float:
    """First-order correction to the Hawking temperature.

    δ_diss = Γ_H / κ  where  Γ_H = effective damping rate at the horizon.

    This is frequency-INDEPENDENT (a constant shift in T_eff).

    Args:
        gamma_1: First transport coefficient.
        gamma_2: Second transport coefficient.
        kappa: Surface gravity of the acoustic horizon.
        c_s: Sound speed at the horizon.

    Returns:
        δ_diss (dimensionless correction to T_H).
    """
    from src.core.formulas import first_order_correction
    k_H = kappa / c_s
    Gamma_H = (gamma_1 + gamma_2) * k_H**2
    return first_order_correction(Gamma_H, kappa)


def hawking_correction_second_order(
    omega: float | np.ndarray,
    coeffs: FullCoeffs,
    kappa: float,
    c_s: float,
    v_gradient: float | None = None,
    *,
    k: float | np.ndarray | None = None,
) -> float | np.ndarray:
    """Dimensionless second-order correction in the legacy SK convention.

    δ^(2) = [γ_{2,1} k³ + γ_{2,2} (ω/c_s)² k] / κ,
    with the normalized coefficients in length³/time. The acoustic default
    k = ω/c_s recovers the conditional on-shell cancellation when
    γ_{2,2} = -γ_{2,1} (the strict truncated-noise model).

    Args:
        omega: Frequency in the canonical damping convention (1/time).
        coeffs: Full first + second order transport coefficients.
        kappa: Surface gravity (1/time).
        c_s: Sound speed (length/time).
        v_gradient: Retained for compatibility with existing callers. It is
            not a mode wavenumber and does not enter this correction directly.
        k: Optional signed mode wavenumber (1/length), e.g. from a specified
            dispersive branch. Default is the acoustic value ω/c_s. This
            function does not solve the moving-fluid dispersion relation.

    Returns:
        Dimensionless δ^(2) in the legacy convention, not a validated
        microscopic prediction (see #763/#766).
    """
    from src.core.formulas import second_order_correction

    if k is None:
        k = omega / c_s
    return second_order_correction(
        k, omega, c_s, coeffs.second.gamma_2_1, coeffs.second.gamma_2_2, kappa
    )


def hawking_correction_third_order(
    omega: float | np.ndarray,
    coeffs: FullCoeffsThrough3,
    kappa: float,
    c_s: float,
) -> float | np.ndarray:
    """Third-order correction to the Hawking spectrum (frequency-dependent).

    δ^(3)(ω) = γ_{3,1} · (ω/κ)⁴ · (κ/c_s)⁴ / κ
             + γ_{3,2} · (ω/κ)² · (ω/κ)² · (κ/c_s)² · (κ/c_s)² / κ
             + γ_{3,3} · (ω/κ)⁴ / κ

    More precisely, on-shell (k = ω/c_s):
    δ^(3)(ω) = [γ_{3,1}·k⁴ + γ_{3,2}·ω²k²/c_s² + γ_{3,3}·ω⁴/c_s⁴] / κ

    Key physics:
    1. The correction is ∝ ω⁴ — EVEN in frequency (unlike odd ω³ at N=2)
    2. Parity-preserving: exists without background flow
    3. The γ_{3,1} term has the same k⁴ structure as Bogoliubov dispersion

    Args:
        omega: Mode frequency (or array).
        coeffs: Full transport coefficients through third order.
        kappa: Surface gravity.
        c_s: Sound speed at horizon.

    Returns:
        δ^(3)(ω) — the frequency-dependent third-order correction.
    """
    k = omega / c_s  # on-shell acoustic wavenumber

    Gamma_3 = (coeffs.third.gamma_3_1 * k**4 +
               coeffs.third.gamma_3_2 * (omega**2 * k**2 / c_s**2) +
               coeffs.third.gamma_3_3 * (omega**4 / c_s**4))

    return Gamma_3 / kappa


def effective_temperature(
    omega: float | np.ndarray,
    coeffs: FullCoeffs,
    kappa: float,
    c_s: float,
    v_gradient: float | None = None,
    *,
    k: float | np.ndarray | None = None,
) -> float | np.ndarray:
    """Legacy effective-temperature expression through second order.

    T_eff(ω) = T_H · [1 + δ_diss + δ^(2)(ω)]

    Args:
        omega: Mode frequency (or array).
        coeffs: Full transport coefficients through second order.
        kappa: Surface gravity.
        c_s: Sound speed at horizon.
        v_gradient: Retained for compatibility; not a mode wavenumber.
        k: Optional signed mode wavenumber; defaults to ω/c_s.

    Returns:
        T_eff(ω) for each frequency.
    """
    T_H = kappa / (2 * np.pi)  # Natural units (ℏ=k_B=1); see formulas.hawking_temperature for SI

    # First-order correction (constant)
    delta_1 = hawking_correction_first_order(
        coeffs.first.gamma_1, coeffs.first.gamma_2, kappa, c_s)

    # Second-order correction (frequency-dependent)
    delta_2 = hawking_correction_second_order(
        omega, coeffs, kappa, c_s, v_gradient, k=k)

    return T_H * (1 + delta_1 + delta_2)


# ═══════════════════════════════════════════════════════════════════
# Spectral distortion analysis
# ═══════════════════════════════════════════════════════════════════

def planck_spectrum(omega: np.ndarray, T: float | np.ndarray) -> np.ndarray:
    """Planck (Bose-Einstein) spectrum. Delegates to canonical formulas.planck_occupation."""
    from src.core.formulas import planck_occupation
    return planck_occupation(omega, T)


def spectral_distortion(
    omega: np.ndarray,
    coeffs: FullCoeffs,
    kappa: float,
    c_s: float,
    v_gradient: float | None = None,
    *,
    k: float | np.ndarray | None = None,
) -> np.ndarray:
    """Compute the spectral distortion relative to a perfect Planck spectrum.

    The distortion is defined as:
        Δn(ω) / n_Planck(ω) = [n_actual(ω) - n_Planck(ω, T_H)] / n_Planck(ω, T_H)

    This compares Planck occupations using the legacy effective-temperature
    expression, not a microscopic calculation of the emitted spectrum.
    A constant first-order temperature shift itself changes the occupation
    in a frequency-dependent way. A nonzero second-order term can further
    change that shape.

    Args:
        omega: Frequency array (positive values, in units where ℏ = 1).
        coeffs: Full transport coefficients.
        kappa: Surface gravity.
        c_s: Sound speed at horizon.
        v_gradient: Retained for compatibility; not a mode wavenumber.
        k: Optional signed mode wavenumber; defaults to ω/c_s.

    Returns:
        Relative spectral distortion array.
    """
    T_H = kappa / (2 * np.pi)  # Natural units (ℏ=k_B=1); see formulas.hawking_temperature for SI
    T_eff = effective_temperature(omega, coeffs, kappa, c_s, v_gradient, k=k)

    n_planck = planck_spectrum(omega, T_H)
    n_actual = planck_spectrum(omega, T_eff)

    return (n_actual - n_planck) / n_planck


# ═══════════════════════════════════════════════════════════════════
# Experimental parameter sets (extending Phase 1)
# ═══════════════════════════════════════════════════════════════════

def estimate_second_order_coeffs_beliaev(
    n: float,
    a_s: float,
    m: float,
    c_s: float,
    kappa: float,
) -> SecondOrderCoeffs:
    """Estimate second-order transport coefficients from Beliaev damping theory.

    The first-order coefficients are related to the Beliaev damping rate:
        γ_Bel = √(n·a_s³) · κ² / c_s

    At second order, dimensional analysis and the derivative structure give:
        γ_{2,1} ~ γ_Bel · (ξ/c_s)  [one extra ∂_x → one power of 1/c_s]
        γ_{2,2} ~ γ_Bel · (ξ/c_s)  [one extra ∂_t∂_x → similar scaling]

    where ξ = ℏ/(m·c_s) is the healing length.

    CAVEAT: These are order-of-magnitude estimates. The exact numerical
    prefactors require a microscopic UV matching calculation (Bogoliubov theory
    → SK-EFT coefficients). This is a direction for future work.

    Args:
        n: Condensate density (1/length in 1D, 1/length³ in 3D).
        a_s: s-wave scattering length.
        m: Atomic mass.
        c_s: Sound speed.
        kappa: Surface gravity.

    Returns:
        Estimated second-order coefficients.
    """
    xi = HBAR / (m * c_s)  # healing length

    # Beliaev damping rate
    gas_param = n * a_s**3  # dimensionless gas parameter (1D analog)
    gamma_bel = np.sqrt(gas_param) * kappa**2 / c_s

    # Second-order coefficients (dimensional estimate)
    # Extra derivative → extra factor of ξ/c_s ~ 1/Λ_UV
    suppression = xi / c_s  # ~ 1/Λ_UV, the EFT expansion parameter

    gamma_2_1 = gamma_bel * suppression  # order-of-magnitude
    gamma_2_2 = gamma_bel * suppression  # order-of-magnitude

    return SecondOrderCoeffs(gamma_2_1=gamma_2_1, gamma_2_2=gamma_2_2)
