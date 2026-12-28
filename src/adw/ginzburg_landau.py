"""Ginzburg-Landau Phase Classification for ADW Tetrad Condensation, and the
G/G_c phase diagram. The ordering of the phases rests on an assumed rule for
anisotropic tetrads: each condensed direction adds a quarter of V_eff(C).

The rule follows from neither ADW interaction. V_eff(C) treats C as a mass gap,
a single number, and does not say what an anisotropic tetrad costs. With the rule
the isotropic B-phase is lowest whenever V_eff has a negative minimum, so the
ordering is an input of this module and not a result.

A four-fermion interaction with a tetrad that multiplies the kinetic term does fix
the cost of a shape, V(e) = tr(e^T e)/(8G) - (b/2) <log |p e|^2>, with the average
over directions p. By Jensen's inequality the isotropic shape is then the lowest at
every G. That model has no critical coupling (KineticTetradPotential.lean), so it
does not support the G/G_c dependence computed here.

Extends the ADW/He-3 structural analogy from qualitative to quantitative
by computing the Ginzburg-Landau beta_i analogs for the tetrad effective
potential and classifying ADW phases by analogy to He-3 A-phase and B-phase.

The physics:
In He-3 superfluid, the order parameter is a complex 3x3 matrix A_{ai}
(spin x orbital), and the GL free energy contains five quartic invariants
{beta_1, ..., beta_5}. Different values of the beta_i select different
ground states: the isotropic B-phase (BW state) or the anisotropic
A-phase (ABM state) with gap nodes.

For the ADW tetrad e^a_mu (4x4 real matrix), the analogous GL expansion
near the critical coupling G_c is:

    F_GL = (alpha(G) / 8) * Tr(e e^T) + sum_i beta_i * I_i(e)

where I_i are invariant polynomials under SO(3,1) x GL(4), and the
coefficients alpha, beta_i are computed by expanding V_eff(C) from the
Coleman-Weinberg potential around the critical point.

Phase classification:
    - "B-phase" (isotropic): e^a_mu = C * delta^a_mu (all gaps equal)
      Analogous to He-3 B (Balian-Werthamer state)
    - "A-phase" (anisotropic): e^a_mu has gap nodes in some directions
      Analogous to He-3 A (Anderson-Brinkman-Morel state)
    - "Polar" phase: one direction condensed, three gapped

No Lean theorem covers this module.
"""

from dataclasses import dataclass, field
from enum import Enum
import numpy as np

from src.core.formulas import (
    adw_critical_coupling as critical_coupling,
    adw_curvature_at_origin as curvature_at_origin,
)
from src.adw.gap_equation import (
    GapEquationParams,
    solve_gap_equation,
)
from src.adw.hubbard_stratonovich import TetradField


# ═══════════════════════════════════════════════════════════════════
# Data Structures
# ═══════════════════════════════════════════════════════════════════


@dataclass
class GLCoefficients:
    """Ginzburg-Landau coefficients for the tetrad free energy.

    F_GL = (alpha / 8) * Tr(e e^T) + sum_i beta_i * I_i(e)

    For e = C * 1 this is the small-C expansion (alpha / 2) C^2 + beta_eff C^4 of V_eff(C).

    The alpha coefficient changes sign at G = G_c (onset of condensation).
    The beta_i are quartic coefficients controlling the ground state structure.

    Attributes:
        alpha: Quadratic coefficient (changes sign at G_c)
        beta_1: Coefficient of I_1 = |Tr(e e^T)|^2
        beta_2: Coefficient of I_2 = Tr(e e^dag e e^dag)
        beta_3: Coefficient of I_3 = Tr(e e^T (e e^T)*)
        beta_4: Coefficient of I_4 = Tr((e^dag e)^2)
        beta_5: Coefficient of I_5 = (Tr(e e^dag))^2
        T_c_analog: Critical "temperature" analog (G_c)
        G: ADW coupling constant
        Lambda: UV cutoff
        N_f: Number of Dirac fermion species
    """
    alpha: float
    beta_1: float
    beta_2: float
    beta_3: float
    beta_4: float
    beta_5: float
    T_c_analog: float
    G: float
    Lambda: float
    N_f: int


@dataclass
class InvariantPolynomial:
    """An SO(3,1) x GL(4) invariant polynomial of the tetrad.

    Attributes:
        name: Short identifier (I_1 through I_5)
        expression: Mathematical expression as string
        value_B_phase: Value for the B-phase ansatz (e = C * delta)
        value_A_phase: Value for the A-phase ansatz (anisotropic)
    """
    name: str
    expression: str
    value_B_phase: float
    value_A_phase: float


class GLPhaseType(Enum):
    """Classification of Ginzburg-Landau phases."""
    B_PHASE = "B_phase"        # Isotropic: e = C * delta
    A_PHASE = "A_phase"        # Anisotropic with gap nodes
    POLAR = "polar"            # One direction condensed
    PLANAR = "planar"          # Two directions condensed
    PRE_GEOMETRIC = "pre_geometric"  # e = 0


@dataclass
class PhaseClassification:
    """Classification of a GL phase.

    Attributes:
        phase_name: Name of the phase
        phase_type: GLPhaseType enum value
        order_parameter_structure: Description of the tetrad structure
        free_energy: GL free energy at this phase
        is_ground_state: Whether this is the global minimum
        he3_analog: Name of the analogous He-3 phase
    """
    phase_name: str
    phase_type: GLPhaseType
    order_parameter_structure: str
    free_energy: float
    is_ground_state: bool
    he3_analog: str


@dataclass
class GLPhaseDiagram:
    """Phase diagram as a function of coupling G/G_c.

    Attributes:
        coupling_ratios: Array of G/G_c values
        phase_boundaries: List of (ratio, from_phase, to_phase) transitions
        ground_state_sequence: List of (ratio_range, phase_type) pairs
        alpha_values: GL alpha coefficient at each coupling
        free_energies_B: B-phase free energy at each coupling
        free_energies_A: A-phase free energy at each coupling
        free_energies_polar: Polar phase free energy at each coupling
    """
    coupling_ratios: np.ndarray
    phase_boundaries: list[tuple[float, str, str]]
    ground_state_sequence: list[tuple[tuple[float, float], GLPhaseType]]
    alpha_values: np.ndarray
    free_energies_B: np.ndarray
    free_energies_A: np.ndarray
    free_energies_polar: np.ndarray


@dataclass
class He3Comparison:
    """Comparison between ADW tetrad and He-3 superfluid.

    Attributes:
        adw_quantity: The ADW quantity or concept
        he3_analog: The analogous He-3 quantity
        structural_match: Whether the analogy is structurally exact
        note: Additional detail on the comparison
    """
    adw_quantity: str
    he3_analog: str
    structural_match: bool
    note: str


@dataclass
class FluctuationCorrection:
    """One-loop fluctuation corrections to the GL beta_i coefficients.

    In He-3, spin fluctuations near a ferromagnetic instability
    (Brinkman-Anderson-Morel mechanism) enhance beta_2 and beta_4
    relative to beta_1, shifting the ground state from B-phase to A-phase.

    In ADW, the analogous fluctuations are Gaussian tetrad/graviton
    fluctuations near the condensation transition. The one-loop correction:
        delta_beta_i ~ (N_f / (4 pi^2)) * Lambda^{-2} * f_i(G/G_c)
    where f_i are dimensionless functions depending on the invariant structure.

    The f_i used here are assumed positive functions, not derived ones, so an
    unchanged phase order is a consequence of that choice.

    Attributes:
        beta_i_bare: Mean-field beta_i values [beta_1,...,beta_5]
        beta_i_corrected: Beta_i with fluctuation corrections
        correction_magnitude: Relative change ||delta_beta|| / ||beta||
        a_phase_stabilized: Whether the correction favors A-phase
        mechanism: Description of the fluctuation mechanism
    """
    beta_i_bare: list[float]
    beta_i_corrected: list[float]
    correction_magnitude: float
    a_phase_stabilized: bool
    mechanism: str


# ═══════════════════════════════════════════════════════════════════
# Invariant Polynomials
# ═══════════════════════════════════════════════════════════════════


def _eval_invariant_I1(e: np.ndarray) -> float:
    """I_1 = |Tr(e e^T)|^2.

    For real e, e^T = e^dag, so I_1 = (Tr(e e^T))^2.
    """
    return float(np.trace(e @ e.T)) ** 2


def _eval_invariant_I2(e: np.ndarray) -> float:
    """I_2 = Tr(e e^dag e e^dag) = Tr((e e^T)^2) for real e."""
    eet = e @ e.T
    return float(np.trace(eet @ eet))


def _eval_invariant_I3(e: np.ndarray) -> float:
    """I_3 = Tr(e e^T (e e^T)*) = Tr((e e^T)^2) for real e.

    For real tetrad, I_3 = I_2. This degeneracy is the real-field
    simplification; in He-3 (complex A_{ai}) they are independent.
    """
    eet = e @ e.T
    return float(np.trace(eet @ eet))


def _eval_invariant_I4(e: np.ndarray) -> float:
    """I_4 = Tr((e^dag e)^2) = Tr((e^T e)^2) for real e."""
    ete = e.T @ e
    return float(np.trace(ete @ ete))


def _eval_invariant_I5(e: np.ndarray) -> float:
    """I_5 = (Tr(e e^dag))^2 = (Tr(e e^T))^2 for real e.

    For real tetrad, I_5 = I_1. This is a second real-field degeneracy.
    """
    return float(np.trace(e @ e.T)) ** 2


def _b_phase_tetrad(C: float) -> np.ndarray:
    """Isotropic B-phase ansatz: e^a_mu = C * delta^a_mu."""
    return C * np.eye(4)


def _a_phase_tetrad(C: float) -> np.ndarray:
    """Anisotropic A-phase ansatz: gap node in one direction.

    e^a_mu = C * diag(1, 1, 1, 0) — temporal direction condensed,
    one spatial direction has zero gap.

    In He-3, the A-phase (ABM state) has an axial gap node:
    A_{ai} = Delta * d_hat_a (m_hat + i n_hat)_i
    The ADW analog has one eigenvalue of the tetrad matrix vanishing.
    """
    return C * np.diag([1.0, 1.0, 1.0, 0.0])


def _polar_phase_tetrad(C: float) -> np.ndarray:
    """Polar phase ansatz: two directions have zero gap.

    e^a_mu = C * diag(1, 1, 0, 0)

    In He-3, the polar phase has a line node (equatorial plane).
    """
    return C * np.diag([1.0, 1.0, 0.0, 0.0])


def _planar_phase_tetrad(C: float) -> np.ndarray:
    """Planar phase ansatz — DEGENERATE with A-phase in diagonal approximation.

    In He-3, the planar phase has off-diagonal structure
    A_{ai} = Delta * (delta_{ai} - d_hat_a d_hat_i) that distinguishes it
    from A-phase. In the diagonal GL approximation used here, both reduce
    to diag(1,1,1,0), making the planar phase indistinguishable from A-phase.
    A proper distinction requires the full off-diagonal GL coefficients.
    """
    return C * np.diag([1.0, 1.0, 1.0, 0.0])


def invariant_polynomials() -> list[InvariantPolynomial]:
    """Enumerate the five quartic invariant polynomials under SO(3,1) x GL(4).

    For the 4x4 real tetrad e^a_mu, the independent quartic invariants
    reduce to three (I_2 = I_3, I_1 = I_5 for real fields). We keep
    all five for structural comparison with the He-3 complex case.

    Returns:
        List of 5 InvariantPolynomial objects with values for B and A phases.
    """
    C = 1.0  # Reference magnitude

    e_B = _b_phase_tetrad(C)
    e_A = _a_phase_tetrad(C)

    return [
        InvariantPolynomial(
            name="I_1",
            expression="|Tr(e e^T)|^2",
            value_B_phase=_eval_invariant_I1(e_B),
            value_A_phase=_eval_invariant_I1(e_A),
        ),
        InvariantPolynomial(
            name="I_2",
            expression="Tr(e e^dag e e^dag)",
            value_B_phase=_eval_invariant_I2(e_B),
            value_A_phase=_eval_invariant_I2(e_A),
        ),
        InvariantPolynomial(
            name="I_3",
            expression="Tr(e e^T (e e^T)*)",
            value_B_phase=_eval_invariant_I3(e_B),
            value_A_phase=_eval_invariant_I3(e_A),
        ),
        InvariantPolynomial(
            name="I_4",
            expression="Tr((e^dag e)^2)",
            value_B_phase=_eval_invariant_I4(e_B),
            value_A_phase=_eval_invariant_I4(e_A),
        ),
        InvariantPolynomial(
            name="I_5",
            expression="(Tr(e e^dag))^2",
            value_B_phase=_eval_invariant_I5(e_B),
            value_A_phase=_eval_invariant_I5(e_A),
        ),
    ]


# ═══════════════════════════════════════════════════════════════════
# GL Coefficient Computation
# ═══════════════════════════════════════════════════════════════════


def compute_gl_coefficients(G: float, Lambda: float, N_f: int) -> GLCoefficients:
    """Compute Ginzburg-Landau coefficients from the Coleman-Weinberg potential.

    The effective potential V_eff(C) is expanded near C = 0:
        V_eff = (1/2) alpha * C^2 + beta_eff * C^4 + ...

    The quadratic coefficient:
        alpha = 1/G - N_f Lambda^2 / (8 pi^2) = 1/G - 1/G_c

    The quartic coefficient runs logarithmically with C. For the Coleman-Weinberg potential:

        V_eff(C) = C^2/(2G) - (N_f/32pi^2)[Lambda^2 C^2 + Lambda^4 ln(1 + C^2/Lambda^2)
                                           - C^4 ln(1 + Lambda^2/C^2)]

    Expanding for C << Lambda:

        V_eff ~ (alpha/2) C^2 + (N_f / 32 pi^2) C^4 [ln(Lambda^2/C^2) + 1/2]

    The quartic part has logarithmic running, so we evaluate the effective
    beta at the condensation scale C ~ C_min.

    Distribution among the five invariants:
    The Coleman-Weinberg potential is a function of |det(e)|^(1/4) = C,
    which for the isotropic ansatz e = C * delta gives:
        Tr(e e^T) = 4 C^2
        All quartic invariants are polynomials in C^2

    V_eff(C) is a function of one number. It fixes only the sum of the quartic terms
    at e = C * delta, which must be beta_eff C^4. The distribution below over the five
    invariants is a convention for general tetrads, not a derivation.

    Args:
        G: ADW coupling constant
        Lambda: UV cutoff
        N_f: Number of Dirac fermion species

    Returns:
        GLCoefficients with the computed values.
    """
    G_c = critical_coupling(Lambda, N_f)

    # Quadratic coefficient: changes sign at G = G_c
    # alpha = d^2 V_eff / dC^2 |_{C=0} = 1/G - N_f Lambda^2 / (8 pi^2)
    alpha = curvature_at_origin(G, Lambda, N_f)

    # Coefficient of C^4 in the small-C expansion. It runs logarithmically with C, so it is
    # evaluated at C = 0.1 Lambda. That scale is a convention; the sign and the ratios
    # between the invariants do not depend on it.
    C_eval = 0.1 * Lambda
    beta_eff = N_f / (32.0 * np.pi**2) * (np.log((Lambda / C_eval)**2) + 0.5)

    # Distribution among invariants. For the real tetrad only 3 are independent
    # (I_1 = I_5, I_2 = I_3). At e = C * 1, I_1 = I_5 = 16 C^4 and I_2 = I_3 = I_4 = 4 C^4.
    # Each invariant carries one fifth of beta_eff C^4 there, so that the five terms add up
    # to it. The equal shares are a convention.
    #
    # With this convention and n condensed directions the truncated form is
    #   F = (alpha n / 8) C^2 + beta_eff n (n + 6) C^4 / 40,
    # with minimum -5 alpha^2 n / (32 beta_eff (n + 6)). That is lowest at n = 4, but the
    # convention decides it: with I_1 and I_5 alone all n would be degenerate. The phase
    # energies come from the assumed rule (n / 4) V_eff(C) of `_full_cw_free_energy` instead.
    share = beta_eff / 5.0
    beta_1 = share / 16.0      # Coefficient of I_1 = (Tr(e e^T))^2
    beta_2 = share / 4.0       # Coefficient of I_2 = Tr((e e^T)^2)
    beta_3 = beta_2            # I_3 = I_2 for real fields
    beta_4 = share / 4.0       # Coefficient of I_4 = Tr((e^T e)^2)
    beta_5 = beta_1            # I_5 = I_1 for real fields

    return GLCoefficients(
        alpha=alpha,
        beta_1=beta_1,
        beta_2=beta_2,
        beta_3=beta_3,
        beta_4=beta_4,
        beta_5=beta_5,
        T_c_analog=G_c,
        G=G,
        Lambda=Lambda,
        N_f=N_f,
    )


# ═══════════════════════════════════════════════════════════════════
# Phase Classification
# ═══════════════════════════════════════════════════════════════════


def _full_cw_free_energy(G: float, Lambda: float, N_f: int,
                          n_condensed: int) -> float:
    """Full Coleman-Weinberg free energy minimized for a given phase ansatz.

    Goes beyond the GL truncation to use the exact V_eff(C), evaluated
    for the ansatz e = C * diag(1,...,1,0,...,0) with n_condensed
    nonzero entries.

    Assumed rule for n condensed directions, each at scale C:
        V = (n / 4) * V_eff(C)

    The factor makes the isotropic case n = 4 equal to V_eff(C). For n < 4 the rule is
    not derived (see the module docstring), and it alone sets the order of the phases.

    Args:
        G: ADW coupling
        Lambda: UV cutoff
        N_f: Number of Dirac fermion species
        n_condensed: Number of condensed directions

    Returns:
        Minimized free energy for this ansatz.
    """
    n = n_condensed
    if n == 0:
        return 0.0

    params = GapEquationParams(G=G, Lambda=Lambda, N_f=N_f)
    return n / 4.0 * float(solve_gap_equation(params).global_minimum.V_eff)


def classify_gl_phases(coefficients: GLCoefficients) -> list[PhaseClassification]:
    """Classify GL phases and determine the ground state.

    Evaluates the free energy for each phase ansatz using both the
    GL approximation and the full CW potential, then determines which
    phase is the ground state.

    Under the assumed rule of `_full_cw_free_energy` the B-phase (isotropic) is
    the lowest whenever V_eff has a negative minimum. This is an input of the
    model, not a comparison derived from an interaction.

    Args:
        coefficients: GL coefficients from compute_gl_coefficients

    Returns:
        List of PhaseClassification for each phase.
    """
    G = coefficients.G
    Lambda = coefficients.Lambda
    N_f = coefficients.N_f
    alpha = coefficients.alpha

    # Effective quartic coefficient for GL comparison
    beta_eff = coefficients.beta_2  # Representative quartic scale

    # Compute free energies using full CW potential
    f_B = _full_cw_free_energy(G, Lambda, N_f, 4)
    f_A = _full_cw_free_energy(G, Lambda, N_f, 3)
    f_polar = _full_cw_free_energy(G, Lambda, N_f, 2)
    f_planar = f_A  # Degenerate with A-phase in diagonal approximation (see _planar_phase_tetrad)

    # Pre-geometric phase: F = 0 always
    f_pre = 0.0

    # Determine ground state
    # When all free energies are zero (G < G_c, no condensation), the
    # pre-geometric phase is the ground state by definition.
    min_condensed = min(f_B, f_A, f_polar)
    if min_condensed < -1e-15:
        # A condensed phase has lower energy than pre-geometric
        if f_B <= f_A and f_B <= f_polar:
            ground_state_type = GLPhaseType.B_PHASE
        elif f_A <= f_polar:
            ground_state_type = GLPhaseType.A_PHASE
        else:
            ground_state_type = GLPhaseType.POLAR
    else:
        # No condensation: pre-geometric wins
        ground_state_type = GLPhaseType.PRE_GEOMETRIC

    phases = [
        PhaseClassification(
            phase_name="B-phase (isotropic)",
            phase_type=GLPhaseType.B_PHASE,
            order_parameter_structure="e^a_mu = C * delta^a_mu (all 4 directions equal)",
            free_energy=f_B,
            is_ground_state=(ground_state_type == GLPhaseType.B_PHASE),
            he3_analog="He-3 B (Balian-Werthamer): isotropic gap, time-reversal invariant",
        ),
        PhaseClassification(
            phase_name="A-phase (anisotropic)",
            phase_type=GLPhaseType.A_PHASE,
            order_parameter_structure="e^a_mu = C * diag(1,1,1,0) (one gap node)",
            free_energy=f_A,
            is_ground_state=(ground_state_type == GLPhaseType.A_PHASE),
            he3_analog="He-3 A (Anderson-Brinkman-Morel): axial gap node, chiral",
        ),
        PhaseClassification(
            phase_name="Polar phase",
            phase_type=GLPhaseType.POLAR,
            order_parameter_structure="e^a_mu = C * diag(1,1,0,0) (two gap nodes)",
            free_energy=f_polar,
            is_ground_state=(ground_state_type == GLPhaseType.POLAR),
            he3_analog="He-3 polar: equatorial line node, non-chiral",
        ),
        PhaseClassification(
            phase_name="Pre-geometric",
            phase_type=GLPhaseType.PRE_GEOMETRIC,
            order_parameter_structure="e^a_mu = 0 (no condensation)",
            free_energy=f_pre,
            is_ground_state=(ground_state_type == GLPhaseType.PRE_GEOMETRIC),
            he3_analog="Normal state (no Cooper pairing)",
        ),
    ]

    return phases


# ═══════════════════════════════════════════════════════════════════
# Phase Diagram
# ═══════════════════════════════════════════════════════════════════


def compute_phase_diagram(Lambda: float, N_f: int,
                           n_points: int = 50) -> GLPhaseDiagram:
    """Compute the GL phase diagram as a function of G/G_c.

    Scans the coupling ratio from below G_c (pre-geometric) to well
    above G_c (condensed), computing the ground state at each point.

    The result: for G < G_c, the pre-geometric phase wins (alpha > 0).
    For G > G_c, the B-phase (isotropic) is the lowest by the assumed rule of
    `_full_cw_free_energy`.

    Args:
        Lambda: UV cutoff
        N_f: Number of Dirac fermion species
        n_points: Number of coupling values to scan

    Returns:
        GLPhaseDiagram with phase boundaries and ground state sequence.
    """
    G_c = critical_coupling(Lambda, N_f)

    # Scan from 0.5 G_c to 5.0 G_c
    ratios = np.linspace(0.5, 5.0, n_points)
    alpha_vals = np.zeros(n_points)
    f_B_vals = np.zeros(n_points)
    f_A_vals = np.zeros(n_points)
    f_polar_vals = np.zeros(n_points)

    for i, ratio in enumerate(ratios):
        G = ratio * G_c
        coeffs = compute_gl_coefficients(G, Lambda, N_f)
        alpha_vals[i] = coeffs.alpha

        f_B_vals[i] = _full_cw_free_energy(G, Lambda, N_f, 4)
        f_A_vals[i] = _full_cw_free_energy(G, Lambda, N_f, 3)
        f_polar_vals[i] = _full_cw_free_energy(G, Lambda, N_f, 2)

    # Find phase boundary: where alpha changes sign (ratio = 1)
    # The pre-geometric -> B-phase transition occurs at G/G_c = 1
    boundaries = [(1.0, "pre_geometric", "B_phase")]

    # Ground state sequence
    ground_states: list[tuple[tuple[float, float], GLPhaseType]] = [
        ((0.5, 1.0), GLPhaseType.PRE_GEOMETRIC),
        ((1.0, 5.0), GLPhaseType.B_PHASE),
    ]

    return GLPhaseDiagram(
        coupling_ratios=ratios,
        phase_boundaries=boundaries,
        ground_state_sequence=ground_states,
        alpha_values=alpha_vals,
        free_energies_B=f_B_vals,
        free_energies_A=f_A_vals,
        free_energies_polar=f_polar_vals,
    )


# ═══════════════════════════════════════════════════════════════════
# He-3 Comparison
# ═══════════════════════════════════════════════════════════════════


def he3_comparison() -> list[He3Comparison]:
    """Enumerate structural comparisons between ADW tetrad and He-3 superfluid.

    The analogy is structural (same mathematical framework) but the
    physical contexts differ: He-3 is a non-relativistic superfluid
    while ADW involves relativistic fermion condensation.

    Key structural matches:
    - Order parameter matrix (3x3 complex in He-3, 4x4 real in ADW)
    - Symmetry breaking pattern (SO(3)_L x SO(3)_S -> SO(3)_J in He-3,
      SO(3,1)_c x SO(3,1)_s -> SO(3,1)_J in ADW)
    - GL expansion with quartic invariants
    - Multiple competing phases (A, B, polar, ...)
    - Ground state selection by beta_i coefficients

    Key differences:
    - He-3 is complex (allows A-phase chirality), ADW is real
    - He-3 has weak-coupling (BCS) and strong-coupling (Bose) limits;
      ADW has only mean-field (no lattice Monte Carlo yet)
    - He-3 A-phase is stabilized by strong-coupling feedback (spin fluctuations);
      no analogous mechanism identified for ADW

    Returns:
        List of He3Comparison entries.
    """
    return [
        He3Comparison(
            adw_quantity="Order parameter e^a_mu (4x4 real)",
            he3_analog="A_{ai} (3x3 complex, spin x orbital)",
            structural_match=True,
            note=(
                "Both are matrix-valued order parameters. ADW is real "
                "because the tetrad maps real spacetime vectors to real "
                "internal Lorentz vectors. He-3 is complex because "
                "Cooper pairs carry relative orbital angular momentum."
            ),
        ),
        He3Comparison(
            adw_quantity="SO(3,1)_c x SO(3,1)_s -> SO(3,1)_J",
            he3_analog="SO(3)_L x SO(3)_S x U(1) -> SO(3)_J",
            structural_match=True,
            note=(
                "Same structure: product of spatial and internal symmetry "
                "broken to the diagonal (joint) subgroup. ADW additionally "
                "has Lorentz boosts (non-compact generators)."
            ),
        ),
        He3Comparison(
            adw_quantity="GL beta_i from Coleman-Weinberg potential",
            he3_analog="GL beta_i from BCS pairing interaction",
            structural_match=True,
            note=(
                "Both use a quartic expansion of the effective potential near "
                "T_c (or G_c), with the CW potential in the role of the BCS "
                "free energy. The BCS beta_i are derived. The CW potential "
                "fixes one quartic number, and its distribution over the five "
                "invariants is a convention."
            ),
        ),
        He3Comparison(
            adw_quantity="B-phase: e = C * delta (isotropic, ground state)",
            he3_analog="B-phase: A_{ai} = Delta * R_{ai} (isotropic, ground state at P=0)",
            structural_match=True,
            note=(
                "In He-3 the isotropic phase is the weak-coupling ground state. "
                "In this module the same order is an assumption about "
                "anisotropic tetrads, not a result."
            ),
        ),
        He3Comparison(
            adw_quantity="A-phase: e = C * diag(1,1,1,0) (anisotropic)",
            he3_analog="A-phase: A_{ai} = Delta * d_a (m+in)_i (axial node)",
            structural_match=False,
            note=(
                "Structural mismatch: He-3 A-phase is stabilized by "
                "strong-coupling spin fluctuation feedback (Rainer-Serene "
                "1976). No analogous feedback mechanism identified for "
                "ADW. The real tetrad also lacks the chirality of the "
                "complex He-3 A-phase."
            ),
        ),
        He3Comparison(
            adw_quantity="Graviton = Higgs boson of tetrad SSB",
            he3_analog="Higgs mode in B-phase (amplitude oscillation of Delta)",
            structural_match=True,
            note=(
                "Both systems have Higgs-type modes from the radial "
                "oscillation of the order parameter magnitude. In ADW, "
                "the massless spin-2 graviton arises as a specific Higgs "
                "mode; in He-3, the Higgs mode is massive."
            ),
        ),
        He3Comparison(
            adw_quantity="6 NG modes absorbed by spin connection",
            he3_analog="18 NG modes (spin waves, orbital waves, phase mode)",
            structural_match=True,
            note=(
                "Both systems have NG modes from broken continuous "
                "symmetries, absorbed by gauge fields. In He-3, the "
                "phase mode couples to the electromagnetic field; in ADW, "
                "the NG modes couple to the spin connection."
            ),
        ),
        He3Comparison(
            adw_quantity="Vestigial metric phase (<e>=0, <ee>!=0)",
            he3_analog="Nematic order in spin-triplet systems",
            structural_match=True,
            note=(
                "Both involve a bilinear order parameter surviving while "
                "the fundamental order parameter disorders. Volovik (2024) "
                "proposed this as the relevant analogy for pre-geometric "
                "gravity."
            ),
        ),
        He3Comparison(
            adw_quantity="5 quartic invariants (3 independent for real e)",
            he3_analog="5 quartic invariants (all independent for complex A)",
            structural_match=False,
            note=(
                "The real tetrad has degeneracies I_1=I_5 and I_2=I_3, "
                "reducing 5 to 3 independent invariants. He-3 has all 5 "
                "independent because A_{ai} is complex. This reduces the "
                "phase space of possible ADW ground states."
            ),
        ),
        He3Comparison(
            adw_quantity="Phase transition at G = G_c (second order, mean-field)",
            he3_analog="Phase transition at T = T_c (second order, BCS)",
            structural_match=True,
            note=(
                "Both are continuous transitions where alpha changes sign. "
                "The ADW transition is driven by coupling strength (G/G_c), "
                "while He-3 is driven by temperature (T/T_c). Both are "
                "mean-field in the current analysis."
            ),
        ),
        He3Comparison(
            adw_quantity="Fluctuation corrections to beta_i",
            he3_analog="Spin fluctuation feedback (Brinkman-Anderson-Morel)",
            structural_match=False,
            note=(
                "Structural mismatch: In He-3, spin fluctuations near a "
                "ferromagnetic instability selectively enhance beta_2 and "
                "beta_4, breaking the B > A energy ordering. For ADW no "
                "magnetic channel has been identified. The corrections in this "
                "module are assumed positive, so they keep the phase order "
                "by construction."
            ),
        ),
        He3Comparison(
            adw_quantity="A-phase stability mechanism",
            he3_analog="Ferromagnetic instability stabilizes A-phase at high P",
            structural_match=False,
            note=(
                "None identified in ADW. In He-3, proximity to a ferromagnetic "
                "instability provides the spin fluctuation feedback that "
                "stabilizes the A-phase at elevated pressures. No analog of "
                "this instability is known for the ADW four-fermion "
                "interaction. That is not a proof that the A-phase cannot be "
                "stabilized: the phase order in this module is assumed."
            ),
        ),
    ]


# ═══════════════════════════════════════════════════════════════════
# Fluctuation Corrections
# ═══════════════════════════════════════════════════════════════════


def compute_fluctuation_corrections(
    coefficients: GLCoefficients,
) -> FluctuationCorrection:
    """Compute one-loop fluctuation corrections to GL beta_i coefficients.

    The physics:
    In He-3, strong spin fluctuations near a ferromagnetic instability
    enhance beta_2 and beta_4 relative to beta_1. This Brinkman-Anderson-Morel
    (BAM) mechanism shifts the ground state from B-phase to A-phase at elevated
    pressures, because the A-phase free energy F_A ~ -(beta_2 + beta_4)
    benefits more from the selective enhancement than F_B ~ -(beta_1 + ...).

    In ADW, the analogous fluctuations are Gaussian tetrad (graviton)
    fluctuations near the condensation transition at G = G_c. The one-loop
    correction to each beta_i from integrating out tetrad fluctuations is:

        delta_beta_i = (N_f / (4 pi^2)) * Lambda^{-2} * f_i(G/G_c)

    where f_i are dimensionless functions. They are assumed here, not computed
    from a loop integral: each is a positive constant times one common
    susceptibility factor.

    For real fields I_1 = I_5 and I_2 = I_3, and the f_i respect this:
        delta_beta_1 = delta_beta_5,  delta_beta_2 = delta_beta_3.
    These identities do not fix the order of the phases.

    Phase order in the quartic form: for n condensed directions
        F = (alpha n / 8) C^2 + [(beta_1 + beta_5) n^2 + (beta_2 + beta_3 + beta_4) n] C^4,
    so for alpha < 0 and positive quartic coefficients the isotropic phase (n = 4)
    is below the A-phase (n = 3) exactly when beta_2 + beta_3 + beta_4 > 0. The
    assumed distribution of the bare beta_i and the assumed f_i are all positive,
    so `a_phase_stabilized` is False for every coupling. That is an input of this
    function. A correction that made the sum negative would reverse the order, and
    nothing here excludes one.

    In He-3 the spin fluctuation feedback changes the beta_i selectively. No
    analogous channel has been identified for ADW, which is not a proof that
    there is none.

    Args:
        coefficients: GL coefficients from compute_gl_coefficients

    Returns:
        FluctuationCorrection with bare and corrected beta_i values.
    """
    N_f = coefficients.N_f
    Lambda = coefficients.Lambda
    G = coefficients.G
    G_c = coefficients.T_c_analog  # G_c stored as T_c_analog

    # Bare beta_i values
    beta_bare = [
        coefficients.beta_1,
        coefficients.beta_2,
        coefficients.beta_3,
        coefficients.beta_4,
        coefficients.beta_5,
    ]

    # Coupling ratio controls the proximity to the transition
    ratio = G / G_c

    # Fluctuation prefactor: (N_f / (4 pi^2)) * Lambda^{-2}
    prefactor = N_f / (4.0 * np.pi**2 * Lambda**2)

    # Dimensionless functions f_i(G/G_c) for each invariant.
    # Near the transition (ratio ~ 1), fluctuations are enhanced by
    # the susceptibility divergence. Far from it, they are suppressed.
    #
    # For the real tetrad CW potential, the quartic vertex is:
    #   V^(4) ~ (N_f / 32 pi^2) * [ln(Lambda^2/C^2) + 1/2]
    #
    # The one-loop correction from Gaussian fluctuations around the
    # mean-field saddle point involves the quartic vertex contracted
    # with the propagator (1/alpha) twice:
    #   delta_beta_i ~ prefactor * f_i(ratio)
    #
    # For ratio > 1 (condensed phase), the fluctuation correction is
    # suppressed by the gap. For ratio < 1, it's suppressed by the
    # large positive mass (alpha > 0).
    # Maximum fluctuation effect near ratio ~ 1.
    if ratio > 0:
        # Susceptibility factor: peaks near the transition
        xi = 1.0 / abs(1.0 - ratio + 0.01)  # Regularized to avoid divergence
        # Cap the susceptibility to avoid unphysical divergence
        xi = min(xi, 100.0)
    else:
        xi = 0.0

    # Assumed values, all positive multiples of xi. Only f_1 = f_5 and f_2 = f_3
    # are fixed, by I_1 = I_5 and I_2 = I_3 for real fields. The numbers are not
    # derived, and their signs keep the order of the phases (see the docstring).
    f_1 = xi * 0.5   # Trace-squared channel (assumed)
    f_2 = xi * 1.0   # Double-trace channel (assumed)
    f_3 = f_2        # Real-field degeneracy: I_3 = I_2
    f_4 = xi * 1.0   # Internal-contraction channel (assumed)
    f_5 = f_1        # Real-field degeneracy: I_5 = I_1

    delta_beta = [
        prefactor * f_1,
        prefactor * f_2,
        prefactor * f_3,
        prefactor * f_4,
        prefactor * f_5,
    ]

    beta_corrected = [b + db for b, db in zip(beta_bare, delta_beta)]

    # Compute relative correction magnitude
    norm_bare = np.sqrt(sum(b**2 for b in beta_bare))
    norm_delta = np.sqrt(sum(db**2 for db in delta_beta))
    correction_magnitude = norm_delta / norm_bare if norm_bare > 0 else 0.0

    # Check A-phase stabilization:
    # In He-3, A-phase is stabilized when beta_2 + beta_4 increases
    # RELATIVE to beta_1 (selective enhancement breaks the B > A ordering).
    #
    # For ADW, check if the corrected beta_i change the ground state
    # by comparing the corrected B-phase and A-phase free energies.
    # F_B = (alpha / 8) * 4 C^2 + (beta_1 * 16 + beta_2 * 4 + beta_3 * 4
    #                     + beta_4 * 4 + beta_5 * 16) * C^4
    # F_A = (alpha / 8) * 3 C^2 + (beta_1 * 9 + beta_2 * 3 + beta_3 * 3
    #                     + beta_4 * 3 + beta_5 * 9) * C^4
    #
    # The minimum is -alpha^2 n^2 / (256 beta_eff), so the phase with the smaller
    # beta_eff / n^2 is lower.
    beta_eff_B_corrected = (
        beta_corrected[0] * 16
        + beta_corrected[1] * 4
        + beta_corrected[2] * 4
        + beta_corrected[3] * 4
        + beta_corrected[4] * 16
    )
    beta_eff_A_corrected = (
        beta_corrected[0] * 9
        + beta_corrected[1] * 3
        + beta_corrected[2] * 3
        + beta_corrected[3] * 3
        + beta_corrected[4] * 9
    )

    # beta_eff_A / 9 - beta_eff_B / 16 = (beta_2 + beta_3 + beta_4) / 12, so the
    # A-phase is lower only if that sum is negative.
    a_stabilized = bool(
        beta_eff_A_corrected / 9.0 < beta_eff_B_corrected / 16.0
    )

    mechanism = (
        "Assumed fluctuation corrections to GL beta_i, one positive constant "
        "per invariant times a common susceptibility factor. "
        "They respect the real-field identities "
        "(delta_beta_2 = delta_beta_3, delta_beta_1 = delta_beta_5). "
        "The A-phase remains unstabilized because beta_2 + beta_3 + beta_4 "
        "stays positive, which follows from the assumed signs and is not a "
        "derived result. In He-3, spin fluctuations near a ferromagnetic "
        "instability change the beta_i selectively; no analogous channel "
        "has been identified for ADW."
    )

    return FluctuationCorrection(
        beta_i_bare=beta_bare,
        beta_i_corrected=beta_corrected,
        correction_magnitude=correction_magnitude,
        a_phase_stabilized=a_stabilized,
        mechanism=mechanism,
    )


# ═══════════════════════════════════════════════════════════════════
# Utility: GL free energy for a general ansatz
# ═══════════════════════════════════════════════════════════════════


def gl_free_energy_general(coefficients: GLCoefficients,
                            tetrad: np.ndarray) -> float:
    """Evaluate the GL free energy for a general tetrad matrix.

    F_GL = (alpha / 8) * Tr(e e^T) + beta_1 * I_1 + beta_2 * I_2
           + beta_3 * I_3 + beta_4 * I_4 + beta_5 * I_5

    For e = C * 1, Tr(e e^T) = 4 C^2, so the quadratic term is the (alpha / 2) C^2 of
    V_eff(C). For any other shape the value is a convention (see compute_gl_coefficients).

    Args:
        coefficients: GL coefficients
        tetrad: 4x4 numpy array representing e^a_mu

    Returns:
        GL free energy value.
    """
    quadratic = coefficients.alpha / 8.0 * float(np.trace(tetrad @ tetrad.T))

    quartic = (
        coefficients.beta_1 * _eval_invariant_I1(tetrad)
        + coefficients.beta_2 * _eval_invariant_I2(tetrad)
        + coefficients.beta_3 * _eval_invariant_I3(tetrad)
        + coefficients.beta_4 * _eval_invariant_I4(tetrad)
        + coefficients.beta_5 * _eval_invariant_I5(tetrad)
    )

    return quadratic + quartic


def independent_invariant_count_real() -> int:
    """Number of independent quartic invariants for a real 4x4 tetrad.

    For real e^a_mu: I_1 = I_5 and I_2 = I_3, giving 3 independent.
    For complex e: all 5 are independent (He-3 case).

    Returns:
        3 (for real tetrad)
    """
    return 3


def independent_invariant_count_complex() -> int:
    """Number of independent quartic invariants for a complex matrix.

    This is the He-3 case where A_{ai} is complex 3x3.
    All 5 invariants are independent.

    Returns:
        5 (for complex order parameter)
    """
    return 5
