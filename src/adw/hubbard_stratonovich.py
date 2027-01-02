"""Hubbard-Stratonovich Decomposition of the ADW 8-Fermion Interaction.

Implements the decomposition of the ADW cosmological term into a
quadratic fermion action coupled to the auxiliary tetrad field.

The ADW action:
    S_micro = (1/24) epsilon_{abcd} int Theta^a ^ Theta^b ^ Theta^c ^ Theta^d

where Theta^a = (i/2)[psi_bar gamma^a D_mu psi - D_mu psi_bar gamma^a psi] dx^mu
is bilinear in psi. The wedge product of four such 1-forms produces an
8-fermion interaction.

The decomposition introduces the composite tetrad e^a_mu and its multiplier
lam_a^mu, which becomes the coefficient of the fermion kinetic term:
    exp(-G int det Theta) -> int De Dlam exp(-int [G det(e) - lam.e + lam.Theta])

Eliminating either field at the stationary point gives
    lam_a^mu = G det(e) e_a^mu        (the Dirac action in the tetrad e)
    contact term = -3 G det(e) = -3 (det(lam) / G)^(1/3)

The contact term depends on det(e) only. It is not quadratic in the tetrad, and a
shear that keeps the volume costs nothing in it. The value is the stationary one, the
leading order in the number of species. Beyond it, special linear invariance still makes
the term a function of det(lam) alone.

Wetterich, hep-th/0307145 (PRD 70, 105004), Sec. "Partial bosonization" and Appendix B,
performs a decomposition with one auxiliary field. His classical term is -G det(e), with
the same kinetic coefficient. The factor differs because the quadratic and cubic fermion
vertices are left out there. With the factor -1 the stationary point of the one-loop
potential has <Theta> = e/3. The factor -3 gives <Theta> = e.

The potential C^2/(2G) used in the gap equation belongs to a different model, a
four-fermion interaction -g sum (Theta^a_mu)^2. Its contact term for the kinetic
coefficient h is Tr(h^T h)/(4g), and h = C 1 with G = g/2 gives C^2/(2G). That
interaction contracts the coordinate index with a fixed metric.

Lean: ADW/TetradContactTerm.lean (contactFn_kineticCoeff, contactFn_cubed,
      quadraticForm_eq_trace, quadraticForm_eq_zero_of_volume)
"""

from dataclasses import dataclass, field
import numpy as np

from src.core.formulas import adw_effective_potential


@dataclass
class ADWAction:
    """The ADW multi-fermion interaction.

    S_micro = (G/24) epsilon_{abcd} int Theta^a ^ Theta^b ^ Theta^c ^ Theta^d

    Attributes:
        G: Coupling constant [length^(6) in 4D, from dim analysis]
        spacetime_dim: Dimension of spacetime (4)
        fermion_mass_dim: Mass dimension of spinor field (0 in ADW)
        n_fermion_legs: Number of fermion legs in the interaction (8)
    """
    G: float
    spacetime_dim: int = 4
    fermion_mass_dim: float = 0.0
    n_fermion_legs: int = 8

    @property
    def n_derivatives(self) -> int:
        """Number of spacetime derivatives in the interaction.

        Each Theta^a carries one derivative; the wedge product of 4
        gives 4 derivatives contracted via epsilon^{mu nu rho sigma}.
        """
        return self.spacetime_dim

    @property
    def interaction_order(self) -> str:
        """Description of the interaction structure."""
        return f"{self.n_fermion_legs}-fermion with {self.n_derivatives} derivatives"


@dataclass
class TetradField:
    """The tetrad (vierbein) field e^a_mu.

    A 4x4 matrix mapping internal Lorentz indices (a) to spacetime
    indices (mu). The induced metric is g_{mu nu} = eta_{ab} e^a_mu e^b_nu.

    Attributes:
        components: 4x4 numpy array e^a_mu
        eta: Internal Minkowski metric (diag(-1,+1,+1,+1))
    """
    components: np.ndarray
    eta: np.ndarray = field(default_factory=lambda: np.diag([-1.0, 1.0, 1.0, 1.0]))

    def __post_init__(self):
        self.components = np.asarray(self.components, dtype=float)
        self.eta = np.asarray(self.eta, dtype=float)
        if self.components.shape != (4, 4):
            raise ValueError(f"Tetrad must be 4x4, got {self.components.shape}")

    @property
    def metric(self) -> np.ndarray:
        """Induced metric g_{mu nu} = eta_{ab} e^a_mu e^b_nu."""
        return self.components.T @ self.eta @ self.components

    @property
    def determinant(self) -> float:
        """det(e^a_mu)."""
        return float(np.linalg.det(self.components))

    @property
    def metric_determinant(self) -> float:
        """det(g_{mu nu}) = [det(e)]^2 * det(eta)."""
        return float(np.linalg.det(self.metric))

    @property
    def signature(self) -> tuple[int, int, int]:
        """Metric signature as (n_negative, n_zero, n_positive).

        Lorentzian = (1, 0, 3), Euclidean = (0, 0, 4), degenerate has n_zero > 0.
        """
        eigenvalues = np.linalg.eigvalsh(self.metric)
        n_neg = int(np.sum(eigenvalues < -1e-10))
        n_zero = int(np.sum(np.abs(eigenvalues) < 1e-10))
        n_pos = int(np.sum(eigenvalues > 1e-10))
        return (n_neg, n_zero, n_pos)

    @property
    def is_lorentzian(self) -> bool:
        """Whether the induced metric has Lorentzian signature (-,+,+,+)."""
        return self.signature == (1, 0, 3)

    @property
    def is_nondegenerate(self) -> bool:
        """Whether the tetrad is invertible (nonzero determinant)."""
        return abs(self.determinant) > 1e-10

    @property
    def magnitude(self) -> float:
        """Tetrad magnitude C = (|det(e)|)^(1/4).

        This parameterizes the overall scale of the tetrad.
        """
        return abs(self.determinant) ** 0.25

    @classmethod
    def flat_spacetime(cls, C: float = 1.0) -> "TetradField":
        """Construct flat-spacetime tetrad e^a_mu = C * delta^a_mu."""
        return cls(components=C * np.eye(4))

    @classmethod
    def zero(cls) -> "TetradField":
        """Construct the pre-geometric (zero) tetrad."""
        return cls(components=np.zeros((4, 4)))

    @classmethod
    def lorentz_rotated(cls, C: float, boost_rapidity: float = 0.0) -> "TetradField":
        """Construct a Lorentz-rotated tetrad (B-phase analog).

        e^a_mu = C * Lambda^a_b * delta^b_mu

        where Lambda is a Lorentz boost in the z-direction.
        """
        ch = np.cosh(boost_rapidity)
        sh = np.sinh(boost_rapidity)
        Lambda = np.array([
            [ch, 0, 0, sh],
            [0,  1, 0,  0],
            [0,  0, 1,  0],
            [sh, 0, 0, ch],
        ])
        return cls(components=C * Lambda)


@dataclass
class HSDecomposition:
    """Result of the Hubbard-Stratonovich decomposition.

    The 8-fermion interaction is decomposed into:
    S = S_kin[e, psi] + S_pot[e]

    where S_kin = G int d^4x det(e) psi_bar gamma^a e_a^mu D_mu psi
    (the Dirac action in the tetrad e) and S_pot = -3 G int d^4x det(e)
    (the contact term).

    Attributes:
        original_action: The ADW action being decomposed
        n_hs_steps: Number of auxiliary fields (2 for 8-fermion: composite and multiplier)
        yukawa_structure: Description of the fermion-tetrad coupling
        tree_level_potential: Description of the contact term V_tree(e)
        is_fermion_quadratic: Whether fermions appear quadratically after HS
    """
    original_action: ADWAction
    n_hs_steps: int
    yukawa_structure: str
    tree_level_potential: str
    is_fermion_quadratic: bool


def adw_cosmological_term(G: float) -> ADWAction:
    """Construct the ADW cosmological term.

    S = (G/24) epsilon_{abcd} int Theta^a ^ Theta^b ^ Theta^c ^ Theta^d

    Lean: TetradContactTerm.contactFn

    Args:
        G: Coupling constant

    Returns:
        ADWAction describing the 8-fermion interaction.
    """
    return ADWAction(G=G)


def hubbard_stratonovich_decompose(action: ADWAction) -> HSDecomposition:
    """Perform the Hubbard-Stratonovich decomposition.

    The 8-fermion interaction needs two auxiliary fields: the composite tetrad e
    and the multiplier that sets it equal to the fermion bilinear. The multiplier
    is the coefficient of the kinetic term.

    After decomposition, the fermion action is quadratic: the Dirac action in the
    tetrad e, times G. The contact term is -3 G det(e) at the stationary point.

    Lean: TetradContactTerm.contactFn_kineticCoeff, kineticCoeff_eq_inv

    Args:
        action: The ADW action to decompose.

    Returns:
        HSDecomposition with the resulting structure.
    """
    n_steps = 2 if action.n_fermion_legs == 8 else 1

    return HSDecomposition(
        original_action=action,
        n_hs_steps=n_steps,
        yukawa_structure=(
            "S_kin = G int d^4x det(e) psi_bar gamma^a e_a^mu D_mu psi "
            "(Dirac action in the tetrad e)"
        ),
        tree_level_potential=(
            f"V_tree(e) = -3 G det(e) = -3 (det(lam) / G)^(1/3), G = {action.G:.4e}, "
            "where lam = G det(e) e^(-1) is the coefficient of the kinetic term"
        ),
        is_fermion_quadratic=True,
    )


def fermion_effective_action(tetrad: TetradField, N_f: int, Lambda: float,
                              G: float) -> dict:
    """Compute the effective action after integrating out fermions.

    S_eff[e] = S_pot(e) - N_f * Tr ln[gamma^a e_a^mu D_mu]

    The one-loop fermion determinant generates (Sakharov induced gravity):
    - Einstein-Hilbert term ~ M_P^2 R (from log divergence)
    - Cosmological constant ~ Lambda^4 (from quartic divergence)
    - Higher-curvature corrections ~ R^2 (from finite parts)

    For the gap equation analysis, we work with the flat-space effective
    potential V_eff(C) where C parameterizes the tetrad magnitude. The tree term
    C^2/(2G) is that of the four-fermion model, and the loop treats C as a mass gap.
    Both are fixed for e^T eta e = C^2 eta only. They do not say what a shear of the
    tetrad costs, so other tetrads are refused.

    Lean: ADWEffectivePotential.effectivePotential_eq_integral

    Args:
        tetrad: The background tetrad field.
        N_f: Number of Dirac fermion species.
        Lambda: UV cutoff.
        G: ADW coupling constant.

    Returns:
        Dictionary with V_tree, V_1loop, V_eff, and their derivatives.

    Raises:
        ValueError: If the metric of the tetrad is not a multiple of eta.
    """
    C = tetrad.magnitude
    # The tolerance follows the size of the components, so that a small tetrad with a shear
    # is refused too.
    if not np.allclose(tetrad.metric, C**2 * tetrad.eta, rtol=0.0,
                       atol=1e-9 * float(np.abs(tetrad.components).max())**2):
        raise ValueError(
            "V_eff(C) is defined for an isotropic tetrad, e^T eta e = C^2 eta. "
            "The contact term of other shapes depends on the interaction."
        )

    # Tree-level potential: V_tree = C^2 / (2G)
    V_tree = C**2 / (2.0 * G) if G > 0 else 0.0

    # Fermion loop: the canonical potential without its tree term.
    V_1loop = adw_effective_potential(C, np.inf, Lambda, N_f)
    V_eff = V_tree + V_1loop

    return {
        'C': C,
        'V_tree': V_tree,
        'V_1loop': V_1loop,
        'V_eff': V_eff,
        'N_f': N_f,
        'Lambda': Lambda,
        'G': G,
    }


def composite_tetrad_operator(psi: str = "Psi") -> str:
    """Return the composite tetrad operator expression.

    E^a_mu = (1/2)(psi^dag gamma^a partial_mu psi
                   - partial_mu psi^dag gamma^a psi)

    This is bilinear in the fermion field with one derivative.
    """
    return (
        f"E^a_mu = (1/2)({psi}^dag gamma^a partial_mu {psi} "
        f"- partial_mu {psi}^dag gamma^a {psi})"
    )
