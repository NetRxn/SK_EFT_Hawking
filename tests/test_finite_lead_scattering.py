"""Run the exact finite-lead controls and check that they reject wrong models."""

import pytest
from sympy import I, Matrix, Rational, eye, zeros

from scripts.research import finite_lead_scattering as lead


def test_exact_controls_pass(capsys):
    lead.verify()
    assert capsys.readouterr().out.count("PASS") == 8


def test_flux_identity_needs_a_hermitian_device():
    device, coupling = Matrix([[-I]]), Matrix([[1, 1]])
    with pytest.raises(AssertionError):
        lead.model(0, device, coupling)
    # The argument is 2i, so the energy is nonsingular and the lossless flux balance itself fails.
    green = (-device + I * coupling * coupling.H / 2).inv()
    scatter = eye(2) - I * coupling.H * green * coupling
    assert eye(2) - scatter.H * scatter == Matrix.ones(2) / 2


def test_singular_energy_is_refused():
    # Both leads miss the antisymmetric state at zero energy.
    with pytest.raises(AssertionError, match="singular energy"):
        lead.model(0, zeros(2), Matrix.ones(2))


def test_absorption_breaks_observed_unitarity_by_the_stated_amount():
    coupling, eta = Matrix([[1, 1]]), Rational(1, 3)
    green, scatter = lead.model(0, zeros(1), coupling, eta)
    response = green * coupling
    deficit = eye(2) - scatter.H * scatter
    lead.equal(deficit, 2 * eta * response.H * response)
    for wrong_factor in (0, 1, 4):
        with pytest.raises(AssertionError):
            lead.equal(deficit, wrong_factor * eta * response.H * response)


def test_directed_power_puts_the_outgoing_lead_first():
    shift = Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    green, scatter = lead.model(0, I * (shift - shift**2) / 2, eye(3))
    first, second = eye(3)[:, 0:1], eye(3)[:, 1:2]
    assert lead.power(second, first, green) == abs(scatter[1, 0]) ** 2 == 1
    assert lead.power(first, second, green) == abs(scatter[0, 1]) ** 2 == 0
