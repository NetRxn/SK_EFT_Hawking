"""Exercise the public CG3 certificate with a synthetic affine cell."""

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
import sys

import numpy as np
import pytest


@pytest.fixture
def cell(tmp_path):
    # Only the CLI and these tests need h5py. Keep discovery independent of its presence.
    h5py = pytest.importorskip("h5py", reason="CG3 certificate requires the HDF5 reader")
    from scripts.research import torus_cg3_certificate

    with h5py.File(tmp_path / "synthetic.h5", "w") as h5:
        h5["mesh/topology"] = [[0, 1, 2]]
        h5["mesh/cell_indices"] = [7]
        h5["mesh/coordinates"] = [[0., 0.], [1., 0.], [0., 1.]]
        for name, value in {"X": 0., "B": 1., "M": 0., "j": 1., "A": -0.25}.items():
            field = h5.create_group(name)
            field.attrs["signature"] = np.bytes_("FiniteElement('Lagrange', triangle, 3)")
            field["cells"] = [7]
            field["x_cell_dofs"] = [0, 10]
            field["cell_dofs"] = np.arange(10)
            field["vector_0"] = np.full(10, value)
        yield torus_cg3_certificate, h5


def test_flat_cell_bounds_and_reflection(cell):
    cert, h5 = cell
    out = cert.certify(h5, Fraction(1, 4), r75_kinetic_law=True)
    lo, hi = map(Fraction, out["k_bounds_on_mesh"])
    assert lo <= 1 <= hi and hi - lo < Fraction(1, 10**10)
    lo, hi = map(Fraction, out["center_field_enclosure"])
    assert lo <= Fraction(-1, 2) <= hi < 0
    # The reflected cell pair has area 1. Max r and stored j are 1.
    bound = Fraction(out["reflected_zero_extended_weighted_source_l2_squared_upper"])
    assert 0 <= bound - Fraction(22, 7)**2 < Fraction(1, 10**10)
    assert out["frozen_R75_two_stream_law"]["energy_excluded_cells"] == 1


def test_neutral_and_charged_kinetic_loads(cell):
    cert, h5 = cell
    h5["X/vector_0"][:] = -1.
    for q in (Fraction(0), Fraction(1, 10), Fraction(-1, 10)):
        out = cert.certify(h5, q, r75_kinetic_law=True)
        kinetic = out["frozen_R75_two_stream_law"]
        assert kinetic["possibly_active_cells"] == 1
        for value in (out["reflected_zero_extended_weighted_source_l2_upper"],
                      kinetic["reflected_zero_extended_dual_norm_upper_per_abs_C"]):
            if q:
                assert Fraction(value) > 0
            else:
                assert Fraction(value) == 0


def test_positive_samples_do_not_certify_between_nodes(cell):
    cert, h5 = cell
    # B = 5 - 18 r(1-r) has samples 5, 1, 1, 5 at the four radial levels.
    # The two interior cubic Bernstein coefficients are -1, so this enclosure
    # cannot certify positivity even though the exact polynomial stays positive.
    h5["B/vector_0"][:] = [5 - 2 * r * (3 - r) for _, r, _ in cert.NODES]
    with pytest.raises(ValueError, match="strictly positive B"):
        cert.certify(h5, Fraction(0))


def test_angular_cutoff_can_exclude_a_cell_below_energy_cutoff(cell):
    cert, h5 = cell
    h5["X/vector_0"][:] = -0.1
    out = cert.certify(h5, Fraction(1, 10), r75_kinetic_law=True)
    law = out["frozen_R75_two_stream_law"]
    assert law["energy_excluded_cells"] == 0
    assert law["additional_angular_excluded_cells"] == 1
    assert law["possibly_active_cells"] == 0
    assert Fraction(law["reflected_zero_extended_dual_norm_upper_per_abs_C"]) == 0


@pytest.mark.parametrize("dataset,value,error", [
    ("B/vector_0", 0., "strictly positive B"),
    ("X/vector_0", np.nan, "non-finite input"),
    ("j/cells", 42, "cell IDs differ"),
    ("A/cell_dofs", 0, "inconsistent shared DOF"),
])
def test_invalid_data_rejected(cell, dataset, value, error):
    cert, h5 = cell
    h5[dataset][:] = value
    with pytest.raises(ValueError, match=error):
        cert.certify(h5, Fraction(0))


def test_cli_verifies_input_digest(cell):
    cert, h5 = cell
    path = Path(h5.filename)
    h5.close()
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    args = [sys.executable, cert.__file__, str(path), "--charge", "0", "--sha256"]
    good = subprocess.run([*args, digest], capture_output=True, text=True, check=True)
    assert json.loads(good.stdout)["sha256"] == digest
    bad = subprocess.run([*args, "0" * 64], capture_output=True, text=True)
    assert bad.returncode != 0 and "SHA-256 mismatch" in bad.stderr
