"""Run the exact replays that support proofs and reports on main."""

import pytest

from scripts import replay_smooth_core_constraints as smooth_core
from scripts.research import publication_bundle_controls as bundles


def test_smooth_core_constraints_replay(capsys):
    smooth_core.main()
    assert capsys.readouterr().out.count("PASS") == 4


@pytest.mark.parametrize(
    "control",
    [
        bundles.steane_controls,
        bundles.noise_controls,
        bundles.bp_controls,
        bundles.ising_controls,
    ],
)
def test_exact_bundle_controls(control, capsys, monkeypatch, tmp_path):
    monkeypatch.chdir(tmp_path)  # the controls must not depend on the caller's directory
    control()
    assert capsys.readouterr().out.startswith("PASS ")
