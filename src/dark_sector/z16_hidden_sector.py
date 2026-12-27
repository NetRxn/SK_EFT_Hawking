"""
Phase 5x Wave 2: ℤ₁₆ Hidden Sector DM Candidate Classification

Computational companion to ``lean/SKEFTHawking/HiddenSectorClassification.lean``.
Enumerates minimal SM-singlet Weyl hidden-sector configurations that cancel the
Standard Model's ℤ₁₆ anomaly when right-handed neutrinos are absent, and maps
each viable configuration to known dark-matter candidate types.

Physics reference
-----------------
The three-generation Standard Model without ν_R has ℤ₁₆ anomaly index
3 × 15 = 45 ≡ 13 ≡ -3 mod 16 (formalized in
``Z16AnomalyComputation.three_gen_is_neg3``). To close the anomaly a
compensating SM-singlet hidden sector must contribute (N : ZMod 16) = 3
(formalized in ``HiddenSectorClassification.hidden_sector_anomaly_value``).

The particle-sector enumeration below gives the candidate counts (N) and
maps them to the Wang / Wan-Wang / García-Etxebarria taxonomy of
dark-sector types. The matrix also lists two assignments that do not
cancel the index: C-1 (``MixedChargeAnomalyIndex.c1_not_cancels``) and T-0,
topological order without particles
(``DarkSectorSynthesis.topological_order_alone_not_cancels``).

Lean anchors
------------
- HiddenSectorClassification.anomaly_index_weyl_singlet (T1)
- HiddenSectorClassification.hidden_sector_anomaly_value (T2)
- HiddenSectorClassification.minimal_singlet_count (T3)
- HiddenSectorClassification.all_singlet_solutions_bounded (T10)
- HiddenSectorClassification.z4x_singlet_constraint (T11)
- HiddenSectorClassification.generation_independent_z16 (T12)
"""

from __future__ import annotations

from dataclasses import dataclass

#: ℤ₁₆ anomaly index of the three-generation SM without ν_R.
#:
#: 3 generations × 15 Weyl/gen = 45 ≡ 13 ≡ -3 mod 16. Matches
#: ``three_gen_is_neg3`` in Z16AnomalyComputation.lean.
SM_3GEN_NO_NUR_ANOMALY = 13

#: ℤ₁₆ index a compensating SM-singlet hidden sector must carry.
#:
#: Solves (13 + N) ≡ 0 mod 16; i.e. N ≡ 3 mod 16. Matches the RHS of
#: ``hidden_sector_anomaly_value`` in HiddenSectorClassification.lean.
HIDDEN_SECTOR_REQUIRED_INDEX = 3


def singlet_anomaly_index(n_weyl: int) -> int:
    """ℤ₁₆ anomaly index contributed by ``n_weyl`` SM-singlet Weyl fermions.

    Each left-handed Weyl fermion of charge X ≡ 1 mod 4 contributes +1 to the
    ℤ₁₆ index. A sterile neutrino has X = 5. For other odd charges use
    ``weyl_index``, which gives -1 for X ≡ 3 mod 4. (The unit is
    ``weyl_anomaly_unit`` in Z16AnomalyComputation.lean). The index is
    taken mod 16.

    Lean: ``HiddenSectorClassification.anomaly_index_weyl_singlet``.

    Parameters
    ----------
    n_weyl : int
        Number of SM-singlet Weyl fermions in the hidden sector. Must be
        non-negative.

    Returns
    -------
    int
        The ℤ₁₆ index in the range [0, 15].
    """
    if n_weyl < 0:
        raise ValueError(f"n_weyl must be non-negative, got {n_weyl}")
    return n_weyl % 16


def enumerate_bounded_solutions(max_n: int = 32) -> list[int]:
    """Enumerate SM-singlet Weyl counts N ≤ ``max_n`` with (N mod 16) = 3.

    For ``max_n = 32`` this returns ``[3, 19]`` — matching the Lean
    theorem ``all_singlet_solutions_bounded`` which proves the same
    equality as a Finset identity.

    Parameters
    ----------
    max_n : int, default 32
        Upper bound on N (inclusive of 0 through ``max_n``).

    Returns
    -------
    list[int]
        Sorted list of N ∈ [0, max_n] satisfying the ℤ₁₆ constraint.
    """
    return [
        n
        for n in range(max_n + 1)
        if singlet_anomaly_index(n) == HIDDEN_SECTOR_REQUIRED_INDEX
    ]


@dataclass(frozen=True)
class DMCandidate:
    """Metadata for a hidden-sector DM candidate.

    Attributes
    ----------
    tag : str
        Wang / Wan-Wang taxonomy tag (S-0, S-1, C-1, T-0, etc.).
    n_weyl : int
        Number of Weyl fermions in the particle sector. Zero for the
        TQFT candidate T-0.
    dm_types : tuple[str, ...]
        Observational DM channels this candidate can populate.
    detection_notes : str
        One-line summary of the leading experimental constraint or
        detection channel.
    singlet_cancellation : bool
        True iff the candidate's ℤ₁₆ anomaly cancellation follows from
        the pure SM-singlet rule ``N mod 16 == 3`` (Lean T2/T3/T10).
        False for C-1 and T-0, which do not cancel the ℤ₁₆ index of the
        Standard Model.
    x_charges : tuple[int, ...]
        Integer U(1)_X charges of the hidden-sector Weyl fermions.
        Default ``()`` for pure-singlet and TQFT candidates (absent
        charge structure). Length must equal ``n_weyl`` when non-empty.
        Used by ``verify_joint_cancellation`` for mixed-charge
        candidates (Phase 5x Wave 2b Track X). Matches the
        ``x_charges`` field of
        ``HiddenSectorMixedCharge.MixedChargeHiddenSector``.
    """

    tag: str
    n_weyl: int
    dm_types: tuple[str, ...]
    detection_notes: str
    singlet_cancellation: bool
    x_charges: tuple[int, ...] = ()

    def __post_init__(self) -> None:
        if self.x_charges and len(self.x_charges) != self.n_weyl:
            raise ValueError(
                f"x_charges length {len(self.x_charges)} must equal "
                f"n_weyl {self.n_weyl} for candidate {self.tag}"
            )


#: Hidden-sector ↔ DM-type matching matrix.
#:
#: Derived from the deep-research document
#: ``Lit-Search/Phase-5x/ℤ₁₆ Anomaly-Forced Hidden Sector  Dark Matter
#: Candidate Constraints.md`` §1.4. Only enumerable particle candidates
#: (S-0, S-1, C-1) are populated here; T-0 (TQFT, zero particles) is
#: included as a descriptor but carries ``n_weyl = 0`` since it has no
#: perturbative particle content.
DM_CANDIDATE_MATRIX: dict[str, DMCandidate] = {
    "S-0": DMCandidate(
        tag="S-0",
        n_weyl=3,
        dm_types=("sterile-neutrino",),
        detection_notes=(
            "Warm DM at 1-50 keV; X-ray constraint sin²(2θ) < 1e-10 at ~7 keV"
        ),
        singlet_cancellation=True,
    ),
    "S-1": DMCandidate(
        tag="S-1",
        n_weyl=19,
        dm_types=("dark-QCD-SU(N)-D-19-quarks",),
        detection_notes="Confinement scale free; dark hadrons as composite DM",
        singlet_cancellation=True,
    ),
    "C-1": DMCandidate(
        tag="C-1",
        n_weyl=8,
        dm_types=("dark-QCD-8-flavor",),
        detection_notes=(
            "7 q=-2, 1 q=6 mixed-charge. Does not cancel the SM index: the source "
            "charges -1 and 3 have index 8, and 3 is needed. The charges -2 and 6 "
            "belong to the extended group Spin x Z16, where the anomaly is trivial "
            "(arXiv:2512.25038, Table IV)"
        ),
        singlet_cancellation=False,
        x_charges=(-2, -2, -2, -2, -2, -2, -2, 6),
    ),
    "T-0": DMCandidate(
        tag="T-0",
        n_weyl=0,
        dm_types=("topological",),
        detection_notes=(
            "K-gauge TQFT with zero particle content. Does not cancel the SM index: "
            "a symmetric gapped phase with topological order has an even index, and "
            "3 is needed (arXiv:1912.13069; arXiv:2006.16996, Sec. 5.2)"
        ),
        singlet_cancellation=False,
    ),
}


def match_n_weyl_to_candidates(n_weyl: int) -> list[DMCandidate]:
    """Return DM candidates whose particle count matches ``n_weyl``.

    The T-0 topological candidate (``n_weyl = 0``) is returned only when
    ``n_weyl == 0``; otherwise only the matching particle candidates are
    returned.

    Parameters
    ----------
    n_weyl : int
        Hidden-sector Weyl count to look up.

    Returns
    -------
    list[DMCandidate]
        Zero or more matching candidates, ordered by tag.
    """
    return [c for c in DM_CANDIDATE_MATRIX.values() if c.n_weyl == n_weyl]


def verify_anomaly_cancellation(n_weyl: int) -> bool:
    """Check whether a hidden sector of ``n_weyl`` SM-singlet Weyl fermions
    cancels the 3-generation SM ℤ₁₆ anomaly.

    Equivalently: verifies that
    ``(SM_3GEN_NO_NUR_ANOMALY + n_weyl) mod 16 == 0``.

    Lean: ``HiddenSectorClassification.hidden_sector_anomaly_value``.

    Parameters
    ----------
    n_weyl : int

    Returns
    -------
    bool
    """
    return (SM_3GEN_NO_NUR_ANOMALY + n_weyl) % 16 == 0


#: Seven left-handed fermions that cancel the SM index and, with the SM, both
#: U(1)_X anomalies. The charge is X = 5(B - L) for fields without SM charges.
#: Lean: ``MixedChargeAnomalyIndex.mixed_cancels``, ``mixed_u1_cancels``.
MIXED_SEVEN_CHARGES: tuple[int, ...] = (1, 1, 1, 1, 1, 3, 7)

#: Five fermions with the same property. With odd charges, as the index
#: requires, fewer than five leave only three sterile neutrinos of charge 5
#: (``eq_sterile_of_card_lt_five``).
#: Lean: ``MixedChargeAnomalyIndex.fiveSector_cancels``.
FIVE_CHARGES: tuple[int, ...] = (-23, -13, 17, 17, 17)


def weyl_index(q: int) -> int:
    """ℤ₁₆ index ``(11 q³ - 5 q)/6 mod 16`` of a left-handed Weyl fermion.

    The charge ``q`` must be odd, because the square of the ℤ₄ generator is
    fermion parity.

    Lean: ``MixedChargeAnomalyIndex.weylIndex``, ``six_dvd``.
    """
    if q % 2 == 0:
        raise ValueError(f"charge {q} is even, so it is not allowed for Spin x_Z2 Z4")
    return (11 * q**3 - 5 * q) // 6 % 16


def sector_cancels_sm_index(x_charges: tuple[int, ...] | list[int]) -> bool:
    """Whether fermions with these charges cancel the SM ℤ₁₆ index.

    An even charge is not allowed for the symmetry, so it gives ``False``.

    Lean: ``MixedChargeAnomalyIndex.sectorIndex``, ``OddCharges``.
    """
    if any(q % 2 == 0 for q in x_charges):
        return False
    return (SM_3GEN_NO_NUR_ANOMALY + sum(weyl_index(q) for q in x_charges)) % 16 == 0


def some_even_index_cancels_sm() -> bool:
    """Whether any even index cancels the SM ℤ₁₆ index.

    Topological order alone needs this, because a gapped phase that preserves
    the symmetry has an even index.

    Lean: ``DarkSectorSynthesis.topological_order_alone_not_cancels``.
    """
    return any((SM_3GEN_NO_NUR_ANOMALY + index) % 16 == 0 for index in range(0, 16, 2))


def u1x_linear_sum(x_charges: tuple[int, ...] | list[int]) -> int:
    """U(1)_X × gravity² linear anomaly sum ∑ X for a hidden fermion sector.

    Lean: ``HiddenSectorMixedCharge.u1x_linear_mod4``.
    """
    return sum(x_charges)


def verify_joint_cancellation(
    n_weyl: int,
    x_charges: tuple[int, ...] | list[int],
) -> bool:
    """Verify the Wan-Wang joint U(1)_X anomaly-cancellation conditions.

    A mixed-charge hidden sector must additionally satisfy:

    - (b) ∑ Xᵢ³ ≡ 0 mod 4 — U(1)_X³ perturbative anomaly
    - (c) ∑ Xᵢ    ≡ 0 mod 4 — U(1)_X × gravity² mixed anomaly

    These are the two sums mod 4 formalized in
    ``HiddenSectorMixedCharge.U1XCubicAnomalyFree`` /
    ``U1XLinearAnomalyFree``. They do not decide whether the sector cancels the
    SM ℤ₁₆ index: C-1 satisfies both and does not cancel it. Use
    ``sector_cancels_sm_index`` for that.

    Lean: ``HiddenSectorMixedCharge.c1_wan_wang_satisfies_u1x``.

    Parameters
    ----------
    n_weyl : int
        Number of Weyl fermions in the hidden sector.
    x_charges : tuple[int, ...] | list[int]
        Integer U(1)_X charges; must have length ``n_weyl``.

    Returns
    -------
    bool
        True iff both (b) and (c) hold.
    """
    if len(x_charges) != n_weyl:
        raise ValueError(
            f"x_charges length {len(x_charges)} must equal n_weyl {n_weyl}"
        )
    return z4x_cubic_anomaly(list(x_charges)) % 4 == 0 and u1x_linear_sum(x_charges) % 4 == 0


def z4x_cubic_anomaly(x_charges: list[int]) -> int:
    """Perturbative U(1)_X³ anomaly sum ∑ X³ for a hidden fermion sector.

    The ℤ₁₆ constraint alone does NOT imply cancellation of this sum —
    see ``HiddenSectorClassification.z4x_singlet_constraint`` (T11),
    which exhibits a hidden sector satisfying ℤ₁₆ with ∑ X³ ≠ 0.

    Parameters
    ----------
    x_charges : list[int]
        The U(1)_X charges of the hidden-sector Weyl fermions.

    Returns
    -------
    int
        The sum ∑ X_i³. For a single-representation sector, this equals
        ``n * q**3`` where ``n = len(x_charges)`` and ``q`` is the common
        charge.
    """
    return sum(x**3 for x in x_charges)
