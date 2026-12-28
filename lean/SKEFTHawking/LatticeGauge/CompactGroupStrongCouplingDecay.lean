import Mathlib
import SKEFTHawking.LatticeGauge.UnitaryStrongCouplingDecay

/-!
# Strong-coupling decay for a general compact gauge group, and for SU(n)

`unitary_strongCoupling_decay_uniform` is stated for `U(n)`, but the argument
uses only: a compact second-countable Hausdorff topological group, a continuous
`n`-dimensional representation, and the bound `-n ≤ Re Tr ≤ n` on its trace.
`compactGroup_strongCoupling_decay_uniform` states the volume-uniform result
under exactly those hypotheses, with the same rate and prefactor.
`specialUnitary_strongCoupling_decay_uniform` is the instance for `SU(n)` with
its Haar probability measure, which covers the gauge groups `SU(2)` and `SU(3)`.

Scope: a fixed periodic lattice at strong coupling `0 < β < 1 / (32 n (d − 1))`.
No continuum limit and no weak coupling: this is not the continuum Yang–Mills
mass gap. The window and the constants are those of `U(n)`; nothing here uses
`det = 1` to improve them.

## Source

Proof steps and statements are adapted from `LGT/MassGap/StrongCoupling.lean` in
`mrdouglasny/lgt` (Apache-2.0, copyright (c) 2026 Michael R. Douglas), at commit
`b8793ccf6a51e00e9e2b1685ba191b8626e37137`. Changed here: the gauge group is
a general compact group with a trace bound, with `SU(n)` as an instance.
-/

namespace SKEFTHawking.LatticeGauge

open SKEFTHawking.MarkovSemigroups
open GaussianField Matrix MeasureTheory Measure TopologicalSpace Real

noncomputable section

/-- **Strong-coupling exponential decay for a compact gauge group, uniform in the
lattice size.** Let `G` be a compact second-countable Hausdorff topological group
with a continuous representation on `ℂⁿ` whose real trace lies in `[-n, n]`, and a
reference probability measure (`HasHaarProbability`; the class asks only for a
probability measure). For `n ≥ 1`, `d ≥ 2` and `0 < β < 1 / (32 n (d − 1))` the
connected two-point function of plaquette traces on every periodic lattice
`(ℤ/Nℤ)^d`, `N ≥ 3`, is at most `C · exp(−m · dist(p, q))` with
`m = strongCouplingRate n d β` and `C = strongCouplingPrefactor n d β`. -/
theorem compactGroup_strongCoupling_decay_uniform
    (G : Type*) (n : ℕ) [Group G] [HasGaugeTrace G n]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [HasHaarProbability G]
    (hRep_cont : Continuous (HasGaugeTrace.rep (G := G) (n := n)))
    (hTrace_lower : ∀ g : G, -(n : ℝ) ≤ gaugeReTr G n g)
    (hTrace_upper : ∀ g : G, gaugeReTr G n g ≤ (n : ℝ))
    (hn : 1 ≤ n) (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β)
    (hβ_small : β < 1 / (32 * (n : ℝ) * ((d : ℝ) - 1))) :
    0 < strongCouplingRate n d β ∧ 0 < strongCouplingPrefactor n d β ∧
      ∀ (N : ℕ) [NeZero N], 2 < N →
        ∀ (plaq : Finset (LatticePlaquette d N)) (p q : LatticePlaquette d N),
          |connected2pt G n d N β plaq (plaqObs G n d N p) (plaqObs G n d N q)| ≤
            strongCouplingPrefactor n d β *
              Real.exp (-strongCouplingRate n d β * (latticePlaquetteDist d N p q : ℝ)) := by
  have hsmall := strongCoupling_window n d hd β hβ_small
  have hα_pos : 0 < dobrushinAlpha n d β := dobrushinAlpha_pos_of_pos n d hn hd β hβ
  have hα_lt : dobrushinAlpha n d β < 1 := dobrushin_sufficient n d hd hn β hβ.le hsmall
  have hden : 0 < 1 - dobrushinAlpha n d β := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · unfold strongCouplingRate
    have := Real.log_neg hα_pos hα_lt
    linarith
  · unfold strongCouplingPrefactor
    positivity
  · intro N _ hN plaq p q
    classical
    have : Inhabited G := ⟨1⟩
    have hstrong :=
      ym_mass_gap_strong_coupling (G := G) (n := n) (d := d) (N := N)
        hd hn hN β hβ.le hsmall hTrace_lower hTrace_upper plaq p q hRep_cont
        (fun x y : LatticeLink d N => linkGraphDist d N x y)
        (fun x => linkGraphDist_self d N x)
        (fun x y z => linkGraphDist_triangle d N hd hN x y z)
        (linkGraphDist_support (G := G) (n := n) (d := d) (N := N) plaq β)
    have hsum :
        ∑ x ∈ ((Finset.univ : Finset (Fin 4)).image (LatticePlaquette.boundaryLinks p)),
          ∑ y ∈ ((Finset.univ : Finset (Fin 4)).image (LatticePlaquette.boundaryLinks q)),
            (dobrushinAlpha n d β) ^ linkGraphDist d N y x / (1 - dobrushinAlpha n d β) ≤
          16 * ((dobrushinAlpha n d β) ^ ((latticePlaquetteDist d N p q - 1) / 2) /
            (1 - dobrushinAlpha n d β)) := by
      simpa [LatticePlaquette.boundaryLinkFinset] using
        (boundary_sum_bound n d N hd hN β hβ.le hα_lt p q)
    have hcoef : 0 ≤ 2 * (n : ℝ) * (n : ℝ) := by positivity
    have hK := hstrong.trans (mul_le_mul_of_nonneg_left hsum hcoef)
    have hpow := pow_half_floor_le_exp hα_pos hα_lt (latticePlaquetteDist d N p q)
    have hC : 0 ≤ 32 * (n : ℝ) ^ 2 / (1 - dobrushinAlpha n d β) := by positivity
    have hK' : |connected2pt G n d N β plaq (plaqObs G n d N p) (plaqObs G n d N q)| ≤
        32 * (n : ℝ) ^ 2 / (1 - dobrushinAlpha n d β) *
          (dobrushinAlpha n d β) ^ ((latticePlaquetteDist d N p q - 1) / 2) := by
      refine hK.trans (le_of_eq ?_)
      ring
    refine hK'.trans ((mul_le_mul_of_nonneg_left hpow hC).trans (le_of_eq ?_))
    unfold strongCouplingPrefactor strongCouplingRate
    field_simp

/-! ## The special unitary group -/

section SpecialUnitary

variable (n : ℕ)

/-- The trace representation of `SU(n)` is the inclusion into matrices. -/
instance instHasGaugeTraceSpecialUnitaryGroup :
    HasGaugeTrace (Matrix.specialUnitaryGroup (Fin n) ℂ) n where
  rep := (Matrix.specialUnitaryGroup (Fin n) ℂ).subtype

/-- `SU(n)` is a topological group: inversion is the conjugate transpose. -/
instance instIsTopologicalGroupSpecialUnitaryGroup :
    IsTopologicalGroup (Matrix.specialUnitaryGroup (Fin n) ℂ) where
  continuous_mul := continuous_mul
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_star.comp continuous_subtype_val

/-- `SU(n)` is compact: closed in the matrix space and inside the compact set of
matrices with entries in the closed unit disc. -/
instance instCompactSpaceSpecialUnitaryGroup :
    CompactSpace (Matrix.specialUnitaryGroup (Fin n) ℂ) := by
  have hset : ((Matrix.specialUnitaryGroup (Fin n) ℂ : Submonoid _) : Set (Matrix (Fin n) (Fin n) ℂ)) =
      (unitaryGroup (Fin n) ℂ).carrier ∩ {A | A.det = 1} := by
    ext A
    exact Matrix.mem_specialUnitaryGroup_iff
  have hclosed : IsClosed
      ((Matrix.specialUnitaryGroup (Fin n) ℂ : Submonoid _) : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    rw [hset]
    exact (isClosed_unitary (R := Matrix (Fin n) (Fin n) ℂ)).inter
      (isClosed_eq (continuous_id.matrix_det) continuous_const)
  refine isCompact_iff_compactSpace.mp
    (IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 1).matrix hclosed ?_)
  rw [hset]
  exact Set.inter_subset_left.trans (unitaryGroup_carrier_subset_closedBall n)

instance instSecondCountableTopologySpecialUnitaryGroup :
    SecondCountableTopology (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
  Topology.IsInducing.secondCountableTopology (f := Subtype.val) ⟨rfl⟩

/-- All of `SU(n)` as a compact set with non-empty interior. -/
def specialUnitaryGroupUniv :
    PositiveCompacts (Matrix.specialUnitaryGroup (Fin n) ℂ) where
  toCompacts := ⟨Set.univ, isCompact_univ⟩
  interior_nonempty' := by rw [interior_univ]; exact Set.univ_nonempty

/-- Haar measure on `SU(n)`, normalised to total mass one. -/
def specialUnitaryHaar : Measure (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
  haarMeasure (specialUnitaryGroupUniv n)

instance instIsProbabilityMeasureSpecialUnitaryHaar :
    IsProbabilityMeasure (specialUnitaryHaar n) := by
  constructor
  have h := haarMeasure_self (K₀ := specialUnitaryGroupUniv n)
  simpa [specialUnitaryHaar, specialUnitaryGroupUniv] using h

/-- `specialUnitaryHaar` is left invariant: it is the Haar measure, not just a
reference probability measure. -/
instance instIsHaarMeasureSpecialUnitaryHaar :
    (specialUnitaryHaar n).IsHaarMeasure := by
  unfold specialUnitaryHaar; infer_instance

instance instHasHaarProbabilitySpecialUnitaryGroup :
    HasHaarProbability (Matrix.specialUnitaryGroup (Fin n) ℂ) where
  haar := specialUnitaryHaar n
  isProb := instIsProbabilityMeasureSpecialUnitaryHaar n

theorem specialUnitaryGroup_rep_continuous :
    Continuous (HasGaugeTrace.rep (G := Matrix.specialUnitaryGroup (Fin n) ℂ) (n := n)) :=
  continuous_subtype_val

/-- A special unitary matrix, as a unitary matrix. -/
def specialUnitaryToUnitary (g : Matrix.specialUnitaryGroup (Fin n) ℂ) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨g.1, (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1⟩

theorem specialUnitaryGroup_gaugeReTr_eq (g : Matrix.specialUnitaryGroup (Fin n) ℂ) :
    gaugeReTr (Matrix.specialUnitaryGroup (Fin n) ℂ) n g =
      gaugeReTr (Matrix.unitaryGroup (Fin n) ℂ) n (specialUnitaryToUnitary n g) := rfl

/-- **Strong-coupling exponential decay for `SU(n)`, uniform in the lattice size.**
For `n ≥ 1`, `d ≥ 2` and `0 < β < 1 / (32 n (d − 1))`, on every periodic lattice
`(ℤ/Nℤ)^d` with `N ≥ 3` the connected two-point function of plaquette traces
`Re Tr U_p` under the Wilson Gibbs measure built on the Haar probability measure
of `SU(n)` is at most `C · exp(−m · dist(p, q))`, with `m` and `C` depending on
`n`, `d`, `β` only. For `n = 1` the group is trivial and the left side is zero. -/
theorem specialUnitary_strongCoupling_decay_uniform
    (hn : 1 ≤ n) (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β)
    (hβ_small : β < 1 / (32 * (n : ℝ) * ((d : ℝ) - 1))) :
    0 < strongCouplingRate n d β ∧ 0 < strongCouplingPrefactor n d β ∧
      ∀ (N : ℕ) [NeZero N], 2 < N →
        ∀ (plaq : Finset (LatticePlaquette d N)) (p q : LatticePlaquette d N),
          |connected2pt (Matrix.specialUnitaryGroup (Fin n) ℂ) n d N β plaq
              (plaqObs (Matrix.specialUnitaryGroup (Fin n) ℂ) n d N p)
              (plaqObs (Matrix.specialUnitaryGroup (Fin n) ℂ) n d N q)| ≤
            strongCouplingPrefactor n d β *
              Real.exp (-strongCouplingRate n d β * (latticePlaquetteDist d N p q : ℝ)) :=
  compactGroup_strongCoupling_decay_uniform (Matrix.specialUnitaryGroup (Fin n) ℂ) n
    (specialUnitaryGroup_rep_continuous n)
    (fun g => by
      rw [specialUnitaryGroup_gaugeReTr_eq]; exact unitaryGroup_gaugeReTr_neg_le n _)
    (fun g => by
      rw [specialUnitaryGroup_gaugeReTr_eq]; exact unitaryGroup_gaugeReTr_le n _)
    hn d hd β hβ hβ_small

end SpecialUnitary

end

end SKEFTHawking.LatticeGauge
