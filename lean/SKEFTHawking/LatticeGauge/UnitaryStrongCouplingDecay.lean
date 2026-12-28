import SKEFTHawking.LatticeGauge.MassGap.StrongCoupling

/-!
# Strong-coupling decay for U(n) lattice gauge theory, uniform in the volume

A capstone over the ported Douglas–Rajasekaran development
(`MassGap/StrongCoupling.lean`). The upstream headline theorems take the lattice
side `N` and the finiteness and Haar instances as parameters. Here the instances
are the canonical ones (Haar probability measure on `U(n)`, the finite set of
links of the periodic box) and the decay rate and prefactor are chosen **before**
the lattice side, so one rate serves every finite periodic lattice.

Scope: Wilson action for `U(n)` on the finite periodic lattice `(ℤ/Nℤ)^d`, `d ≥ 2`,
`N ≥ 3`, at strong coupling `0 < β < 1 / (32 n (d − 1))`. The observable is the
connected two-point function of plaquette traces `Re Tr U_p`. This is a
fixed-lattice statement. It contains no continuum limit and no statement about
weak coupling, so it is not the continuum Yang–Mills mass gap problem.

## Source

Proof steps and statements are adapted from `LGT/MassGap/StrongCoupling.lean` in
`mrdouglasny/lgt` (Apache-2.0, copyright (c) 2026 Michael R. Douglas), at commit
`b8793ccf6a51e00e9e2b1685ba191b8626e37137`. Changed here: the instances are
the canonical ones, and the rate and prefactor do not depend on the lattice side.
-/

namespace SKEFTHawking.LatticeGauge

open SKEFTHawking.MarkovSemigroups
open GaussianField Matrix MeasureTheory Real

noncomputable section

/-- The links of a periodic box form a finite type. -/
instance instFintypeLatticeLinkOfNeZero (d N : ℕ) [NeZero N] : Fintype (LatticeLink d N) :=
  Fintype.ofEquiv (FinLatticeSites d N × Fin d)
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun l => (l.site, l.dir)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The strong-coupling decay rate `−log α / 2`, with `α` the Dobrushin column sum.
It depends on `n`, `d` and `β` only. -/
def strongCouplingRate (n d : ℕ) (β : ℝ) : ℝ :=
  -Real.log (dobrushinAlpha n d β) / 2

/-- The strong-coupling prefactor `32 n² / (α (1 − α))`. -/
def strongCouplingPrefactor (n d : ℕ) (β : ℝ) : ℝ :=
  32 * (n : ℝ) ^ 2 / (dobrushinAlpha n d β * (1 - dobrushinAlpha n d β))

/-- The neighbour count used in the Dobrushin bound is `8 (d − 1)`. -/
theorem maxNeighbors_cast (d : ℕ) (hd : 2 ≤ d) :
    (maxNeighbors d : ℝ) = 8 * ((d : ℝ) - 1) := by
  unfold maxNeighbors maxPlaquettesPerLink
  have h1 : 1 ≤ d := by omega
  push_cast [Nat.cast_sub h1]
  ring

/-- The explicit window `β < 1 / (32 n (d − 1))` is the upstream smallness hypothesis. -/
theorem strongCoupling_window (n d : ℕ) (hd : 2 ≤ d) (β : ℝ)
    (hβ_small : β < 1 / (32 * (n : ℝ) * ((d : ℝ) - 1))) :
    β < 1 / (4 * (n : ℝ) * (maxNeighbors d : ℝ)) := by
  rw [maxNeighbors_cast d hd]
  have h : 4 * (n : ℝ) * (8 * ((d : ℝ) - 1)) = 32 * (n : ℝ) * ((d : ℝ) - 1) := by ring
  rw [h]
  exact hβ_small

/-- The Dobrushin column sum is positive at positive coupling. -/
theorem dobrushinAlpha_pos_of_pos (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) :
    0 < dobrushinAlpha n d β := by
  unfold dobrushinAlpha influenceBound
  have hmax : (0 : ℝ) < maxNeighbors d := by
    rw [maxNeighbors_cast d hd]
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hneg : -4 * (n : ℝ) * β < 0 := by nlinarith
  have hexp : Real.exp (-4 * (n : ℝ) * β) < 1 := Real.exp_lt_one_iff.mpr hneg
  exact mul_pos hmax (by linarith)

/-- The truncated exponent `(t − 1) / 2` of the upstream bound dominates a linear rate. -/
theorem pow_half_floor_le_exp {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) (t : ℕ) :
    α ^ ((t - 1) / 2) ≤ α⁻¹ * Real.exp (-(-Real.log α / 2) * (t : ℝ)) := by
  have hlog : Real.log α < 0 := Real.log_neg hα_pos hα_lt
  have hnat : t ≤ 2 * ((t - 1) / 2) + 2 := by omega
  have hreal : (t : ℝ) ≤ 2 * (((t - 1) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
  have hmul : Real.log α * (((t - 1) / 2 : ℕ) : ℝ) ≤ Real.log α * (((t : ℝ) - 2) / 2) :=
    mul_le_mul_of_nonpos_left (by linarith) hlog.le
  calc α ^ ((t - 1) / 2)
      = Real.exp (Real.log α * (((t - 1) / 2 : ℕ) : ℝ)) := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log hα_pos]
    _ ≤ Real.exp (Real.log α * (((t : ℝ) - 2) / 2)) := Real.exp_le_exp.mpr hmul
    _ = α⁻¹ * Real.exp (-(-Real.log α / 2) * (t : ℝ)) := by
        rw [show Real.log α * (((t : ℝ) - 2) / 2) =
            -Real.log α + -(-Real.log α / 2) * (t : ℝ) by ring,
          Real.exp_add, Real.exp_neg, Real.exp_log hα_pos]

/-- **Strong-coupling exponential decay for `U(n)`, uniform in the lattice size.**

For `n ≥ 1`, `d ≥ 2` and `0 < β < 1 / (32 n (d − 1))` there are a rate `m > 0` and a
constant `C > 0`, depending on `n`, `d`, `β` only, such that on every periodic lattice
`(ℤ/Nℤ)^d` with `N ≥ 3`, for every set of plaquettes in the Wilson action and every
pair of plaquettes `p`, `q`,

  `|⟨Re Tr U_p · Re Tr U_q⟩ − ⟨Re Tr U_p⟩⟨Re Tr U_q⟩| ≤ C · exp(−m · dist(p, q))`,

with `dist` the periodic `L¹` distance between the anchor sites. The expectation is
with respect to the Wilson Gibbs measure built on the Haar probability measure of `U(n)`.

The witnesses are `m = strongCouplingRate n d β` and `C = strongCouplingPrefactor n d β`.

The left side never exceeds `2 n²`, and `C ≥ 128 n²`, so the bound has content only
once `dist(p, q)` is large compared with `1 / m`, hence only on large enough lattices.
`C` diverges as `β → 0` because the upstream bound carries a factor `1 / α`.

The measurable structure on `U(n)` is the Borel instance declared in
`MassGap/StrongCoupling.lean`, which differs syntactically from Mathlib's subtype
instance; see `docs/references/lattice-gauge-dobrushin/README.md`. -/
theorem unitary_strongCoupling_decay_uniform
    (n : ℕ) (hn : 1 ≤ n) (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β)
    (hβ_small : β < 1 / (32 * (n : ℝ) * ((d : ℝ) - 1))) :
    0 < strongCouplingRate n d β ∧ 0 < strongCouplingPrefactor n d β ∧
      ∀ (N : ℕ) [NeZero N], 2 < N →
        ∀ (plaq : Finset (LatticePlaquette d N)) (p q : LatticePlaquette d N),
          |connected2pt (unitaryGroup (Fin n) ℂ) n d N β plaq
              (plaqObs (unitaryGroup (Fin n) ℂ) n d N p)
              (plaqObs (unitaryGroup (Fin n) ℂ) n d N q)| ≤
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
    have hK := ym_mass_gap_exponential_decay n hn d N hd hN β hβ.le hsmall plaq p q
    have hC : 0 ≤ 32 * (n : ℝ) ^ 2 / (1 - dobrushinAlpha n d β) := by positivity
    have hpow := pow_half_floor_le_exp hα_pos hα_lt (latticePlaquetteDist d N p q)
    refine hK.trans ((mul_le_mul_of_nonneg_left hpow hC).trans (le_of_eq ?_))
    unfold strongCouplingPrefactor strongCouplingRate
    field_simp

end

end SKEFTHawking.LatticeGauge
