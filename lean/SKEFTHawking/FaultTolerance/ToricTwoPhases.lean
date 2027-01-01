/-
Two phases of the spin model of the toric code: the Ising model on the torus.

The spin model of the toric code (`CSSTwoPhases`) has one spin on every vertex of the `L × L`
torus and one term for every edge, the product of the spins at its two ends. So it is the
two-dimensional nearest-neighbour Ising model with inverse temperature `β`
(`isingTorus_eq_spinSum`). The class of `twist` reverses the sign of the `L` bonds that cross one
horizontal line: antiperiodic instead of periodic boundary conditions in one direction.

* `toric_classRatio_le`: for `3 exp (-2β) < 1` and
  `ε = (2/3) L (3 exp (-2β))^L / (1 - 3 exp (-2β)) < 1`, every nontrivial twist has
  `Z_c / Z_0 ≤ ε / (1 - ε)`.
* `toric_le_classRatio`: for `0 ≤ β` and `3 tanh β < 1`, every twist has
  `1 - (4/3) L (3 tanh β)^L / (1 - 3 tanh β) ≤ Z_c / Z_0`.
* `ising_two_phases`: the ratio of the antiperiodic to the periodic partition function tends to
  `0` for `β > (1/2) log 3 ≈ 0.5493` and to `1` for `0 ≤ β < (1/2) log 2 ≈ 0.3466`.
* `ising_example`: values of the bounds on the `10 × 10` torus.

Limits. Only ratios of finite sums and their limits. Nothing is proved for `(1/2) log 2 ≤ β ≤
(1/2) log 3`, about a single transition or its location, or about the free energy. The exact
critical value `(1/2) log (1 + √2) ≈ 0.4407` (Kramers and Wannier 1941; Onsager 1944) lies in this
interval and is not proved here. For `L = 1` the two ends of an edge coincide and for `L = 2` two
edges join the same pair of vertices; the identities hold as stated also there.

Prior work. F. Wegner, J. Math. Phys. 12, 2259 (1971); G. 't Hooft, Nucl. Phys. B 153, 141
(1979); E. Dennis, A. Kitaev, A. Landahl and J. Preskill, J. Math. Phys. 43, 4452 (2002);
Y. Jiang, I. Dumer, A. A. Kovalev and L. P. Pryadko, arXiv:1805.00644. The contour argument is
due to R. Peierls (1936) and R. Griffiths (1964). No novelty is claimed.
-/

import SKEFTHawking.FaultTolerance.CSSTwoPhases
import SKEFTHawking.FaultTolerance.ToricCodeThreshold

namespace SKEFTHawking.FaultTolerance.ToricCode

open Finset Matrix Filter
open scoped Topology

/-! ### The antiperiodic class -/

/-- The vertical edges from the row `y = 0` to the row `y = 1`. -/
def twist (L : ℕ) : Edge L → ZMod 2 := fun e => if e.1.2 = 0 ∧ e.2 = true then 1 else 0

/-- Every face has an even number of edges in the twist. -/
theorem faceMatrix_mulVec_twist (L : ℕ) [NeZero L] : (code L).HZ *ᵥ twist L = 0 := by
  funext s
  have h := starMatrix_mulVec_dual (twist L) (-s)
  rw [neg_neg] at h
  refine h.symm.trans ?_
  rw [starMatrix_mulVec]
  simp only [Function.comp, dual, Equiv.coe_fn_mk, twist, Bool.not_false, Bool.not_true, and_true,
    Bool.false_eq_true, and_false, ite_false, add_zero, Prod.snd_neg, Prod.neg_mk]
  exact CharTwo.add_self_eq_zero _

/-- The twist is not a sum of vertex stars: it meets the vertical loop `x = 0` once. -/
theorem twist_notMem (L : ℕ) [NeZero L] : twist L ∉ CSSCode.rowSpace (code L).HX := by
  intro hmem
  let g : Edge L → ZMod 2 := fun e => if e.1.1 = 0 ∧ e.2 = true then 1 else 0
  have hg : (code L).HX *ᵥ g = 0 := by
    funext s
    change (starMatrix *ᵥ g) s = 0
    rw [starMatrix_mulVec]
    simp only [g, and_true, Bool.false_eq_true, and_false, ite_false, add_zero, zero_add]
    exact CharTwo.add_self_eq_zero _
  have h := dotProduct_eq_zero_of_mem_rowSpace hg hmem
  have h1 : g ⬝ᵥ twist L = g ((0, 0), true) * twist L ((0, 0), true) := by
    refine sum_eq_single _ (fun e _ he => ?_) fun h => absurd (mem_univ _) h
    obtain ⟨⟨x, y⟩, b⟩ := e
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> cases b <;> simp_all [g, twist]
  rw [h1] at h
  simp [g, twist] at h

/-! ### Bounds for one torus -/

/-- The bound `shareBound` for the toric code: `n = 2 L²`, row weight `4`, distance `L`. -/
theorem shareBound_toric (L : ℕ) [NeZero L] (x : ℝ) :
    shareBound (Fintype.card (Edge L)) 4 L x = 2 / 3 * L * ((3 * x) ^ L / (1 - 3 * x)) := by
  have hcard : (Fintype.card (Edge L) : ℝ) = 2 * (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast; ring
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [shareBound, hcard, show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num]
  congr 1
  field_simp

/-- **Low temperature on a finite torus.** For `3 exp (-2β) < 1` and
`ε = (2/3) L (3 exp (-2β))^L / (1 - 3 exp (-2β)) < 1`, every nontrivial class `c` of bonds with
reversed sign has `Z_c / Z_0 ≤ ε / (1 - ε)`. -/
theorem toric_classRatio_le (L : ℕ) [NeZero L] {β : ℝ} (hy : 3 * Real.exp (-2 * β) < 1)
    (hε : 2 / 3 * L * ((3 * Real.exp (-2 * β)) ^ L / (1 - 3 * Real.exp (-2 * β))) < 1)
    {c : Edge L → ZMod 2} (hc : (code L).HZ *ᵥ c = 0) (hcW : c ∉ CSSCode.rowSpace (code L).HX) :
    (code L).classRatio β c ≤
      2 / 3 * L * ((3 * Real.exp (-2 * β)) ^ L / (1 - 3 * Real.exp (-2 * β))) /
        (1 - 2 / 3 * L * ((3 * Real.exp (-2 * β)) ^ L / (1 - 3 * Real.exp (-2 * β)))) := by
  rw [← shareBound_toric] at hε ⊢
  exact (code L).classRatio_le (by norm_num) NeZero.one_le faceMatrix_row_card
    (distanceAtLeast L).1 (by rwa [show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num]) hε hc hcW

/-- **High temperature on a finite torus.** For `0 ≤ β` and `3 tanh β < 1`, every class `c` of
bonds with reversed sign has `1 - (4/3) L (3 tanh β)^L / (1 - 3 tanh β) ≤ Z_c / Z_0`. The ratio is
at most one by `CSSCode.classRatio_le_one`. -/
theorem toric_le_classRatio (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) (hy : 3 * Real.tanh β < 1)
    {c : Edge L → ZMod 2} (hc : (code L).HZ *ᵥ c = 0) :
    1 - 4 / 3 * L * ((3 * Real.tanh β) ^ L / (1 - 3 * Real.tanh β)) ≤
      (code L).classRatio β c := by
  have h := (code L).le_classRatio (w := 4) (by norm_num) NeZero.one_le starMatrix_row_card
    (distanceAtLeast L).2 hβ (by rwa [show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num]) hc
  rw [shareBound_toric] at h
  linarith

/-! ### The Ising model -/

/-- The partition function of the nearest-neighbour Ising model on the `L × L` torus with spins
`(-1)^(σ p)` and coupling `β`. The `L` vertical bonds from the row `y = 0` to the row `y = 1` have
the coupling `κ β`: `κ = 1` is the periodic and `κ = -1` the antiperiodic model. -/
noncomputable def isingTorus (L : ℕ) [NeZero L] (β κ : ℝ) : ℝ :=
  ∑ σ : Site L → ZMod 2, Real.exp (β * ∑ p : Site L,
    (bsign (σ p) * bsign (σ (p.1 + 1, p.2)) +
      (if p.2 = 0 then κ else 1) * (bsign (σ p) * bsign (σ (p.1, p.2 + 1)))))

/-- The term of an edge is the product of the spins at its two ends. -/
theorem vecMul_starMatrix {L : ℕ} [NeZero L] (σ : Site L → ZMod 2) (p : Site L) :
    (σ ᵥ* starMatrix) (p, false) = σ p + σ (p.1 + 1, p.2) ∧
      (σ ᵥ* starMatrix) (p, true) = σ p + σ (p.1, p.2 + 1) := by
  have h1 : ∀ s : Site L, p = (s.1 - 1, s.2) ↔ s = (p.1 + 1, p.2) := fun s => by
    simp only [Prod.ext_iff, eq_sub_iff_add_eq]
    exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  have h2 : ∀ s : Site L, p = (s.1, s.2 - 1) ↔ s = (p.1, p.2 + 1) := fun s => by
    simp only [Prod.ext_iff, eq_sub_iff_add_eq]
    exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  constructor <;>
    simp [vecMul, dotProduct, starMatrix, mul_add, sum_add_distrib, h1, h2]

/-- **The spin model of the toric code is the Ising model on the torus.** The trivial class gives
the periodic partition function and the class of `twist` the antiperiodic one. -/
theorem isingTorus_eq_spinSum (L : ℕ) [NeZero L] (β : ℝ) :
    isingTorus L β 1 = spinSum (code L).HX β 0 ∧
      isingTorus L β (-1) = spinSum (code L).HX β (twist L) := by
  have h : ∀ (σ : Site L → ZMod 2) (p : Site L),
      (σ ᵥ* (code L).HX) (p, false) = σ p + σ (p.1 + 1, p.2) ∧
        (σ ᵥ* (code L).HX) (p, true) = σ p + σ (p.1, p.2 + 1) := vecMul_starMatrix
  constructor <;>
  · refine sum_congr rfl fun σ _ => ?_
    congr 2
    refine (sum_congr rfl fun p _ => ?_).trans (Fintype.sum_prod_type _).symm
    rw [Fintype.sum_bool, (h σ p).1, (h σ p).2, add_comm]
    by_cases hp : p.2 = 0 <;> simp [twist, hp, bsign_add, bsign_one]

/-- The ratio of the antiperiodic to the periodic partition function is the ratio of classes. -/
theorem isingTorus_div (L : ℕ) [NeZero L] (β : ℝ) :
    isingTorus L β (-1) / isingTorus L β 1 = (code L).classRatio β (twist L) := by
  rw [(isingTorus_eq_spinSum L β).1, (isingTorus_eq_spinSum L β).2,
    CSSCode.spinSum_div_eq_classRatio]

/-- The side length grows faster than the logarithm of the number of edges. -/
theorem tendsto_side_div_log :
    Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) / Real.log (Fintype.card (Edge (j + 1)))) atTop
      atTop := by
  have h1 : Tendsto (fun j : ℕ => √((j + 1 : ℕ) : ℝ) / 8) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono (fun j => ?_) h1
  set r := √((j + 1 : ℕ) : ℝ) with hr
  have hL : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 j
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 hL
  have hr2 : r ^ 2 = ((j + 1 : ℕ) : ℝ) := Real.sq_sqrt (by linarith)
  have hcard : (Fintype.card (Edge (j + 1)) : ℝ) = 2 * r ^ 4 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]
    push_cast; ring
  have h4 : 1 ≤ r ^ 4 := one_le_pow₀ hr1
  have hpos : 0 < Real.log (2 * r ^ 4) := Real.log_pos (by linarith)
  have hle : Real.log (2 * r ^ 4) ≤ 8 * r := by
    calc Real.log (2 * r ^ 4) ≤ Real.log ((2 * r) ^ 4) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = 4 * Real.log (2 * r) := by rw [Real.log_pow]; norm_num
      _ ≤ 4 * (2 * r) := by
          have := Real.log_le_sub_one_of_pos (show 0 < 2 * r by positivity)
          linarith
      _ = 8 * r := by ring
  rw [hcard, ← hr2, le_div_iff₀ hpos]
  nlinarith

/-- The first window is `β > (1/2) log 3`. -/
theorem three_mul_exp_lt_one_iff (β : ℝ) :
    3 * Real.exp (-2 * β) < 1 ↔ 1 / 2 * Real.log 3 < β := by
  have h : 3 * Real.exp (-2 * β) = Real.exp (Real.log 3 - 2 * β) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num), neg_mul]
  rw [h, Real.exp_lt_one_iff]
  constructor <;> intro h <;> linarith

/-- The second window is `β < (1/2) log 2`. -/
theorem three_mul_tanh_lt_one_iff (β : ℝ) :
    3 * Real.tanh β < 1 ↔ β < 1 / 2 * Real.log 2 := by
  have h0 := Real.exp_pos (-2 * β)
  have h1 : 3 * Real.tanh β < 1 ↔ 1 / 2 < Real.exp (-2 * β) := by
    rw [← one_sub_div_one_add_exp, mul_div_assoc', div_lt_one (by positivity)]
    constructor <;> intro h <;> linarith
  rw [h1, ← Real.log_lt_iff_lt_exp (by norm_num), one_div, Real.log_inv]
  constructor <;> intro h <;> linarith

/-- **Two phases of the Ising model on the torus.** The ratio of the antiperiodic to the periodic
partition function on the `L × L` torus, `L = j + 1`, tends to `0` for `β > (1/2) log 3` and to
`1` for `0 ≤ β < (1/2) log 2`. -/
theorem ising_two_phases :
    (∀ β : ℝ, 1 / 2 * Real.log 3 < β →
      Tendsto (fun j : ℕ => isingTorus (j + 1) β (-1) / isingTorus (j + 1) β 1) atTop (𝓝 0)) ∧
    ∀ β : ℝ, 0 ≤ β → β < 1 / 2 * Real.log 2 →
      Tendsto (fun j : ℕ => isingTorus (j + 1) β (-1) / isingTorus (j + 1) β 1) atTop (𝓝 1) := by
  simp only [isingTorus_div]
  obtain ⟨hA, hB⟩ := CSSCode.two_phases (l := atTop) (fun j : ℕ => code (j + 1)) (w := 4)
    (w' := 4) (by norm_num) (by norm_num) (fun _ => faceMatrix_row_card)
    (fun _ => starMatrix_row_card) (d := fun j => j + 1) (d' := fun j => j + 1)
    (fun j => (distanceAtLeast (j + 1)).1) (fun j => (distanceAtLeast (j + 1)).2)
    tendsto_side_div_log tendsto_side_div_log (fun j => faceMatrix_mulVec_twist (j + 1))
    (fun j => twist_notMem (j + 1))
  have h3 : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
  rw [h3] at hA hB
  exact ⟨fun β h => hA β ((three_mul_exp_lt_one_iff β).2 h),
    fun β h0 h => hB β h0 ((three_mul_tanh_lt_one_iff β).2 h)⟩

/-- **The bounds on the `10 × 10` torus.** At `β = 1` the antiperiodic partition function is at
most `1/500` of the periodic one. At `β = 1/10` it is at least `999/1000` of it. These
bounds are far from sharp. -/
theorem ising_example :
    isingTorus 10 1 (-1) / isingTorus 10 1 1 ≤ 1 / 500 ∧
      999 / 1000 ≤ isingTorus 10 (1 / 10) (-1) / isingTorus 10 (1 / 10) 1 := by
  rw [isingTorus_div, isingTorus_div]
  constructor
  · have h0 := Real.exp_pos (-2 * 1)
    have h1 : 3 * Real.exp (-2 * 1) ≤ 41 / 100 := by
      have h2 : Real.exp (-2 * 1) = Real.exp (-1) * Real.exp (-1) := by
        rw [← Real.exp_add]; norm_num
      have h3 := Real.exp_neg_one_lt_d9
      have h4 := Real.exp_pos (-1)
      rw [h2]; nlinarith
    have hε : 2 / 3 * ((10 : ℕ) : ℝ) * ((3 * Real.exp (-2 * 1)) ^ 10 / (1 - 3 * Real.exp (-2 * 1)))
        ≤ 1 / 600 := by
      calc _ ≤ 2 / 3 * ((10 : ℕ) : ℝ) * ((41 / 100) ^ 10 / (1 - 41 / 100)) := by gcongr
        _ ≤ _ := by norm_num
    refine (toric_classRatio_le 10 (β := 1) (h1.trans_lt (by norm_num)) (by linarith)
      (faceMatrix_mulVec_twist 10) (twist_notMem 10)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  · have ht0 : 0 ≤ Real.tanh (1 / 10) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.2 (by norm_num)) (Real.cosh_pos _).le
    have h1 : 3 * Real.tanh (1 / 10) ≤ 1 / 3 := by
      have h2 := Real.add_one_le_exp (-2 * (1 / 10) : ℝ)
      rw [← one_sub_div_one_add_exp, mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    have hε : 4 / 3 * ((10 : ℕ) : ℝ) *
        ((3 * Real.tanh (1 / 10)) ^ 10 / (1 - 3 * Real.tanh (1 / 10))) ≤ 1 / 1000 := by
      calc _ ≤ 4 / 3 * ((10 : ℕ) : ℝ) * ((1 / 3) ^ 10 / (1 - 1 / 3)) := by gcongr
        _ ≤ _ := by norm_num
    have h := toric_le_classRatio 10 (β := 1 / 10) (by norm_num) (by linarith)
      (faceMatrix_mulVec_twist 10)
    linarith

end SKEFTHawking.FaultTolerance.ToricCode
