import SKEFTHawking.ADW.SharedPlane
import SKEFTHawking.ADW.SimplicialSource
import SKEFTHawking.ADW.SimplicialResponse

/-!
# A finite-volume obstruction to positivity near zero scalar source

A nonzero mixed entry paired with two homogeneous odd diagonals obstructs
a positive matrix on a neighborhood of zero. A full decomposition of the
degree-weighted action supplies such an entry by the scale identity.

The neighborhood may depend on the patch, coupling and probe family.
No reflection factorization, physical spectrum or volume limit is assumed.
-/

namespace SKEFTHawking.ADW.SimplicialSelection
open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin FiniteGrassmannEvaluation
open Filter Set MeasureTheory Matrix
open scoped Topology ComplexOrder ComplexConjugate
noncomputable section

private theorem psd_bound {C : Matrix (Fin 2) (Fin 2) ℂ} (hp : C.PosSemidef) :
    ‖C 0 1‖ ^ 2 ≤ ‖C 0 0‖ * ‖C 1 1‖ := by
  have h := (Complex.nonneg_iff.mp hp.det_nonneg).1
  have hr : C 1 0 = conj (C 0 1) := (hp.isHermitian.apply 1 0).symm
  rw [det_fin_two, hr, Complex.mul_conj, Complex.sub_re, Complex.ofReal_re] at h
  rw [Complex.sq_norm, ← norm_mul]
  exact (sub_nonneg.mp h).trans (Complex.re_le_norm _)

/-- A strict violation of the minor bound persists near the source value
under any common nonzero normalization. -/
theorem mixed_excludes_near_of_lt {X : Type*} [TopologicalSpace X]
    {p : X} {A B M : X → ℂ} (ha : ContinuousAt A p)
    (hb : ContinuousAt B p) (hm : ContinuousAt M p)
    (h : ‖A p‖ * ‖B p‖ < ‖M p‖ ^ 2) :
    ∀ᶠ t in 𝓝 p, ∀ Z : ℂ, Z ≠ 0 → ∀ C : Matrix (Fin 2) (Fin 2) ℂ,
      C 0 0 = A t / Z → C 1 1 = B t / Z → C 0 1 = M t / Z → ¬ C.PosSemidef := by
  filter_upwards [((hm.norm.pow 2).sub (ha.norm.mul hb.norm)).tendsto.eventually
    (lt_mem_nhds (sub_pos.mpr h))] with t ht
  intro Z hz C a b m hp
  have hd := psd_bound hp
  rw [a,b,m,norm_div,norm_div,norm_div,div_pow, div_mul_div_comm, ← pow_two] at hd
  exact (sub_pos.mp ht).not_ge ((div_le_div_iff_of_pos_right (pow_pos (norm_pos_iff.mpr hz) 2)).mp hd)

/-- No conditioning of the common nonzero normalization can repair this minor. -/
theorem mixed_excludes_near {A B M : ℝ → ℂ} (ha : ContinuousAt A 0)
    (hb : ContinuousAt B 0) (hm : ContinuousAt M 0)
    (za : A 0 = 0) (zb : B 0 = 0) (nz : M 0 ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ Z : ℂ, Z ≠ 0 → ∀ C : Matrix (Fin 2) (Fin 2) ℂ,
      C 0 0 = A t / Z → C 1 1 = B t / Z → C 0 1 = M t / Z → ¬ C.PosSemidef := by
  apply mixed_excludes_near_of_lt ha hb hm
  rw [za, zb, norm_zero, zero_mul]
  exact pow_pos (norm_pos_iff.mpr nz) _

variable {L : Torus} {Ω : Type} [MeasurableSpace Ω]
/-- Only three entries need integrable coefficients. A nonzero mixed numerator
at zero source excludes a positive completion for all sufficiently small sources. -/
theorem mixed_source_exclusion (μ : Measure Ω) (q e b : Ω → Grassmann L)
    (hq : ∀ w, q w ∈ grade L 4) (he : ∀ w, e w ∈ grade L 8)
    (hb : ∀ w, b w ∈ grade L 2)
    (d : Fin 2 → ℕ) (hd : ∀ i, Odd (d i)) (x y : Fin 2 → Ω → Grassmann L)
    (hx : ∀ i w, x i w ∈ grade L (d i)) (hy : ∀ i w, y i w ∈ grade L (d i))
    (cut n : ℕ) (hi : ∀ i j : Fin 2, i ≤ j → ∀ k ≤ n,
      Integrable (coeff q e b (x i * y j) cut k) μ)
    (nz : integrated μ q e b (x 0 * y 1) cut n 0 ≠ 0) :
    let N := fun i j ↦ integrated μ q e b (x i * y j) cut n
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ Z : ℂ, Z ≠ 0 → ∀ C : Matrix (Fin 2) (Fin 2) ℂ,
      C 0 0 = N 0 0 t / Z → C 1 1 = N 1 1 t / Z →
      C 0 1 = N 0 1 t / Z → ¬ C.PosSemidef := by
  intro N
  have cont (i j : Fin 2) (h : i ≤ j) : ContinuousAt (N i j) 0 :=
    (differentiable_integrated μ q e b _ cut n (hi i j h)).continuous.continuousAt
  have diag (i : Fin 2) : N i i 0 = 0 := by
    unfold N integrated
    refine Eq.trans ?_ (show (∫ _ : Ω, (0 : ℂ) ∂μ) = 0 by simp)
    apply integral_congr_ae
    filter_upwards with w
    have hg := inserted_diagonal_odd (hq w) (he w) (hd i) (hx i w) (hy i w) (hb w) cut n 0
    rw [neg_zero] at hg
    change inserted cut n (q w) (e w) (b w) (x i w * y i w) 0 = 0
    linear_combination hg / 2
  exact mixed_excludes_near (cont 0 0 le_rfl) (cont 1 1 le_rfl)
    (cont 0 1 (by decide)) (diag 0) (diag 1) nz

/-- Any fixed odd probe family realizing the entire marked action fails
positivity throughout a source neighborhood. The normalization may vary. -/
theorem marked_near {ι κ : Type} [Fintype ι] [Fintype κ]
    (μ : Measure Ω) (q e b : Ω → Grassmann L)
    (hq : ∀ w, q w ∈ grade L 4) (he : ∀ w, e w ∈ grade L 8)
    (hb : ∀ w, b w ∈ grade L 2)
    (hc : ∀ w, Commute (q w + e w) (marked (q w) (e w)))
    (d : ι → ℕ) (hd : ∀ i, Odd (d i)) (x y : ι → Ω → Grassmann L)
    (hx : ∀ i w, x i w ∈ grade L (d i)) (hy : ∀ i w, y i w ∈ grade L (d i))
    (u v : κ → ι)
    (split : ∀ w, marked (q w) (e w) = ∑ k, x (u k) w * y (v k) w)
    (n : ℕ) (hi : ∀ i j, ∀ k ≤ n, Integrable (coeff q e b (x i * y j) (2 * volume L) k) μ)
    (hz : (∫ w, berezin L (nilExp (2 * volume L) (q w + e w)) ∂μ) ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ Z : ℂ, Z ≠ 0 → ∀ C : Matrix ι ι ℂ,
      (∀ i j, C i j = integrated μ q e b (x i * y j) (2 * volume L) n t / Z) →
      ¬ C.PosSemidef := by
  have ex : ∃ i j, integrated μ q e b (x i * y j) (2 * volume L) n 0 ≠ 0 := by
    by_contra! h
    apply no_positive_marked_pairing μ q e hq he hc d hd x y hx hy u v split hz
      (fun k ↦ ?_) 0 (fun i j ↦ ?_) (.zero)
    · have hi0 := hi (u k) (v k) 0 (Nat.zero_le _)
      unfold coeff at hi0
      simpa only [Pi.mul_apply, pow_zero, mul_one] using hi0
    · have van := h i j
      simp [integrated, inserted] at van
      simp [van]
  obtain ⟨i,j,hij⟩ := ex
  let r : Fin 2 → ι := ![i,j]
  have near := mixed_source_exclusion μ q e b hq he hb (d ∘ r) (fun k ↦ hd (r k))
    (x ∘ r) (y ∘ r) (fun k ↦ hx (r k)) (fun k ↦ hy (r k)) (2 * volume L) n
    (fun k l _ ↦ hi (r k) (r l)) hij
  filter_upwards [near] with t ht
  intro Z hZ C entries hp
  exact ht Z hZ (C.submatrix r r) (entries i i) (entries j j) (entries i j) (hp.submatrix r)

end
end SKEFTHawking.ADW.SimplicialSelection

namespace SKEFTHawking.ADW.StrictTip

open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin
open Filter MeasureTheory Matrix SimplicialSelection
open scoped Topology ComplexOrder

variable {L : Torus} {Ω : Type} [MeasurableSpace Ω]

/-- A surviving vacuum-to-tip numerator at a zero of the partition
polynomial excludes positivity for the pair consisting of the identity and
the full diagonal probe at one site. The reflected tip contributes through
the continuous tip-to-tip numerator. -/
theorem normalized_tip_excludes_near
    (μ : Measure Ω) (q e b : Ω → Grassmann L) (x : Site L)
    (Θ : Grassmann L → Grassmann L) (hΘ : Θ 1 = 1) (cut n : ℕ) (p : ℝ)
    (hiZ : ∀ k ≤ n, Integrable (coeff q e b 1 cut k) μ)
    (hiN : ∀ k ≤ n, Integrable (coeff q e b (fun _ ↦ SharedPlane.probe {x}) cut k) μ)
    (hiD : ∀ k ≤ n, Integrable (coeff q e b
      (fun _ ↦ Θ (SharedPlane.probe {x}) * SharedPlane.probe {x}) cut k) μ)
    (hz : integrated μ q e b 1 cut n p = 0)
    (hn : integrated μ q e b (fun _ ↦ SharedPlane.probe {x}) cut n p ≠ 0) :
    let T := SharedPlane.probe {x}
    let F : Fin 2 → Grassmann L := ![1, T]
    let Z := integrated μ q e b 1 cut n
    ∀ᶠ t in 𝓝 p, Z t ≠ 0 →
      let C : Matrix (Fin 2) (Fin 2) ℂ := fun i j ↦
        normalized μ q e b (fun _ ↦ Θ (F i)) (fun _ ↦ F j) cut n t
      ¬ C.PosSemidef := by
  intro T F Z
  let N := integrated μ q e b (fun _ ↦ T) cut n
  let D := integrated μ q e b (fun _ ↦ Θ T * T) cut n
  have hZ : ContinuousAt Z p :=
    (differentiable_integrated μ q e b 1 cut n hiZ).continuous.continuousAt
  have hN : ContinuousAt N p :=
    (differentiable_integrated μ q e b _ cut n hiN).continuous.continuousAt
  have hD : ContinuousAt D p :=
    (differentiable_integrated μ q e b _ cut n hiD).continuous.continuousAt
  have hlt : ‖Z p‖ * ‖D p‖ < ‖N p‖ ^ 2 := by
    change Z p = 0 at hz
    rw [hz, norm_zero, zero_mul]
    exact pow_pos (norm_pos_iff.mpr hn) _
  have hF0 : F 0 = 1 := rfl
  have hF1 : F 1 = T := rfl
  filter_upwards [mixed_excludes_near_of_lt hZ hD hN hlt] with t ht
  intro hzt C
  apply ht (Z t) hzt C
  · simp [C, normalized, hF0, hΘ, Z, ← Pi.one_def]
  · simp [C, normalized, hF1, D, Z, Pi.mul_def]
  · simp [C, normalized, hF0, hF1, hΘ, N, Z, Pi.mul_def]

end SKEFTHawking.ADW.StrictTip
