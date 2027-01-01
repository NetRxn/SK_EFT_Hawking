import SKEFTHawking.TopologicalBand.MultibandChern

/-!
# The Chern number of the filled bands on a lattice and along a path with a moving level

`MultibandChern` treats fields of projections of any rank. This module applies it to the spectral
projection `fermiProjection μ (H k)` of a gapped Hermitian family `H`.

* `exists_isGridFrame_filledBand`, `filledBandChern_eq_latticeChern`: orthonormal frames of the
  filled bands exist on every grid, and on every sufficiently fine grid the lattice number of Fukui,
  Hatsugai and Suzuki of any such frames is the Chern number of the filled bands.
* `filledBandChern_eq_of_gapped_level_field`, `filledBandChern_eq_of_gapped_level`: the number is
  constant along a path of Hamiltonians if a level that may move with the parameter, and in the
  first form also with the momentum, stays in the gap.
* `filledBandChern_wilsonDirac`, `filledBandChern_wilsonDirac_one_to_three_halves`,
  `filledBandChern_wilsonDirac_two_copies`, `latticeChern_wilsonDirac_two_copies`: the Wilson-Dirac
  field has the number `1` for every mass between `0` and `2`, and two copies have the number `2`.

The grid size depends on the family and is not made explicit. The results are standard; see the
references in `MultibandChern`. No novelty is claimed.
-/

namespace SKEFTHawking.TopologicalBand

open Matrix Set SKEFTHawking.Topological
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The lattice number of the filled bands -/

private theorem contDiff_filled {H : ℝ × ℝ → Matrix ι ι ℂ} (hH : ContDiff ℝ 1 H)
    (hh : ∀ k, (H k).IsHermitian) {μ : ℝ} (hg : ∀ k, μ ∉ spectrum ℝ (H k)) :
    ContDiff ℝ 1 fun k ↦ fermiProjection μ (H k) :=
  contDiff_iff_contDiffAt.mpr fun k ↦
    contDiffAt_fermiProjection one_ne_zero hH.contDiffAt hH.continuous hh (hg k)

/-- **Orthonormal frames of the filled bands exist on every grid.** The number of filled bands is
the rank of the spectral projection at the origin and does not depend on the momentum. -/
theorem exists_isGridFrame_filledBand {H : ℝ × ℝ → Matrix ι ι ℂ} (hH : ContDiff ℝ 1 H)
    (hh : ∀ k, (H k).IsHermitian) {μ : ℝ} (hg : ∀ k, μ ∉ spectrum ℝ (H k)) (n : ℕ) :
    ∃ A : Torus n n → Matrix ι (Fin (fermiProjection μ (H 0)).rank) ℂ,
      IsGridFrame (fun k ↦ fermiProjection μ (H k)) A :=
  exists_isGridFrame (contDiff_filled hH hh hg).continuous (fun _ ↦ fermiProjection_mul_self _ _)
    (fun _ ↦ fermiProjection_isHermitian _ _) n

/-- **The Chern number of the filled bands is the lattice number on every sufficiently fine grid.**
Let `H` be a `C¹` field of Hermitian matrices that agrees on opposite edges of the chart, and let
`μ` lie in the gap. There is an `n₀` such that on every grid with `n ≥ n₀` and for every choice of
orthonormal frames of the filled bands at the grid points all overlap determinants of neighbours
are nonzero, and the lattice number of their phases is the Chern number of the filled bands. Frames
exist by `exists_isGridFrame_filledBand`. -/
theorem filledBandChern_eq_latticeChern {H : ℝ × ℝ → Matrix ι ι ℂ} (hH : ContDiff ℝ 1 H)
    (hh : ∀ k, (H k).IsHermitian) {μ : ℝ} (hg : ∀ k, μ ∉ spectrum ℝ (H k))
    (hx : ∀ r, H (2 * Real.pi, r) = H (0, r)) (hy : ∀ r, H (r, 2 * Real.pi) = H (r, 0)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ {r : ℕ} (A : Torus n n → Matrix ι (Fin r) ℂ),
      IsGridFrame (fun k ↦ fermiProjection μ (H k)) A →
        (∀ ν k, ((A k)ᴴ * A (shift n n ν k)).det ≠ 0) ∧
          projectionChern (fun k ↦ fermiProjection μ (H k)) = latticeChern n n (detLink A) :=
  projectionChern_eq_latticeChern (contDiff_filled hH hh hg)
    (fun _ ↦ fermiProjection_mul_self _ _) (fun r ↦ by simp only [hx]) fun r ↦ by simp only [hy]

/-! ## A level that moves -/

private theorem continuousOn_spec (H : Matrix ι ι ℂ) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ H) := by
  have := H.finite_real_spectrum
  rw [continuousOn_iff_continuous_domRestrict]
  fun_prop

/-- A shift of the energy by `c` shifts the level by `c`. -/
theorem fermiProjection_sub_algebraMap {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ c : ℝ) :
    fermiProjection μ (H - algebraMap ℝ (Matrix ι ι ℂ) c) = fermiProjection (μ + c) H := by
  have hs : IsSelfAdjoint H := hH
  have hc := continuousOn_spec H
  have h : H - algebraMap ℝ (Matrix ι ι ℂ) c = cfc (fun x : ℝ ↦ x - c) H := by
    rw [cfc_sub _ _ H (hc _) (hc _), cfc_id' ℝ H, cfc_const c H]
  have hf : ContinuousOn (fun x : ℝ ↦ if x < μ then (1 : ℝ) else 0)
      ((fun x : ℝ ↦ x - c) '' spectrum ℝ H) := by
    have := (H.finite_real_spectrum.image fun x : ℝ ↦ x - c).to_subtype
    rw [continuousOn_iff_continuous_domRestrict]
    fun_prop
  rw [fermiProjection, h, ← cfc_comp' _ _ H hf (hc _), fermiProjection]
  simp only [sub_lt_iff_lt_add]

private theorem contDiff_level {μ : ℝ × ℝ × ℝ → ℝ} (hμ : ContDiff ℝ 1 μ) :
    ContDiff ℝ 1 fun q ↦ algebraMap ℝ (Matrix ι ι ℂ) (μ q) := by
  simp only [Algebra.algebraMap_eq_smul_one]
  exact hμ.smul contDiff_const

private theorem isHermitian_algebraMap (c : ℝ) : (algebraMap ℝ (Matrix ι ι ℂ) c).IsHermitian := by
  rw [Algebra.algebraMap_eq_smul_one, IsHermitian, conjTranspose_smul, conjTranspose_one,
    star_trivial]

private theorem zero_mem_spectrum_sub {H : Matrix ι ι ℂ} {c : ℝ}
    (h : (0 : ℝ) ∈ spectrum ℝ (H - algebraMap ℝ (Matrix ι ι ℂ) c)) : c ∈ spectrum ℝ H := by
  rw [spectrum.mem_iff] at h ⊢
  rwa [map_zero, zero_sub, neg_sub] at h

private theorem level_endpoints {H : ℝ × ℝ × ℝ → Matrix ι ι ℂ} (hH : ContDiff ℝ 1 H)
    (hh : ∀ q, (H q).IsHermitian) {μ : ℝ × ℝ × ℝ → ℝ} (hμ : ContDiff ℝ 1 μ)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, μ (t, k) ∉ spectrum ℝ (H (t, k)))
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, H (t, 2 * Real.pi, r) = H (t, 0, r))
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, H (t, r, 2 * Real.pi) = H (t, r, 0))
    (hμx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, μ (t, 2 * Real.pi, r) = μ (t, 0, r))
    (hμy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, μ (t, r, 2 * Real.pi) = μ (t, r, 0)) :
    projectionChern (fun k ↦ fermiProjection (μ (0, k)) (H (0, k))) =
      projectionChern fun k ↦ fermiProjection (μ (1, k)) (H (1, k)) := by
  have hf (q : ℝ × ℝ × ℝ) : fermiProjection 0 (H q - algebraMap ℝ (Matrix ι ι ℂ) (μ q)) =
      fermiProjection (μ q) (H q) := by
    rw [fermiProjection_sub_algebraMap (hh _), zero_add]
  have h := filledBandChern_eq_of_gapped
    (H := fun q ↦ H q - algebraMap ℝ (Matrix ι ι ℂ) (μ q)) (μ := 0) (hH.sub (contDiff_level hμ))
    (fun q ↦ (hh q).sub (isHermitian_algebraMap _))
    (fun t ht k h0 ↦ hg t ht k (zero_mem_spectrum_sub h0))
    (fun t ht r ↦ by simp only [hx t ht, hμx t ht]) fun t ht r ↦ by simp only [hy t ht, hμy t ht]
  simpa only [hf] using h

/-- **A level that depends on the parameter and on the momentum.** Let `H (t, k)` be a `C¹` family
of Hermitian matrices and `μ (t, k)` a real `C¹` function, both equal on opposite edges of the
chart, such that `μ (t, k)` is not an eigenvalue of `H (t, k)` for `t ∈ [0, 1]`. Then the Chern
number of the bands below `μ` is the same for all `t ∈ [0, 1]`. The bands below and above `μ` may
overlap in energy at different momenta. -/
theorem filledBandChern_eq_of_gapped_level_field {H : ℝ × ℝ × ℝ → Matrix ι ι ℂ}
    (hH : ContDiff ℝ 1 H) (hh : ∀ q, (H q).IsHermitian) {μ : ℝ × ℝ × ℝ → ℝ} (hμ : ContDiff ℝ 1 μ)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, μ (t, k) ∉ spectrum ℝ (H (t, k)))
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, H (t, 2 * Real.pi, r) = H (t, 0, r))
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, H (t, r, 2 * Real.pi) = H (t, r, 0))
    (hμx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, μ (t, 2 * Real.pi, r) = μ (t, 0, r))
    (hμy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, μ (t, r, 2 * Real.pi) = μ (t, r, 0))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    projectionChern (fun k ↦ fermiProjection (μ (s, k)) (H (s, k))) =
      projectionChern fun k ↦ fermiProjection (μ (t, k)) (H (t, k)) := by
  let c : ℝ → ℝ := fun a ↦ s + a * (t - s)
  have hc (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : c a ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨h0, h1⟩ := ha
    obtain ⟨h2, h3⟩ := hs
    obtain ⟨h4, h5⟩ := ht
    constructor <;> simp only [c] <;> nlinarith
  have hj : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ ↦ (c q.1, q.2) := by
    simp only [c]
    fun_prop
  have h := level_endpoints (H := fun q ↦ H (c q.1, q.2)) (μ := fun q ↦ μ (c q.1, q.2))
    (hH.comp hj) (fun _ ↦ hh _) (hμ.comp hj) (fun a ha ↦ hg _ (hc a ha))
    (fun a ha ↦ hx _ (hc a ha)) (fun a ha ↦ hy _ (hc a ha)) (fun a ha ↦ hμx _ (hc a ha))
    fun a ha ↦ hμy _ (hc a ha)
  have h0 : c 0 = s := by simp [c]
  have h1 : c 1 = t := by simp [c]
  simpa only [h0, h1] using h

/-- **A level that moves with the parameter.** If a `C¹` family `H (t, k)` of Hermitian matrices
agrees on opposite edges and the `C¹` level `μ t` stays in the gap for all `t ∈ [0, 1]`, the Chern
number of the filled bands is the same for all `t ∈ [0, 1]`. -/
theorem filledBandChern_eq_of_gapped_level {H : ℝ × ℝ × ℝ → Matrix ι ι ℂ} (hH : ContDiff ℝ 1 H)
    (hh : ∀ q, (H q).IsHermitian) {μ : ℝ → ℝ} (hμ : ContDiff ℝ 1 μ)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, μ t ∉ spectrum ℝ (H (t, k)))
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, H (t, 2 * Real.pi, r) = H (t, 0, r))
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, H (t, r, 2 * Real.pi) = H (t, r, 0))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    projectionChern (fun k ↦ fermiProjection (μ s) (H (s, k))) =
      projectionChern fun k ↦ fermiProjection (μ t) (H (t, k)) :=
  filledBandChern_eq_of_gapped_level_field (μ := fun q ↦ μ q.1) hH hh (hμ.comp contDiff_fst) hg hx
    hy (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hs ht

/-! ## Examples -/

private def pauliCLM : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := blochPauli
      map_add' := fun a b ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [blochPauli] <;> ring
      map_smul' := fun c a ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [blochPauli] <;> ring }

private theorem wilsonDirac_ne_zero_of_mass {m : ℝ} (h0 : 0 < m) (h2 : m < 2) (p : ℝ × ℝ) :
    wilsonDiracD m p ≠ 0 := by
  intro h
  have h3 : Real.sin p.1 = 0 := congrFun h 0
  have h4 : Real.sin p.2 = 0 := congrFun h 1
  have h5 : m + Real.cos p.1 + Real.cos p.2 = 0 := congrFun h 2
  rcases Real.sin_eq_zero_iff_cos_eq.mp h3 with h6 | h6 <;>
    rcases Real.sin_eq_zero_iff_cos_eq.mp h4 with h7 | h7 <;> rw [h6, h7] at h5 <;> linarith

private theorem contDiff_wilsonPath (a b : ℝ) :
    ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ ↦ blochPauli (wilsonDiracD (a + q.1 * b) q.2) := by
  refine pauliCLM.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · change ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ ↦ Real.sin q.2.1
    fun_prop
  · change ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ ↦ Real.sin q.2.2
    fun_prop
  · change ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ ↦ a + q.1 * b + Real.cos q.2.1 + Real.cos q.2.2
    fun_prop

/-- **The Wilson-Dirac Hamiltonian has the number one for every mass between `0` and `2`.** The gap
is open on the path from mass one to mass `m`, and the number at mass one is
`projectionChern_wilsonDirac_one`. -/
theorem filledBandChern_wilsonDirac {m : ℝ} (h0 : 0 < m) (h2 : m < 2) :
    projectionChern (fun k ↦ fermiProjection 0 (blochPauli (wilsonDiracD m k))) = 1 := by
  have h := filledBandChern_eq_of_gapped (μ := 0) (contDiff_wilsonPath 1 (m - 1))
    (fun _ ↦ blochPauli_isHermitian _)
    (fun t ht k ↦ zero_notMem_spectrum_blochPauli (wilsonDirac_ne_zero_of_mass
      (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2]) k))
    (fun t _ r ↦ by simp [wilsonDiracD]) fun t _ r ↦ by simp [wilsonDiracD]
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at h
  rw [← h]
  simp only [fermiProjection_blochPauli (wilsonDirac_ne_zero_of_mass one_pos one_lt_two _),
    projectionChern_wilsonDirac_one]

/-- **The Wilson-Dirac path from mass one to mass `3/2` with a moving level.** The energies are
shifted by `5 t` and the level `5 t` moves with them. The hypotheses of
`filledBandChern_eq_of_gapped_level` hold on this path and the number of the filled band is one
for all `t ∈ [0, 1]`. At `t = 1` the mass is `3/2`. -/
theorem filledBandChern_wilsonDirac_one_to_three_halves {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    projectionChern (fun k ↦ fermiProjection (5 * t)
      (blochPauli (wilsonDiracD (1 + t * (1 / 2)) k) +
        algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (5 * t))) = 1 := by
  have hl : ContDiff ℝ 1 fun t : ℝ ↦ 5 * t := by fun_prop
  have h := filledBandChern_eq_of_gapped_level (μ := fun t ↦ 5 * t)
    (H := fun q : ℝ × ℝ × ℝ ↦ blochPauli (wilsonDiracD (1 + q.1 * (1 / 2)) q.2) +
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (5 * q.1))
    ((contDiff_wilsonPath 1 (1 / 2)).add (contDiff_level (hl.comp contDiff_fst)))
    (fun q ↦ (blochPauli_isHermitian _).add (isHermitian_algebraMap _)) hl
    (fun a ha k h0 ↦ zero_notMem_spectrum_blochPauli (wilsonDirac_ne_zero_of_mass
      (m := 1 + a * (1 / 2)) (by linarith [ha.1]) (by linarith [ha.2]) k) (by
        rw [spectrum.mem_iff] at h0 ⊢
        rwa [sub_add_cancel_right, ← zero_sub, ← map_zero (algebraMap ℝ _)] at h0))
    (fun a _ r ↦ by simp [wilsonDiracD]) (fun a _ r ↦ by simp [wilsonDiracD]) ht
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  rw [h]
  simpa using filledBandChern_wilsonDirac one_pos one_lt_two

private theorem fermiProjection_of_sq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {r : ℝ} (hr : 0 < r)
    (h2 : H * H = algebraMap ℝ (Matrix ι ι ℂ) (r * r)) :
    fermiProjection 0 H = (2⁻¹ : ℂ) • (1 - (r : ℂ)⁻¹ • H) := by
  have hs : IsSelfAdjoint H := hH
  have hc := continuousOn_spec H
  have hsq : ∀ x ∈ spectrum ℝ H, x * x = r * r := by
    have h : cfc (fun x : ℝ ↦ x * x) H = cfc (fun _ : ℝ ↦ r * r) H := by
      rw [cfc_mul _ _ _ (hc _) (hc _), cfc_id' ℝ _, cfc_const _ _, h2]
    exact fun x hx ↦ (cfc_eq_cfc_iff_eqOn hs (hc _) (hc _)).mp h hx
  have h : fermiProjection 0 H = cfc (fun x : ℝ ↦ 2⁻¹ - (2⁻¹ * r⁻¹) * x) H := by
    refine cfc_congr fun x hx ↦ ?_
    have h3 : (x - r) * (x + r) = 0 := by linear_combination hsq x hx
    rcases mul_eq_zero.mp h3 with h4 | h4
    · obtain rfl : x = r := by linarith
      rw [ite_eq_right hr.not_gt]
      field_simp
      ring
    · obtain rfl : x = -r := by linarith
      rw [ite_eq_left (by linarith)]
      field_simp
      ring
  rw [h, cfc_sub _ _ _ (hc _) (hc _), cfc_const _ _, cfc_const_mul _ _ _ (hc _), cfc_id' ℝ _,
    Algebra.algebraMap_eq_smul_one]
  ext i j
  simp [Matrix.smul_apply, mul_sub, mul_assoc]

/-- Two copies of the Wilson-Dirac Hamiltonian of mass `m`, a four-band Hamiltonian. -/
def wilsonDiracTwoCopies (m : ℝ) (k : ℝ × ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks (blochPauli (wilsonDiracD m k)) 0 0 (blochPauli (wilsonDiracD m k))

private theorem twoCopies_hermitian (m : ℝ) (k : ℝ × ℝ) :
    (wilsonDiracTwoCopies m k).IsHermitian :=
  (blochPauli_isHermitian _).fromBlocks (by simp) (blochPauli_isHermitian _)

private theorem twoCopies_sq (m : ℝ) (k : ℝ × ℝ) :
    wilsonDiracTwoCopies m k * wilsonDiracTwoCopies m k =
      algebraMap ℝ _ (dNormSq (wilsonDiracD m k)) := by
  rw [wilsonDiracTwoCopies, fromBlocks_multiply, blochPauli_sq, Algebra.algebraMap_eq_smul_one,
    ← fromBlocks_one, fromBlocks_smul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero]
  congr 1

private theorem fermiProjection_twoCopies {m : ℝ} (h0 : 0 < m) (h2 : m < 2) (k : ℝ × ℝ) :
    fermiProjection 0 (wilsonDiracTwoCopies m k) =
      fromBlocks (blochProj (wilsonDiracD m k)) 0 0 (blochProj (wilsonDiracD m k)) := by
  have hr := blochPauli_gap_pos _ (wilsonDirac_ne_zero_of_mass h0 h2 k)
  rw [fermiProjection_of_sq (twoCopies_hermitian m k) hr
    (by rw [twoCopies_sq, Real.mul_self_sqrt (dNormSq_nonneg _)]), wilsonDiracTwoCopies, blochProj,
    ← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
    fromBlocks_smul]
  simp [sub_eq_add_neg]

/-- **Two copies have the number two.** The four-band Hamiltonian `wilsonDiracTwoCopies m` with
`0 < m < 2` and two filled bands has the Chern number `2`. -/
theorem filledBandChern_wilsonDirac_two_copies {m : ℝ} (h0 : 0 < m) (h2 : m < 2) :
    projectionChern (fun k ↦ fermiProjection 0 (wilsonDiracTwoCopies m k)) = 2 := by
  have hs : ContDiff ℝ 1 fun p ↦ blochProj (wilsonDiracD m p) :=
    (contDiff_blochProj (contDiff_wilsonDiracD m) (wilsonDirac_ne_zero_of_mass h0 h2)).of_le
      one_le_two
  have h1 := filledBandChern_wilsonDirac h0 h2
  simp only [fermiProjection_blochPauli (wilsonDirac_ne_zero_of_mass h0 h2 _)] at h1
  simp only [fermiProjection_twoCopies h0 h2]
  rw [projectionChern_fromBlocks hs hs, h1]
  norm_num

/-- **The lattice number of two copies is two** on every sufficiently fine grid and for every
choice of orthonormal frames of the two filled bands. All hypotheses of
`filledBandChern_eq_latticeChern` hold for this Hamiltonian. -/
theorem latticeChern_wilsonDirac_two_copies {m : ℝ} (h0 : 0 < m) (h2 : m < 2) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ {r : ℕ}
      (A : Torus n n → Matrix (Fin 2 ⊕ Fin 2) (Fin r) ℂ),
      IsGridFrame (fun k ↦ fermiProjection 0 (wilsonDiracTwoCopies m k)) A →
        latticeChern n n (detLink A) = 2 := by
  have hd : ContDiff ℝ 1 (wilsonDiracTwoCopies m) := by
    let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ fromBlocks A 0 0 A
          map_add' := fun A B ↦ by simp [fromBlocks_add]
          map_smul' := fun c A ↦ by simp [fromBlocks_smul] }
    exact L.contDiff.comp (pauliCLM.contDiff.comp (contDiff_wilsonDiracD m))
  have hg (k : ℝ × ℝ) : (0 : ℝ) ∉ spectrum ℝ (wilsonDiracTwoCopies m k) := by
    have hr := Real.sqrt_pos.mp (blochPauli_gap_pos _ (wilsonDirac_ne_zero_of_mass h0 h2 k))
    have hu : IsUnit (wilsonDiracTwoCopies m k) := by
      refine IsUnit.of_mul_eq_one
        ((dNormSq (wilsonDiracD m k))⁻¹ • wilsonDiracTwoCopies m k) ?_
      rw [mul_smul_comm, twoCopies_sq, Algebra.algebraMap_eq_smul_one, smul_smul,
        inv_mul_cancel₀ hr.ne', one_smul]
    exact spectrum.zero_notMem ℝ hu
  obtain ⟨n₀, hn⟩ := filledBandChern_eq_latticeChern hd (twoCopies_hermitian m) hg
    (fun r ↦ by simp [wilsonDiracTwoCopies, wilsonDiracD])
    fun r ↦ by simp [wilsonDiracTwoCopies, wilsonDiracD]
  refine ⟨n₀, fun n hge _ r A hA ↦ ?_⟩
  have h := (hn n hge A hA).2
  rw [filledBandChern_wilsonDirac_two_copies h0 h2] at h
  exact_mod_cast h.symm

end

end SKEFTHawking.TopologicalBand
