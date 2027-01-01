import SKEFTHawking.DKMBootstrap.BECInteractingWallFock
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Transition-energy tails of the finite-box density response

The spectral parameter and cutoff are in energy units. The positive paired first
moment is ∑ 2 Δ w, equal to 2 ℏ² times the angular-frequency moment in Eq. (26)
of the reviewed finite-box state argument.

The wall-sector results take the interacting eigenbasis, shifted spectral
form expansion and wall form product rule from that argument. The cutoff
acts on energy differences in a fixed particle sector.
-/

namespace SKEFTHawking.DKMBootstrap.BECResponseTail

noncomputable section

open scoped ContDiff

variable {ι : Type*}

/-- First-moment contribution of one positive transition after pairing. -/
def firstMoment (Δ w : ℝ) : ℝ := 2 * Δ * w

/-- The angular-frequency line is at Δ/ℏ with retarded spectral weight w/ℏ.
Its positive first moment differs from the paired energy moment by 2ℏ². -/
theorem angular_first_moment (gap weight : ι → ℝ) {ℏ : ℝ} (hℏ : 0 < ℏ)
    (hm : Summable (fun i ↦ firstMoment (gap i) (weight i))) :
    Summable (fun i ↦ (gap i / ℏ) * (weight i / ℏ)) ∧
      (∑' i, (gap i / ℏ) * (weight i / ℏ)) =
        (∑' i, firstMoment (gap i) (weight i)) / (2 * ℏ^2) := by
  have heq (i : ι) : (gap i / ℏ) * (weight i / ℏ) =
      firstMoment (gap i) (weight i) / (2 * ℏ^2) := by
    unfold firstMoment
    field_simp
  exact ⟨(hm.div_const _).congr (fun i ↦ (heq i).symm),
    by simp only [heq, tsum_div_const]⟩

/-- A transition at the cutoff is retained. -/
def dispersionTailTerm (Λ Δ w : ℝ) (z : ℂ) : ℂ :=
  if Λ < Δ then (firstMoment Δ w : ℂ) / ((Δ : ℂ)^2 - z^2) else 0

/-- The paired sine term uses the +i/ℏ retarded convention. -/
def retardedTailTerm (Λ Δ w ℏ t : ℝ) : ℝ :=
  if Λ < Δ ∧ 0 ≤ t then (2 * w / ℏ) * Real.sin (Δ * t / ℏ) else 0

private theorem norm_tsum_le_budget
    {E : Type*} [SeminormedAddCommGroup E] [CompleteSpace E]
    {f : ι → E} {m : ι → ℝ} (hm : Summable m) {d S : ℝ}
    (hd : 0 < d) (hS : (∑' i, m i) ≤ S) (h : ∀ i, ‖f i‖ ≤ m i / d) :
    Summable (fun i ↦ ‖f i‖) ∧ ‖∑' i, f i‖ ≤ S / d := by
  have hmajor : Summable (fun i ↦ m i / d) := by
    simp only [div_eq_mul_inv]
    exact hm.mul_right _
  have habs := Summable.of_nonneg_of_le (fun i ↦ norm_nonneg (f i)) h hmajor
  refine ⟨habs, (norm_tsum_le_tsum_norm habs).trans ?_⟩
  calc
    (∑' i, ‖f i‖) ≤ ∑' i, m i / d := habs.tsum_le_tsum h hmajor
    _ = (∑' i, m i) / d := by simp only [div_eq_mul_inv, tsum_mul_right]
    _ ≤ S / d := div_le_div_of_nonneg_right hS hd.le

private theorem dispersionTailTerm_le {Λ B Δ w : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ B) (hBΛ : B < Λ) (hΔ : 0 ≤ Δ) (hw : 0 ≤ w) :
    ‖dispersionTailTerm Λ Δ w z‖ ≤ firstMoment Δ w / (Λ^2 - B^2) := by
  have hB : 0 ≤ B := (norm_nonneg z).trans hz
  have hΛ : 0 < Λ := hB.trans_lt hBΛ
  have hd : 0 < Λ^2 - B^2 := sub_pos.mpr (by gcongr)
  have hm : 0 ≤ firstMoment Δ w := by unfold firstMoment; positivity
  by_cases hcut : Λ < Δ
  · have hden : Λ^2 - B^2 ≤ ‖(Δ : ℂ)^2 - z^2‖ := calc
      Λ^2 - B^2 ≤ Δ^2 - ‖z‖^2 := sub_le_sub (by gcongr) (by gcongr)
      _ = ‖(Δ : ℂ)^2‖ - ‖z^2‖ := by
        rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔ]
      _ ≤ _ := norm_sub_norm_le _ _
    rw [dispersionTailTerm, if_pos hcut, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hm]
    exact div_le_div_of_nonneg_left hm hd hden
  · rw [dispersionTailTerm, if_neg hcut, norm_zero]
    exact div_nonneg hm hd.le

private theorem retardedTailTerm_le {Λ Δ w ℏ t : ℝ}
    (hΛ : 0 < Λ) (hℏ : 0 < ℏ) (hΔ : 0 ≤ Δ) (hw : 0 ≤ w) :
    ‖retardedTailTerm Λ Δ w ℏ t‖ ≤ firstMoment Δ w / (ℏ * Λ) := by
  have hm : 0 ≤ firstMoment Δ w := by unfold firstMoment; positivity
  by_cases hcut : Λ < Δ ∧ 0 ≤ t
  · have hp : 0 ≤ 2 * w / ℏ := by positivity
    rw [retardedTailTerm, if_pos hcut, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    calc
      (2 * w / ℏ) * |Real.sin (Δ * t / ℏ)| ≤ (2 * w / ℏ) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hp
      _ = 2 * w / ℏ := mul_one _
      _ ≤ firstMoment Δ w / (ℏ * Λ) := by
        apply (le_div_iff₀ (mul_pos hℏ hΛ)).2
        calc
          (2 * w / ℏ) * (ℏ * Λ) = (2 * w) * Λ := by field_simp
          _ ≤ (2 * w) * Δ := mul_le_mul_of_nonneg_left hcut.1.le (by positivity)
          _ = firstMoment Δ w := by unfold firstMoment; ring
  · rw [retardedTailTerm, if_neg hcut, norm_zero]
    exact div_nonneg hm (mul_pos hℏ hΛ).le

/-- Absolute convergence and the uniform dispersion tail bound on the closed
disk of energy radius B, strictly inside the positive cutoff. -/
theorem dispersion_tail_bound (gap weight : ι → ℝ) {Λ B S : ℝ} {z : ℂ}
    (hgap : ∀ i, 0 ≤ gap i) (hw : ∀ i, 0 ≤ weight i)
    (hm : Summable (fun i ↦ firstMoment (gap i) (weight i)))
    (hS : (∑' i, firstMoment (gap i) (weight i)) ≤ S)
    (hz : ‖z‖ ≤ B) (hBΛ : B < Λ) :
    Summable (fun i ↦ ‖dispersionTailTerm Λ (gap i) (weight i) z‖) ∧
      ‖∑' i, dispersionTailTerm Λ (gap i) (weight i) z‖ ≤ S / (Λ^2 - B^2) := by
  have hB : 0 ≤ B := (norm_nonneg z).trans hz
  exact norm_tsum_le_budget hm (sub_pos.mpr (by gcongr)) hS
    (fun i ↦ dispersionTailTerm_le hz hBΛ (hgap i) (hw i))

/-- Absolute convergence and a uniform in time bound, including the retarded
zero for negative times. -/
theorem retarded_tail_bound (gap weight : ι → ℝ) {Λ ℏ t S : ℝ}
    (hgap : ∀ i, 0 ≤ gap i) (hw : ∀ i, 0 ≤ weight i)
    (hm : Summable (fun i ↦ firstMoment (gap i) (weight i)))
    (hS : (∑' i, firstMoment (gap i) (weight i)) ≤ S)
    (hΛ : 0 < Λ) (hℏ : 0 < ℏ) :
    Summable (fun i ↦ ‖retardedTailTerm Λ (gap i) (weight i) ℏ t‖) ∧
      ‖∑' i, retardedTailTerm Λ (gap i) (weight i) ℏ t‖ ≤ S / (ℏ * Λ) :=
  norm_tsum_le_budget hm (mul_pos hℏ hΛ) hS
    (fun i ↦ retardedTailTerm_le hΛ hℏ (hgap i) (hw i))

/-- Canonical Boltzmann weights before division by the partition sum. -/
def boltzmann (energy : ι → ℝ) (β : ℝ) (j : ι) : ℝ := Real.exp (-β * energy j)

/-- The normalized Gibbs population of the given energy label. -/
def gibbsProbability (energy : ι → ℝ) (β : ℝ) (j : ι) : ℝ :=
  boltzmann energy β j / ∑' k, boltzmann energy β k

theorem gibbs_probability_sum [Nonempty ι] (energy : ι → ℝ) (β : ℝ)
    (hZ : Summable (boltzmann energy β)) :
    Summable (gibbsProbability energy β) ∧ (∑' j, gibbsProbability energy β j) = 1 := by
  have hpos (j : ι) : 0 < boltzmann energy β j := Real.exp_pos _
  have hZpos := hZ.tsum_pos (fun j ↦ (hpos j).le) (Classical.choice ‹Nonempty ι›) (hpos _)
  refine ⟨hZ.div_const _, ?_⟩
  simp only [gibbsProbability, div_eq_mul_inv, tsum_mul_right, mul_inv_cancel₀ hZpos.ne']

theorem gibbs_probability_antitone (energy : ι → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    {j k : ι} (hE : energy j ≤ energy k) :
    gibbsProbability energy β k ≤ gibbsProbability energy β j := by
  have hp : ∀ j, 0 ≤ boltzmann energy β j := fun _ ↦ (Real.exp_pos _).le
  apply div_le_div_of_nonneg_right _ (tsum_nonneg hp)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left hE (neg_nonpos.mpr hβ)

/-- The upward gap extended by zero to all ordered pairs. -/
def upwardGap (energy : ι → ℝ) (i : ι × ι) : ℝ :=
  max 0 (energy i.2 - energy i.1)

/-- Each distinct-energy pair contributes in its upward orientation only. -/
def upwardWeight (energy probability : ι → ℝ) (intensity : ι → ι → ℝ)
    (i : ι × ι) : ℝ :=
  if energy i.1 < energy i.2 then (probability i.1 - probability i.2) * intensity i.1 i.2
  else 0

theorem upwardWeight_nonneg {energy probability : ι → ℝ} {intensity : ι → ι → ℝ}
    (hp : ∀ ⦃j k⦄, energy j ≤ energy k → probability k ≤ probability j)
    (hI : ∀ j k, 0 ≤ intensity j k) (i : ι × ι) :
    0 ≤ upwardWeight energy probability intensity i := by
  unfold upwardWeight
  split_ifs with h
  · exact mul_nonneg (sub_nonneg.mpr (hp h.le)) (hI _ _)
  · exact le_rfl

/-- Ordered moment from the contribution of an initial energy eigenstate. -/
def orderedMoment (energy probability : ι → ℝ) (intensity : ι → ι → ℝ)
    (i : ι × ι) : ℝ :=
  probability i.1 * ((energy i.2 - energy i.1) * intensity i.1 i.2)

/-- Pair the ordered thermal form sum. Absolute summability makes the swap of
the two energy labels legitimate. Degenerate pairs contribute zero. -/
theorem paired_firstMoment_eq {energy probability : ι → ℝ} {intensity : ι → ι → ℝ}
    (hp : ∀ ⦃j k⦄, energy j ≤ energy k → probability k ≤ probability j)
    (hI : ∀ j k, 0 ≤ intensity j k)
    (hSymm : ∀ j k, intensity j k = intensity k j)
    (horder : Summable (orderedMoment energy probability intensity)) :
    Summable (fun i ↦ firstMoment (upwardGap energy i)
      (upwardWeight energy probability intensity i)) ∧
    (∑' i, firstMoment (upwardGap energy i) (upwardWeight energy probability intensity i)) =
      2 * ∑' i, orderedMoment energy probability intensity i := by
  let m (i : ι × ι) := firstMoment (upwardGap energy i)
    (upwardWeight energy probability intensity i)
  let a := orderedMoment energy probability intensity
  let swap := Equiv.prodComm ι ι
  have hpair (i : ι × ι) : m i + m (swap i) = 2 * (a i + a (swap i)) := by
    rcases i with ⟨j, k⟩
    rcases lt_trichotomy (energy j) (energy k) with hlt | heq | hgt
    · simp only [m, a, swap, Equiv.prodComm_apply, Prod.swap, firstMoment, upwardGap,
        upwardWeight, orderedMoment, if_pos hlt, if_neg hlt.asymm, mul_zero,
        max_eq_right (sub_nonneg.mpr hlt.le), hSymm k j, add_zero]
      ring
    · simp [m, a, swap, firstMoment, upwardGap, upwardWeight, orderedMoment, heq]
    · simp only [m, a, swap, Equiv.prodComm_apply, Prod.swap, firstMoment, upwardGap,
        upwardWeight, orderedMoment, if_pos hgt, if_neg hgt.asymm, mul_zero,
        max_eq_right (sub_nonneg.mpr hgt.le), hSymm k j, zero_add]
      ring
  have hm_nonneg (i : ι × ι) : 0 ≤ m i := by
    exact mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _))
      (upwardWeight_nonneg hp hI i)
  have hswap : Summable (fun i ↦ a (swap i)) := swap.summable_iff.mpr horder
  have hadd : Summable (fun i ↦ 2 * (a i + a (swap i))) := (horder.add hswap).mul_left _
  have hm : Summable m := Summable.of_nonneg_of_le hm_nonneg
    (fun i ↦ by rw [← hpair i]; exact le_add_of_nonneg_right (hm_nonneg _)) hadd
  refine ⟨hm, ?_⟩
  have hmswap : Summable (fun i ↦ m (swap i)) := swap.summable_iff.mpr hm
  change (∑' i, m i) = 2 * ∑' i, a i
  have hsum : (∑' i, (m i + m (swap i))) = ∑' i, (2 * (a i + a (swap i))) :=
    tsum_congr hpair
  rw [hm.tsum_add hmswap, tsum_mul_left, horder.tsum_add hswap, swap.tsum_eq m,
    swap.tsum_eq a] at hsum
  linarith

private theorem ordered_moment_from_shifted_form {energy probability : ι → ℝ}
    {intensity : ι → ι → ℝ} {mass form defect : ι → ℝ} {C M D : ℝ}
    (hprob : Summable probability) (hp : ∀ j, 0 ≤ probability j)
    (hx : ∀ j, 0 ≤ energy j + C)
    (hthermal : Summable (fun j ↦ probability j * (energy j + C)))
    (hI : ∀ j k, 0 ≤ intensity j k)
    (hmass : ∀ j, HasSum (intensity j) (mass j)) (hM : ∀ j, mass j ≤ M)
    (hform : ∀ j, HasSum (fun k ↦ (energy k + C) * intensity j k) (form j))
    (hprod : ∀ j, form j - (energy j + C) * mass j = defect j)
    (hD : ∀ j, defect j ≤ D) :
    Summable (orderedMoment energy probability intensity) ∧
      Summable (fun j ↦ probability j * defect j) ∧
      (∑' i, orderedMoment energy probability intensity i) = ∑' j, probability j * defect j := by
  let x (j : ι) := energy j + C
  let a := orderedMoment energy probability intensity
  let b (i : ι × ι) := probability i.1 * (x i.2 + x i.1) * intensity i.1 i.2
  have hb (i : ι × ι) : 0 ≤ b i :=
    mul_nonneg (mul_nonneg (hp _) (add_nonneg (hx _) (hx _))) (hI _ _)
  have hbrow (j : ι) :
      HasSum (fun k ↦ b (j, k)) (probability j * (form j + x j * mass j)) := by
    have heq : (fun k ↦ b (j, k)) = (fun k ↦ probability j *
        ((energy k + C) * intensity j k + x j * intensity j k)) := by
      funext k
      dsimp [b, x]
      ring
    rw [heq]
    exact ((hform j).add ((hmass j).mul_left (x j))).mul_left (probability j)
  have hmajor (j : ι) :
      (∑' k, b (j, k)) ≤ (probability j * x j) * (2 * M) + probability j * D := by
    rw [(hbrow j).tsum_eq]
    have hP : form j = x j * mass j + defect j := by
      have := hprod j
      dsimp [x]
      linarith
    have hbound (j : ι) : x j * mass j ≤ x j * M :=
      mul_le_mul_of_nonneg_left (hM j) (hx j)
    calc
      probability j * (form j + x j * mass j) ≤ probability j * (2 * (x j * M) + D) := by
        apply mul_le_mul_of_nonneg_left _ (hp j)
        linarith [hD j, hbound j]
      _ = _ := by ring
  have hbsum : Summable b := (summable_prod_of_nonneg hb).2
    ⟨fun j ↦ (hbrow j).summable, Summable.of_nonneg_of_le
      (fun j ↦ tsum_nonneg (fun k ↦ hb (j, k))) hmajor
      ((hthermal.mul_right (2 * M)).add (hprob.mul_right D))⟩
  have hdom (i : ι × ι) : ‖a i‖ ≤ b i := by
    have hE : |energy i.2 - energy i.1| ≤ x i.2 + x i.1 := by
      have heq : energy i.2 - energy i.1 = x i.2 - x i.1 := by dsimp [x]; ring
      rw [heq, ← Real.norm_eq_abs]
      have h₁ : 0 ≤ x i.1 := hx _
      have h₂ : 0 ≤ x i.2 := hx _
      simpa only [Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg h₂] using
        (norm_sub_le (x i.2) (x i.1))
    simp only [a, b, orderedMoment, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp _),
      abs_of_nonneg (hI _ _)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE (hI _ _)) (hp _)
  have hasum : Summable a := hbsum.of_norm_bounded hdom
  have hrow (j : ι) : HasSum (fun k ↦ a (j, k)) (probability j * defect j) := by
    have heq : (fun k ↦ a (j, k)) = (fun k ↦ probability j *
        ((energy k + C) * intensity j k - x j * intensity j k)) := by
      funext k
      dsimp [a, x, orderedMoment]
      ring
    rw [← hprod j, heq]
    exact ((hform j).sub ((hmass j).mul_left (x j))).mul_left (probability j)
  exact ⟨hasum, hasum.prod.congr (fun j ↦ (hrow j).tsum_eq),
    hasum.tsum_prod.trans (tsum_congr (fun j ↦ (hrow j).tsum_eq))⟩

section WallSector

open BECBosonicSectors BECMicroscopicDensity BECMicroscopicPotential MeasureTheory

/-- Spectral input for a fixed sector. The eigenvector condition uses the graph
of the actual interacting wall Hamiltonian. -/
structure WallSpectrum (T : ℝ) [Fact (0 < T)] (N : ℕ) (a : ℝ) (odd : Bool) (V U : ℝ → ℝ)
    (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U) (hEven : Function.Even U) (ι : Type*) where
  basis : HilbertBasis ι ℂ (BosonicHilbert 0 (T / 2) N)
  energy : ι → ℝ
  eigenvector : ∀ j, (basis j, (energy j : ℂ) • basis j) ∈
    (BECInteractingWallFock.hamiltonianFamily T a odd V U hV hU hEven N).graph

variable {T : ℝ} {N : ℕ}

/-- The reviewed real wall density multiplier. -/
def wallDensity (T : ℝ) (N : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :=
  sectorDensity 0 (T / 2) N (realProfile f) (realProfile_smooth f hf)

private theorem wallDensity_symmetric (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (u v : BosonicHilbert 0 (T / 2) N) :
    inner ℂ (wallDensity T N f hf u) v = inner ℂ u (wallDensity T N f hf v) := by
  have h := sectorPotential_symmetric 0 (T / 2) N f (fun _ ↦ 0) hf contDiff_const u v
  change inner ℂ (sectorPotential 0 (T / 2) N f (fun _ ↦ 0) hf contDiff_const u) v =
    inner ℂ u (sectorPotential 0 (T / 2) N f (fun _ ↦ 0) hf contDiff_const v) at h
  simpa only [wallDensity, sectorPotential_no_pair] using h

/-- The actual trap and pair multiplication terms cancel in the wall form
defect. The remaining product rule concerns the wall kinetic form. -/
theorem wall_potential_form_cancel (V U f : ℝ → ℝ)
    (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U) (hf : ContDiff ℝ ∞ f)
    (ψ : BosonicHilbert 0 (T / 2) N) :
    let W := sectorPotential 0 (T / 2) N V U hV hU
    let F := wallDensity T N f hf
    inner ℂ (F ψ) (W (F ψ)) = inner ℂ ψ (W (F (F ψ))) := by
  let W := sectorPotential 0 (T / 2) N V U hV hU
  let F := wallDensity T N f hf
  have hcomm (u : BosonicHilbert 0 (T / 2) N) : W (F u) = F (W u) := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [sectorPotential_ae 0 (T / 2) N V U hV hU (F u),
      sectorPotential_ae 0 (T / 2) N V U hV hU u,
      sectorDensity_ae 0 (T / 2) N (realProfile f) (realProfile_smooth f hf) (W u),
      sectorDensity_ae 0 (T / 2) N (realProfile f) (realProfile_smooth f hf) u]
      with x hwf hw hfw hF
    change (W (F u) : ConfigurationHilbert 0 (T / 2) N) x =
      potentialSymbol V U x * (F u : ConfigurationHilbert 0 (T / 2) N) x at hwf
    change (W u : ConfigurationHilbert 0 (T / 2) N) x =
      potentialSymbol V U x * (u : ConfigurationHilbert 0 (T / 2) N) x at hw
    change (F (W u) : ConfigurationHilbert 0 (T / 2) N) x =
      densitySymbol (realProfile f) x * (W u : ConfigurationHilbert 0 (T / 2) N) x at hfw
    change (F u : ConfigurationHilbert 0 (T / 2) N) x =
      densitySymbol (realProfile f) x * (u : ConfigurationHilbert 0 (T / 2) N) x at hF
    rw [hwf, hfw, hF, hw]
    ring
  calc
    _ = inner ℂ ψ (F (W (F ψ))) := wallDensity_symmetric f hf ψ (W (F ψ))
    _ = _ := congrArg (inner ℂ ψ) (hcomm (F ψ)).symm

/-- Squared transition amplitude for a specific sector observable. The first
label is the initial Gibbs state. -/
def intensity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (basis : HilbertBasis ι ℂ E) (F : E →L[ℂ] E) (j k : ι) : ℝ :=
  ‖inner ℂ (basis k) (F (basis j))‖ ^ 2

private theorem intensity_symmetric (basis : HilbertBasis ι ℂ (BosonicHilbert 0 (T / 2) N))
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (j k : ι) :
    intensity basis (wallDensity T N f hf) j k = intensity basis (wallDensity T N f hf) k j := by
  let F := wallDensity T N f hf
  change ‖inner ℂ (basis k) (F (basis j))‖ ^ 2 = ‖inner ℂ (basis j) (F (basis k))‖ ^ 2
  rw [← wallDensity_symmetric f hf (basis k) (basis j),
    ← inner_conj_symm (F (basis k)) (basis j), Complex.norm_conj]

private theorem intensity_hasSum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (basis : HilbertBasis ι ℂ E) (F : E →L[ℂ] E) (j : ι) :
    HasSum (intensity basis F j) (‖F (basis j)‖ ^ 2) := by
  change HasSum (fun k ↦ ‖inner ℂ (basis k) (F (basis j))‖ ^ 2) (‖F (basis j)‖ ^ 2)
  have h := lp.hasSum_norm (p := 2) (by norm_num) (basis.repr (F (basis j)))
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
    basis.repr.norm_map, basis.repr_apply_apply] using h

private theorem smooth_deriv_sq (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun s ↦ deriv f s ^ 2) := by
  have h : ContDiff ℝ (∞ + 1) f := by simpa using hf
  exact h.deriv'.pow 2

/-- Expectation of the actual multiplication by the sum of squared profile
derivatives over the N particle coordinates. -/
def gradientExpectation (T : ℝ) (N : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (ψ : BosonicHilbert 0 (T / 2) N) : ℝ :=
  (inner ℂ ψ (wallDensity T N (fun s ↦ deriv f s ^ 2) (smooth_deriv_sq f hf) ψ)).re

private theorem gradientExpectation_le (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    {C : ℝ} (hC : ∀ t ∈ Set.Icc 0 (T / 2), |deriv f t| ≤ C)
    (ψ : BosonicHilbert 0 (T / 2) N) (hψ : ‖ψ‖ = 1) :
    gradientExpectation T N f hf ψ ≤ (N : ℝ) * C^2 := by
  let F := wallDensity T N (fun s ↦ deriv f s ^ 2) (smooth_deriv_sq f hf)
  have hF : ‖F ψ‖ ≤ ((N : ℝ) * C^2) * ‖ψ‖ := by
    apply sectorDensity_norm_le
    intro t ht
    rw [realProfile, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hC t ht))).mpr (hC t ht)
  calc
    _ ≤ ‖inner ℂ ψ (F ψ)‖ := Complex.re_le_norm _
    _ ≤ ‖ψ‖ * ‖F ψ‖ := norm_inner_le_norm _ _
    _ ≤ (N : ℝ) * C^2 := by simpa [hψ] using hF

variable [Fact (0 < T)] {a : ℝ} {odd : Bool} {V U : ℝ → ℝ}
    {hV : ContDiff ℝ ∞ V} {hU : ContDiff ℝ ∞ U} {hEven : Function.Even U}

/-- The analytic inputs from the reviewed wall form argument are the heat
trace and first energy moment, the common lower shift, the shifted form
expansion on each density-applied eigenvector, and the wall form product rule.
The shift cancels against the same shift in the initial eigenvalue. Both wall
choices use the same interface, with their own spectral and form witnesses.
See BEC_DKM_INTERVAL_STATE_SCOPE.md, “Gibbs state and lower spectral moment”. -/
structure WallFormPremises (spec : WallSpectrum T N a odd V U hV hU hEven ι)
    (β : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) where
  shift : ℝ
  shiftedEnergy_nonneg : ∀ j, 0 ≤ spec.energy j + shift
  heatTrace : Summable (boltzmann spec.energy β)
  firstEnergy : Summable (fun j ↦ boltzmann spec.energy β j * (spec.energy j + shift))
  shiftedForm : ι → ℝ
  spectralFormExpansion : ∀ j, HasSum
    (fun k ↦ (spec.energy k + shift) * intensity spec.basis (wallDensity T N f hf) j k)
    (shiftedForm j)
  productRule : ∀ j, shiftedForm j - (spec.energy j + shift) *
    ‖wallDensity T N f hf (spec.basis j)‖ ^ 2 = a * gradientExpectation T N f hf (spec.basis j)

/-- Eq. (26) in energy units. The two ordered Gibbs directions are paired
after obtaining absolute summability from the shifted form and heat moment.
The gradient expectation uses the actual summed coordinate multiplier. -/
theorem wall_paired_first_moment [Nonempty ι]
    (spec : WallSpectrum T N a odd V U hV hU hEven ι)
    {β : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) {f : ℝ → ℝ} {hf : ContDiff ℝ ∞ f}
    (form : WallFormPremises spec β f hf) {C : ℝ}
    (hC : ∀ t ∈ Set.Icc 0 (T / 2), |deriv f t| ≤ C) :
    let p := gibbsProbability spec.energy β
    let w := upwardWeight spec.energy p (intensity spec.basis (wallDensity T N f hf))
    let m : ι × ι → ℝ := fun i ↦ firstMoment (upwardGap spec.energy i) (w i)
    Summable m ∧
      (∑' i, m i) = 2 * a * (∑' j, p j * gradientExpectation T N f hf (spec.basis j)) ∧
      (∑' i, m i) ≤ 2 * a * (N : ℝ) * C^2 := by
  obtain ⟨A, hA⟩ : ∃ A, ∀ t ∈ Set.Icc 0 (T / 2), |f t| ≤ A :=
    isCompact_Icc.exists_bound_of_continuousOn hf.continuous.continuousOn
  let p := gibbsProbability spec.energy β
  let F := wallDensity T N f hf
  let I := intensity spec.basis F
  let g (j : ι) := gradientExpectation T N f hf (spec.basis j)
  let x (j : ι) := spec.energy j + form.shift
  have hp₀ (j : ι) : 0 ≤ p j := by
    exact div_nonneg (Real.exp_pos _).le (tsum_nonneg (fun _ ↦ (Real.exp_pos _).le))
  have hp := gibbs_probability_sum spec.energy β form.heatTrace
  have hx : Summable (fun j ↦ p j * x j) := by
    simpa only [p, x, gibbsProbability, div_mul_eq_mul_div] using
      form.firstEnergy.div_const (∑' j, boltzmann spec.energy β j)
  have hM (j : ι) : ‖F (spec.basis j)‖ ^ 2 ≤ ((N : ℝ) * A)^2 := by
    have h := sectorDensity_norm_le 0 (T / 2) N (realProfile f) (realProfile_smooth f hf) A
      (fun s hs ↦ by simpa only [realProfile, Complex.norm_real, Real.norm_eq_abs] using hA s hs)
      (spec.basis j)
    rw [spec.basis.orthonormal.norm_eq_one, mul_one] at h
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).mpr h
  have hG (j : ι) : a * g j ≤ a * ((N : ℝ) * C^2) :=
    mul_le_mul_of_nonneg_left
      (gradientExpectation_le f hf hC _ (spec.basis.orthonormal.norm_eq_one j)) ha
  have hI (j k : ι) : 0 ≤ I j k := sq_nonneg _
  have horder := ordered_moment_from_shifted_form (intensity := I)
    hp.1 hp₀ form.shiftedEnergy_nonneg hx hI
    (intensity_hasSum spec.basis F) hM form.spectralFormExpansion form.productRule hG
  have hpair := paired_firstMoment_eq (energy := spec.energy) (probability := p) (intensity := I)
    (fun _ _ ↦ gibbs_probability_antitone spec.energy hβ.le) hI
    (intensity_symmetric spec.basis f hf) horder.1
  have hbound : (∑' j, p j * (a * g j)) ≤ a * ((N : ℝ) * C^2) := by
    calc
      _ ≤ ∑' j, p j * (a * ((N : ℝ) * C^2)) :=
        horder.2.1.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left (hG j) (hp₀ j))
          (hp.1.mul_right _)
      _ = _ := by rw [tsum_mul_right, hp.2, one_mul]
  refine ⟨hpair.1, ?_, ?_⟩
  · calc
      _ = 2 * ∑' i, orderedMoment spec.energy p I i := hpair.2
      _ = 2 * ∑' j, p j * (a * g j) := congrArg (2 * ·) horder.2.2
      _ = 2 * a * ∑' j, p j * g j := by
        have heq (j : ι) : p j * (a * g j) = a * (p j * g j) := by ring
        simp only [heq, tsum_mul_left]
        ring
  · calc
      _ = 2 * ∑' i, orderedMoment spec.energy p I i := hpair.2
      _ = 2 * ∑' j, p j * (a * g j) := congrArg (2 * ·) horder.2.2
      _ ≤ 2 * a * (N : ℝ) * C^2 := by linarith

/-- Dividing the density by √N divides its transition intensity by N. -/
theorem intensity_div_sqrt_particles
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (basis : HilbertBasis ι ℂ E) (F : E →L[ℂ] E) (N : ℕ) (j k : ι) :
    intensity basis ((↑((√(N : ℝ))⁻¹) : ℂ) • F) j k = intensity basis F j k / N := by
  have hinv : 0 ≤ (√(N : ℝ))⁻¹ := by positivity
  simp only [intensity, smul_apply, inner_smul_right, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hinv, mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg N), div_eq_mul_inv]
  ring

/-- With F/√N the particle-count factor cancels from the energy and time
tail bounds. The particle number is positive and fixed. -/
theorem wall_normalized_response_tails [Nonempty ι]
    (spec : WallSpectrum T N a odd V U hV hU hEven ι)
    {β : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) (hN : 0 < N)
    {f : ℝ → ℝ} {hf : ContDiff ℝ ∞ f} (form : WallFormPremises spec β f hf) {C : ℝ}
    (hC : ∀ t ∈ Set.Icc 0 (T / 2), |deriv f t| ≤ C)
    {Λ B ℏ t : ℝ} {z : ℂ} (hz : ‖z‖ ≤ B) (hBΛ : B < Λ) (hℏ : 0 < ℏ) :
    let gap := upwardGap spec.energy
    let w := upwardWeight spec.energy (gibbsProbability spec.energy β)
      (intensity spec.basis ((↑((√(N : ℝ))⁻¹) : ℂ) • wallDensity T N f hf))
    (Summable (fun i ↦ ‖dispersionTailTerm Λ (gap i) (w i) z‖) ∧
      ‖∑' i, dispersionTailTerm Λ (gap i) (w i) z‖ ≤ (2 * a * C^2) / (Λ^2 - B^2)) ∧
    (Summable (fun i ↦ ‖retardedTailTerm Λ (gap i) (w i) ℏ t‖) ∧
      ‖∑' i, retardedTailTerm Λ (gap i) (w i) ℏ t‖ ≤ (2 * a * C^2) / (ℏ * Λ)) := by
  let gap := upwardGap spec.energy
  let p := gibbsProbability spec.energy β
  let I := intensity spec.basis (wallDensity T N f hf)
  let w₀ := upwardWeight spec.energy p I
  let w := upwardWeight spec.energy p
    (intensity spec.basis ((↑((√(N : ℝ))⁻¹) : ℂ) • wallDensity T N f hf))
  have hposN : 0 < (N : ℝ) := by exact_mod_cast hN
  have hw (i : ι × ι) : w i = w₀ i / (N : ℝ) := by
    simp only [w, w₀, upwardWeight, intensity_div_sqrt_particles]
    split_ifs <;> simp [I, mul_div_assoc]
  have hm_eq (i : ι × ι) : firstMoment (gap i) (w i) = firstMoment (gap i) (w₀ i) / N := by
    rw [hw, firstMoment, firstMoment, mul_div_assoc]
  have hraw := wall_paired_first_moment spec hβ ha form hC
  have hm : Summable (fun i ↦ firstMoment (gap i) (w i)) :=
    (hraw.1.div_const (N : ℝ)).congr (fun i ↦ (hm_eq i).symm)
  have hS : (∑' i, firstMoment (gap i) (w i)) ≤ 2 * a * C^2 := by
    simp only [hm_eq, tsum_div_const]
    exact (div_le_iff₀ hposN).2 (by
      calc
        _ ≤ 2 * a * (N : ℝ) * C^2 := hraw.2.2
        _ = _ := by ring)
  have hgap (i : ι × ι) : 0 ≤ gap i := le_max_left _ _
  have hwpos (i : ι × ι) : 0 ≤ w i := by
    rw [hw]
    exact div_nonneg (upwardWeight_nonneg (fun _ _ ↦ gibbs_probability_antitone _ hβ.le)
      (fun j k ↦ sq_nonneg ‖inner ℂ (spec.basis k) (wallDensity T N f hf (spec.basis j))‖) i)
      hposN.le
  exact ⟨dispersion_tail_bound gap w hgap hwpos hm hS hz hBΛ,
    retarded_tail_bound gap w hgap hwpos hm hS ((norm_nonneg z).trans hz |>.trans_lt hBΛ) hℏ⟩

/-- Centering by a scalar leaves every off-diagonal transition unchanged. -/
theorem centered_transition {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (basis : HilbertBasis ι ℂ E) (F : E →L[ℂ] E) (b : ℂ) {j k : ι} (hjk : j ≠ k) :
    intensity basis (F - b • ContinuousLinearMap.id ℂ E) j k = intensity basis F j k := by
  simp [intensity, inner_sub_right, inner_smul_right, basis.orthonormal.inner_eq_zero hjk.symm]

omit [Fact (0 < T)] in
/-- A constant profile is exactly bN on the native sector, so all positive-gap
transition weights vanish, including for a Gibbs population. -/
theorem wall_constant_weight_zero
    (basis : HilbertBasis ι ℂ (BosonicHilbert 0 (T / 2) N))
    (energy probability : ι → ℝ) (b : ℝ) (i : ι × ι) :
    upwardWeight energy probability (intensity basis
      (wallDensity T N (fun _ ↦ b) contDiff_const)) i = 0 := by
  unfold upwardWeight
  split_ifs with h
  · have hne : i.2 ≠ i.1 := fun heq ↦ h.ne (congrArg energy heq.symm)
    have hconst : wallDensity T N (fun _ ↦ b) contDiff_const (basis i.1) =
        ((b : ℂ) * (N : ℂ)) • basis i.1 :=
      sectorDensity_const 0 (T / 2) N b (basis i.1)
    have horth : inner ℂ (basis i.2) (basis i.1) = 0 :=
      basis.orthonormal.inner_eq_zero hne
    have hmul : inner ℂ (basis i.2) (((b : ℂ) * (N : ℂ)) • basis i.1) =
        ((b : ℂ) * (N : ℂ)) * inner ℂ (basis i.2) (basis i.1) :=
      inner_smul_right (basis i.2) (basis i.1) ((b : ℂ) * (N : ℂ))
    rw [intensity, hconst, hmul, horth]
    simp
  · rfl

omit [Fact (0 < T)] in
/-- The constant wall density has zero omitted frequency and time response at
every cutoff and zero full paired response at cutoff zero. -/
theorem wall_constant_response_zero
    (basis : HilbertBasis ι ℂ (BosonicHilbert 0 (T / 2) N))
    (energy probability : ι → ℝ) (b Λ ℏ t : ℝ) (z : ℂ) :
    let w := upwardWeight energy probability (intensity basis
      (wallDensity T N (fun _ ↦ b) contDiff_const))
    (∑' i, dispersionTailTerm Λ (upwardGap energy i) (w i) z) = 0 ∧
      (∑' i, retardedTailTerm Λ (upwardGap energy i) (w i) ℏ t) = 0 := by
  simp [wall_constant_weight_zero, dispersionTailTerm, retardedTailTerm, firstMoment]

end WallSector

/-- Pair the two ordered resolvent denominators before taking absolute values. -/
theorem dispersionTailTerm_eq_pair {Λ Δ w : ℝ} {z : ℂ} (hcut : Λ < Δ)
    (hneg : (Δ : ℂ) - z ≠ 0) (hpos : (Δ : ℂ) + z ≠ 0) :
    dispersionTailTerm Λ Δ w z = (w : ℂ) / ((Δ : ℂ) - z) + (w : ℂ) / ((Δ : ℂ) + z) := by
  rw [dispersionTailTerm, if_pos hcut, sq_sub_sq]
  unfold firstMoment
  push_cast
  field_simp
  ring

/-- The ordered phase difference produces the real paired sine with the
positive retarded prefactor. -/
theorem retardedTailTerm_eq_pair {Λ Δ w ℏ t : ℝ} (hcut : Λ < Δ) (ht : 0 ≤ t) :
    (retardedTailTerm Λ Δ w ℏ t : ℂ) =
      let x : ℂ := ↑(Δ * t / ℏ)
      Complex.I / (ℏ : ℂ) * ((w : ℂ) *
        (Complex.exp ((-x) * Complex.I) - Complex.exp (x * Complex.I))) := by
  dsimp only
  rw [retardedTailTerm, if_pos ⟨hcut, ht⟩, Complex.ofReal_mul, Complex.ofReal_sin,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  let x : ℂ := ↑(Δ * t / ℏ)
  have hc : ((2 * w / ℏ : ℝ) : ℂ) = 2 * (w : ℂ) / (ℏ : ℂ) := by push_cast; rfl
  change ((2 * w / ℏ : ℝ) : ℂ) * Complex.sin x =
    Complex.I / (ℏ : ℂ) * ((w : ℂ) * ((Complex.cos x + (-Complex.sin x) * Complex.I) -
      (Complex.cos x + Complex.sin x * Complex.I)))
  rw [hc]
  calc
    _ = (2 * (w : ℂ) / (ℏ : ℂ)) * Complex.sin x * (-(Complex.I ^ 2)) := by
      rw [Complex.I_sq]
      ring
    _ = _ := by ring

/-- A square-root cutoff gives the requested absolute energy-response budget. -/
theorem cutoff_budget {B Λ S δ : ℝ} (hB : 0 ≤ B) (hBΛ : B < Λ)
    (hS : 0 ≤ S) (hδ : 0 < δ) (hcut : √(B^2 + S / δ) ≤ Λ) :
    S / (Λ^2 - B^2) ≤ δ := by
  have hden : 0 < Λ^2 - B^2 := sub_pos.mpr (by gcongr)
  have hsq : (√(B^2 + S / δ))^2 ≤ Λ^2 := by gcongr
  rw [Real.sq_sqrt (by positivity)] at hsq
  have hdiv : S / δ ≤ Λ^2 - B^2 := by linarith
  apply (div_le_iff₀ hden).2
  simpa [mul_comm] using (div_le_iff₀ hδ).1 hdiv

/-- Exact five-line fixture from issue 244. The omitted positive moment is
178 and the time triangle amplitude before dividing by ℏ is 14. -/
theorem five_transition_fixture :
    let gap : Fin 5 → ℝ := ![2, 5, 8, 13, 21]
    let w : Fin 5 → ℝ := ![1, 3, 2, 4, 1]
    (∑ i, (if 7 < gap i then firstMoment (gap i) (w i) else 0)) = 178 ∧
    (∑ i, (if 7 < gap i then 2 * w i else 0)) = 14 ∧
    (∑ i, dispersionTailTerm 7 (gap i) (w i) (3 * Complex.I)) = (6525348 / 5847300 : ℂ) ∧
    (14 : ℝ) ≤ 178 / 7 ∧ (6525348 / 5847300 : ℝ) ≤ 178 / 40 := by
  dsimp only
  have hz : (3 * Complex.I)^2 = (-9 : ℂ) := by rw [mul_pow, Complex.I_sq]; norm_num
  norm_num [Fin.sum_univ_succ, dispersionTailTerm, firstMoment, hz]

/-- A unit-moment line at Λ is retained. A line 1/1000 above Λ at the real
band edge x=6 reaches over 99% of the 1/(Λ² - x²) bound. -/
theorem cutoff_edge_fixture :
    dispersionTailTerm 7 7 (1 / (2 * 7)) 6 = 0 ∧
    dispersionTailTerm 7 (7001 / 1000) (1 / (2 * (7001 / 1000))) 6 =
      (1000000 / 13014001 : ℂ) ∧
    (99 / 100 : ℝ) * (1 / 13) < 1000000 / 13014001 ∧
    (1000000 / 13014001 : ℝ) < 1 / 13 := by
  norm_num [dispersionTailTerm, firstMoment]

/-- Exact arithmetic for the illustrative Bragg band in issue 244. The 20 kHz
band is from Fabbri et al. (arXiv:1406.2176, §III and Fig. 3). The fixture uses a
1/3 kHz imaginary regularizer and the rounded upper recoil scale 3.271 kHz.
The error budget is relative to the declared absolute moment/recoil scale. -/
theorem bragg_reference_fixture :
    let bound : ℝ := (3271 / 1000)^2 / (25^2 - 20^2 - (1 / 3)^2)
    (1 / 100 : ℝ) < bound ∧ bound < 5 / 100 := by
  norm_num

end

end SKEFTHawking.DKMBootstrap.BECResponseTail
