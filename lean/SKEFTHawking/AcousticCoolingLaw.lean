import Mathlib

/-!
# Cooling law of an acoustic horizon fed by a depleting condensate

A one-dimensional condensate of density `n` and length `ℓ` radiates phonons from an acoustic
horizon. The model has three inputs:

* the radiated energy comes from the interaction energy `g n² ℓ / 2` at fixed `ℓ`, and is charged
  entirely to the density, so each lost atom gives up `μ(n) = g n`. The kinetic energy of the flow
  is left out;
* the luminosity scales as `L = L₀ (κ/κ₀)²`, the one-dimensional thermal flux at `T_H ∝ κ`;
* the surface gravity follows the density as `κ = κ₀ (n/n₀)^p` with `p > 0`.

With `x = n/n₀`, `μ₀ = g n₀` and `τ = n₀ ℓ μ₀ / L₀` they give `x' = -x^(2p-1)/τ` (`density_rate`).
Holding the energy per atom at `μ₀` instead gives `x' = -x^(2p)/τ` (`density_rate_fixed`). That
is inconsistent with a sound speed `c² = g n / m` that falls with `n`; it is kept for comparison.

The exponent `p` is a physical input. For a Mach profile of fixed shape, `κ` is `c` divided by the
horizon width. A width that follows the healing length `ξ ∝ 1/c` gives `κ ∝ c² ∝ n`, so `p = 1`. A
width fixed by the trap gives `κ ∝ c ∝ √n`, so `p = 1/2`.

Both rates have the form `x' = -x^q/τ`. Results for every positive solution with `x 0 = 1`:

* `IsDepletion.eq_exp`: at `q = 1` it is `exp (-t/τ)`. This is `p = 1`: a horizon as wide as the
  healing length cools exponentially, `κ = κ₀ exp (-t/τ)`, with half-life `τ log 2`
  (`half_life_exp`);
* `IsDepletion.eq_linear`: at `q = 0` it is `1 - t/τ`. This is `p = 1/2`: the rate equation for a
  horizon of fixed width reaches zero density at `t = τ`;
* `IsDepletion.eq_hyperbolic`: at `q = 2` it is `1/(1 + t/τ)`, the fixed-energy law at `p = 1`;
* `IsDepletion.rpow_eq`: in general `x^(1-q) = 1 + (q-1) t/τ`;
* `IsDepletion.le_burnout` and `burnout_attained`: for `q < 1` no positive solution lasts beyond
  `τ/(1-q)`, and one reaches zero there.

A positive density solution for all time exists exactly when `q ≥ 1` (`exists_global_iff`), that is
`p ≥ 1` with `μ = g n` (`exists_global_iff_one_le`).

For `p < 1` the rate equation stops applying before the density reaches zero. The healing length
grows as the condensate thins, so `κ ξ / c = r x^(p-1)` rises, with `r` its initial value. It
reaches `1`, a horizon one healing length wide, at `x = r^(1/(1-p)) > 0`
(`one_le_widthRatio_iff`). Beyond that point the hydrodynamic horizon and its thermal luminosity
are not justified, so the zero of the density is a property of the rate equation and not a
prediction for a condensate.

These are statements about the model. They do not derive `p` or the luminosity law from the
Gross-Pitaevskii equation, and they do not prove a third law for a condensate.
-/

namespace SKEFTHawking.AcousticCoolingLaw

open Set Filter Topology

noncomputable section

/-- `x` is a positive solution of `x' = -x^q/τ` on `[0, T)` with `x 0 = 1`. -/
structure IsDepletion (q τ T : ℝ) (x : ℝ → ℝ) : Prop where
  init : x 0 = 1
  pos : ∀ t ∈ Ico 0 T, 0 < x t
  rate : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (-(x t) ^ q / τ) (Ici 0) t

/-- **The model gives the rate equation.** Suppose the interaction energy `g n² ℓ / 2` falls at the
rate `L = L₀ (κ/κ₀)²` with `κ = κ₀ (n/n₀)^p`. Then `x = n/n₀` obeys `x' = -x^(2p-1)/τ` with
`τ = (n₀ ℓ) (g n₀) / L₀`. The density is assumed differentiable (`h`), and the energy balance is
`hE`. -/
theorem density_rate {n : ℝ → ℝ} {n₀ ℓ g L₀ κ₀ p n' t : ℝ} {s : Set ℝ} (hn₀ : 0 < n₀)
    (hℓ : 0 < ℓ) (hg : 0 < g) (hκ : 0 < κ₀) (hn : 0 < n t)
    (hs : UniqueDiffWithinAt ℝ s t) (h : HasDerivWithinAt n n' s t)
    (hE : HasDerivWithinAt (fun u => g * n u ^ 2 * ℓ / 2)
      (-(L₀ * (κ₀ * (n t / n₀) ^ p / κ₀) ^ 2)) s t) :
    HasDerivWithinAt (fun u => n u / n₀)
      (-(n t / n₀) ^ (2 * p - 1) / (n₀ * ℓ * (g * n₀) / L₀)) s t := by
  have hx : 0 < n t / n₀ := div_pos hn hn₀
  have hpow : (n t / n₀) ^ (2 * p - 1) * (n t / n₀) = ((n t / n₀) ^ p) ^ 2 := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel, mul_comm, Real.rpow_mul hx.le]; norm_cast
  have h2 : HasDerivWithinAt (fun u => g * n u ^ 2 * ℓ / 2) (g * n t * ℓ * n') s t := by
    refine ((((h.pow 2).const_mul g).mul_const ℓ).div_const 2).congr_deriv ?_
    push_cast; ring
  have key := hs.eq_deriv _ h2 hE
  rw [mul_div_cancel_left₀ _ hκ.ne', ← hpow] at key
  refine (h.div_const n₀).congr_deriv ?_
  generalize (n t / n₀) ^ (2 * p - 1) = y at key ⊢
  field_simp at key ⊢
  linarith

/-- **The rate equation with a fixed energy `μ` per atom**: `x' = -x^(2p)/τ`. -/
theorem density_rate_fixed {n : ℝ → ℝ} {n₀ ℓ μ L₀ κ₀ p t : ℝ} {s : Set ℝ} (hn₀ : 0 < n₀)
    (hℓ : 0 < ℓ) (hμ : 0 < μ) (hL : 0 < L₀) (hκ : 0 < κ₀) (hn : 0 < n t)
    (h : HasDerivWithinAt n (-(L₀ * (κ₀ * (n t / n₀) ^ p / κ₀) ^ 2) / (μ * ℓ)) s t) :
    HasDerivWithinAt (fun u => n u / n₀) (-(n t / n₀) ^ (2 * p) / (n₀ * ℓ * μ / L₀)) s t := by
  have hx : 0 < n t / n₀ := div_pos hn hn₀
  have hpow : (n t / n₀) ^ (2 * p) = ((n t / n₀) ^ p) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hx.le]; norm_cast
  convert h.div_const n₀ using 1
  rw [hpow]
  field_simp

variable {q τ T t : ℝ} {x : ℝ → ℝ}

/-- A function with zero derivative along `[0, T)` keeps its initial value. -/
private lemma eq_init {g : ℝ → ℝ} (h : ∀ u ∈ Ico 0 T, HasDerivWithinAt g 0 (Ici 0) u)
    (ht : t ∈ Ico 0 T) : g t = g 0 := by
  have hsub : ∀ u ∈ Icc 0 t, u ∈ Ico 0 T := fun u hu => ⟨hu.1, hu.2.trans_lt ht.2⟩
  refine constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun u hu => ((h u (hsub u hu)).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun u hu => (h u (hsub u (Ico_subset_Icc_self hu))).mono (Ici_subset_Ici.2 hu.1)) t
    ⟨ht.1, le_rfl⟩

/-- **The conserved form of the cooling law**: `x^(1-q) = 1 + (q-1) t/τ`. -/
theorem IsDepletion.rpow_eq (h : IsDepletion q τ T x) (ht : t ∈ Ico 0 T) :
    x t ^ (1 - q) = 1 + (q - 1) * t / τ := by
  have key := eq_init (g := fun u => x u ^ (1 - q) - (q - 1) * u / τ) (T := T) (fun u hu => by
    have hp := h.pos u hu
    have h1 := (h.rate u hu).rpow_const (p := 1 - q) (Or.inl hp.ne')
    have h2 : HasDerivWithinAt (fun u => (q - 1) * u / τ) ((q - 1) * 1 / τ) (Ici 0) u :=
      ((hasDerivWithinAt_id u _).const_mul (q - 1)).div_const τ
    refine (h1.sub h2).congr_deriv ?_
    have hc : x u ^ q * x u ^ (1 - q - 1) = 1 := by
      rw [← Real.rpow_add hp]; simp
    linear_combination (-(1 - q) / τ) * hc) ht
  simp only [h.init, Real.one_rpow, mul_zero, zero_div, sub_zero] at key
  linarith

/-- **At `q = 1` the density decays exponentially.** -/
theorem IsDepletion.eq_exp (h : IsDepletion 1 τ T x) (ht : t ∈ Ico 0 T) :
    x t = Real.exp (-t / τ) := by
  have key := eq_init (g := fun u => Real.log (x u) + u / τ) (T := T) (fun u hu => by
    have hp := h.pos u hu
    refine (((h.rate u hu).log hp.ne').add ((hasDerivWithinAt_id u _).div_const τ)).congr_deriv ?_
    rw [Real.rpow_one]; field_simp; ring) ht
  simp only [h.init, Real.log_one, zero_div, add_zero] at key
  rw [← Real.exp_log (h.pos t ht)]
  congr 1
  rw [neg_div]; linarith

/-- **At `q = 2` the density decays as `1/(1 + t/τ)`.** -/
theorem IsDepletion.eq_hyperbolic (h : IsDepletion 2 τ T x) (ht : t ∈ Ico 0 T) :
    x t = 1 / (1 + t / τ) := by
  have key := h.rpow_eq ht
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] at key
  rw [← inv_inv (x t), key, one_div]
  congr 1; ring

/-- **At `q = 0` the density falls linearly.** -/
theorem IsDepletion.eq_linear (h : IsDepletion 0 τ T x) (ht : t ∈ Ico 0 T) :
    x t = 1 - t / τ := by
  have key := h.rpow_eq ht
  rw [sub_zero, Real.rpow_one] at key
  rw [key]; ring

/-- **Finite lifetime below `q = 1`**: a positive solution cannot last beyond `τ/(1-q)`. -/
theorem IsDepletion.le_burnout (h : IsDepletion q τ T x) (hτ : 0 < τ) (hq : q < 1) :
    T ≤ τ / (1 - q) := by
  by_contra hT
  push Not at hT
  have hq' : 0 < 1 - q := by linarith
  have ht : τ / (1 - q) ∈ Ico 0 T := ⟨by positivity, hT⟩
  have h1 := h.rpow_eq ht
  have h2 := Real.rpow_pos_of_pos (h.pos _ ht) (1 - q)
  have h3 : 1 + (q - 1) * (τ / (1 - q)) / τ = 0 := by field_simp; ring
  linarith

/-- The explicit profile away from `q = 1`. -/
def profile (q τ t : ℝ) : ℝ := (1 + (q - 1) * t / τ) ^ (1 / (1 - q))

/-- The explicit profile solves the rate equation while its base is positive. -/
theorem profile_isDepletion (hq : q ≠ 1)
    (hbase : ∀ t ∈ Ico 0 T, 0 < 1 + (q - 1) * t / τ) :
    IsDepletion q τ T (profile q τ) where
  init := by simp [profile]
  pos t ht := Real.rpow_pos_of_pos (hbase t ht) _
  rate t ht := by
    have hb := hbase t ht
    have hq' : 1 - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
    have h1 : HasDerivWithinAt (fun u => 1 + (q - 1) * u / τ) ((q - 1) * 1 / τ) (Ici 0) t :=
      (((hasDerivWithinAt_id t _).const_mul (q - 1)).div_const τ).const_add 1
    refine (h1.rpow_const (p := 1 / (1 - q)) (Or.inl hb.ne')).congr_deriv ?_
    have he : 1 / (1 - q) - 1 = 1 / (1 - q) * q := by field_simp; ring
    rw [profile, ← Real.rpow_mul hb.le, he]
    field_simp
    ring

/-- The exponential solves the rate equation at `q = 1`, for all time. -/
theorem exp_isDepletion (τ T : ℝ) : IsDepletion 1 τ T (fun t => Real.exp (-t / τ)) where
  init := by simp
  pos t _ := Real.exp_pos _
  rate t _ := by
    have h := (((hasDerivAt_id t).neg.div_const τ).exp).hasDerivWithinAt (s := Ici 0)
    refine h.congr_deriv ?_
    simp only [Real.rpow_one, id, Pi.neg_apply]; ring

/-- **A burnout below `q = 1` is attained**: the profile is a positive solution up to `τ/(1-q)`
and vanishes there. -/
theorem burnout_attained (hτ : 0 < τ) (hq : q < 1) :
    IsDepletion q τ (τ / (1 - q)) (profile q τ) ∧ profile q τ (τ / (1 - q)) = 0 := by
  have hq' : 0 < 1 - q := by linarith
  refine ⟨profile_isDepletion hq.ne fun t ht => ?_, ?_⟩
  · have : (1 - q) * t / τ < 1 := by
      rw [div_lt_one hτ, mul_comm]; exact (lt_div_iff₀ hq').1 ht.2
    have e : (q - 1) * t / τ = -((1 - q) * t / τ) := by ring
    rw [e]; linarith
  · have h3 : 1 + (q - 1) * (τ / (1 - q)) / τ = 0 := by field_simp; ring
    rw [profile, h3, Real.zero_rpow (one_div_ne_zero hq'.ne')]

/-- **A positive density solution for all time exists exactly when `q ≥ 1`.** -/
theorem exists_global_iff (hτ : 0 < τ) :
    (∃ x, ∀ T, IsDepletion q τ T x) ↔ 1 ≤ q := by
  constructor
  · rintro ⟨x, hx⟩
    by_contra hq
    push Not at hq
    have := (hx (τ / (1 - q) + 1)).le_burnout hτ hq
    linarith
  · intro hq
    rcases hq.eq_or_lt with rfl | hq
    · exact ⟨_, exp_isDepletion τ⟩
    · refine ⟨profile q τ, fun T => profile_isDepletion hq.ne' fun t ht => ?_⟩
      have : 0 ≤ (q - 1) * t / τ :=
        div_nonneg (mul_nonneg (by linarith) ht.1) hτ.le
      linarith

/-- **With `μ = g n` a positive density solution lasts for all time exactly when `p ≥ 1`**, that
is when `κ` falls at least as fast as the density. -/
theorem exists_global_iff_one_le {p : ℝ} (hτ : 0 < τ) :
    (∃ x, ∀ T, IsDepletion (2 * p - 1) τ T x) ↔ 1 ≤ p := by
  rw [exists_global_iff hτ]; constructor <;> intro h <;> linarith

/-- **Where a horizon with `p < 1` becomes as narrow as the healing length.** With `r` the initial
value of `κ ξ / c`, the ratio `r x^(p-1)` is at least `1` exactly when `x ≤ r^(1/(1-p))`. -/
theorem one_le_widthRatio_iff {r p y : ℝ} (hr : 0 < r) (hy : 0 < y) (hp : p < 1) :
    1 ≤ r * y ^ (p - 1) ↔ y ≤ r ^ (1 / (1 - p)) := by
  have hp' : 0 < 1 - p := by linarith
  rw [one_div, Real.le_rpow_inv_iff_of_pos hy.le hr.le hp', show p - 1 = -(1 - p) by ring,
    Real.rpow_neg hy.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hy _)]

/-- Surface gravity at density ratio `x`. -/
def surfaceGravity (κ₀ p x : ℝ) : ℝ := κ₀ * x ^ p

/-- **Exponential cooling of a horizon as wide as the healing length** (`p = 1`). -/
theorem surfaceGravity_exp (κ₀ : ℝ) (h : IsDepletion (2 * 1 - 1) τ T x) (ht : t ∈ Ico 0 T) :
    surfaceGravity κ₀ 1 (x t) = κ₀ * Real.exp (-t / τ) := by
  norm_num at h
  rw [surfaceGravity, Real.rpow_one, h.eq_exp ht]

/-- **Cooling of a horizon of fixed width** (`p = 1/2`): `κ = κ₀ √(1 - t/τ)`. -/
theorem surfaceGravity_sqrt (κ₀ : ℝ) (h : IsDepletion (2 * (1 / 2) - 1) τ T x)
    (ht : t ∈ Ico 0 T) : surfaceGravity κ₀ (1 / 2) (x t) = κ₀ * Real.sqrt (1 - t / τ) := by
  norm_num at h
  rw [surfaceGravity, h.eq_linear ht, Real.sqrt_eq_rpow]

private lemma halves_iff {κ₀ p y : ℝ} (hκ : 0 < κ₀) (hp : 0 < p) (hy : 0 < y) :
    surfaceGravity κ₀ p y = κ₀ / 2 ↔ Real.log y = -(Real.log 2 / p) := by
  rw [surfaceGravity, div_eq_mul_inv κ₀ 2, mul_right_inj' hκ.ne',
    ← Real.log_injOn_pos.eq_iff (mem_Ioi.2 (Real.rpow_pos_of_pos hy p))
      (mem_Ioi.2 (by norm_num : (0 : ℝ) < 2⁻¹)),
    Real.log_rpow hy, Real.log_inv, ← neg_div, eq_div_iff hp.ne', mul_comm]

/-- **Half-life at `q = 1`**: `κ` halves exactly at `τ log 2 / p`. -/
theorem half_life_exp {κ₀ p : ℝ} (hκ : 0 < κ₀) (hp : 0 < p) (hτ : 0 < τ)
    (h : IsDepletion 1 τ T x) (ht : t ∈ Ico 0 T) :
    surfaceGravity κ₀ p (x t) = κ₀ / 2 ↔ t = τ * Real.log 2 / p := by
  rw [halves_iff hκ hp (h.pos t ht), h.eq_exp ht, Real.log_exp, neg_div, neg_inj,
    div_eq_iff hτ.ne', div_mul_eq_mul_div, mul_comm τ]

/-- **Half-life away from `q = 1`**: `κ` halves exactly at `τ (2^((q-1)/p) - 1)/(q-1)`. -/
theorem half_life {κ₀ p : ℝ} (hκ : 0 < κ₀) (hp : 0 < p) (hτ : 0 < τ) (hq : q ≠ 1)
    (h : IsDepletion q τ T x) (ht : t ∈ Ico 0 T) :
    surfaceGravity κ₀ p (x t) = κ₀ / 2 ↔ t = τ * (2 ^ ((q - 1) / p) - 1) / (q - 1) := by
  have hx := h.pos t ht
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
  have hq2 : q - 1 ≠ 0 := sub_ne_zero.2 hq
  have hb : 0 < 1 + (q - 1) * t / τ := h.rpow_eq ht ▸ Real.rpow_pos_of_pos hx _
  have hlog : (1 - q) * Real.log (x t) = Real.log (1 + (q - 1) * t / τ) := by
    rw [← Real.log_rpow hx, h.rpow_eq ht]
  have h2 : (0 : ℝ) < 2 ^ ((q - 1) / p) := Real.rpow_pos_of_pos (by norm_num) _
  have hl2 : Real.log (2 ^ ((q - 1) / p)) = (1 - q) * -(Real.log 2 / p) := by
    rw [Real.log_rpow (by norm_num)]; ring
  rw [halves_iff hκ hp hx, ← mul_right_inj' hq1, hlog, ← hl2,
    Real.log_injOn_pos.eq_iff (mem_Ioi.2 hb) (mem_Ioi.2 h2)]
  constructor
  · intro e; rw [← e]; field_simp; ring
  · rintro rfl; field_simp; ring

/-- **Energy balance.** With luminosity `L₀ x^(2p)`, the energy radiated by time `t` is
`(L₀ τ / 2)(1 - x²)`, the interaction energy the condensate has lost. -/
theorem radiated_energy {E : ℝ → ℝ} {L₀ p : ℝ} (hτ : τ ≠ 0)
    (h : IsDepletion (2 * p - 1) τ T x) (hE0 : E 0 = 0)
    (hE : ∀ u ∈ Ico 0 T, HasDerivWithinAt E (L₀ * x u ^ (2 * p)) (Ici 0) u)
    (ht : t ∈ Ico 0 T) : E t = L₀ * τ / 2 * (1 - x t ^ 2) := by
  have key := eq_init (g := fun u => E u + L₀ * τ / 2 * x u ^ 2) (T := T) (fun u hu => by
    refine ((hE u hu).add (((h.rate u hu).pow 2).const_mul (L₀ * τ / 2))).congr_deriv ?_
    have hc : x u ^ (2 * p - 1) * x u = x u ^ (2 * p) := by
      rw [← Real.rpow_add_one (h.pos u hu).ne', sub_add_cancel]
    rw [← hc]; push_cast; field_simp; ring) ht
  simp only [hE0, h.init] at key
  linarith

/-- **Consistency of the inputs.** The sound speed recomputed from the chemical potential returns
the stated `c` exactly when `μ = m c²`. -/
theorem soundSpeed_restart {μ m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    Real.sqrt (μ / m) = c ↔ μ = m * c ^ 2 := by
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hc, eq_div_iff hm.ne', ← sq, eq_comm, mul_comm]

end

end SKEFTHawking.AcousticCoolingLaw
