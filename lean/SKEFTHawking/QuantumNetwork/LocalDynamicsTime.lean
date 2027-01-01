import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import SKEFTHawking.QuantumNetwork.HeatBathCircuit

/-!
# Local dynamics needs a time proportional to the side to reach a symmetric ordered state

`IsingCircuitDepth` bounds the depth of local circuits that prepare the symmetric Ising state. This
file treats Markov dynamics in continuous time on the sites of a cube. Every site has its own rate,
at most one, at which its spin turns over, and the rate depends only on this spin and its neighbours
(`SpinFlip`). Heat-bath dynamics is an instance (`SpinFlip.ofHeatBath`). The start is a product law.

* `SpinFlip.semigroup`, `SpinFlip.lawAt`: the semigroup `exp (t Q)` of the generator `Q` and the law
  at time `t`. It is a probability law (`SpinFlip.isLaw_lawAt`) and solves the forward equation
  (`SpinFlip.hasDerivAt_mean_lawAt`).
* `SpinFlip.abs_cov_lawAt_le` (**finite speed of propagation**): on a graph with degrees at most `Δ`
  the covariance of two spins at distance `ρ` at time `t` is at most
  `(1 + 4 t) exp (2 Δ K t) / K ^ ρ` for every `K ≥ 1`.
* `variance_magnetization_lawAt_le`, `sq_le_of_dynamics`: so the average spin concentrates, and a
  law with symmetric order `q` in the cube cannot be close to the law at time `t`.
* `ising_dynamics_of_criticalBeta_lt`: for `d ≥ 2` and `β` above the critical value, at every time
  below `(m⁴ / 64) ^ (1 / d) L / (16 e d)` the law has total variation distance more than `m² / 4`
  from the symmetric Ising state in the cube of side `L`, for all large `L`.

## The proof of the covariance bound

Let `f` and `g` be functions of one spin each. The covariance at time `t` is the covariance of
`exp (t Q) f` and `exp (t Q) g` in the product law at the start plus the covariance created by the
dynamics, which grows at the rate `∑ x, rate x σ (D_x f) (D_x g)` with `D_x` the change under a flip
at `x`. Both terms are sums of products of oscillations. The oscillations of `exp (t Q) f` are
bounded by `exp (t A)` applied to those of `f`, where `A` is the adjacency matrix, and `A` is
symmetric. So both terms are bounded by the entries of `exp (2 t A)`. In the proof the semigroup is
replaced by `(1 + (t / N) Q) ^ N` with `N → ∞`.

## Scope

The dynamics uses only the sites of the cube, without ancillas. The rates may depend on the site and
on fixed spins outside the cube, but not on time. There is no randomness shared between the sites.
The bounds are lower bounds on the time. No upper bound is proved, and the theorem does not claim
that some dynamics of this kind reaches the symmetric state. How large the cube has to be is not
stated explicitly in the last theorem; `sq_le_of_dynamics` holds for every cube.

Bounds of this kind are standard. For spin-flip dynamics see T. M. Liggett, *Interacting Particle
Systems*, Springer (1985). For finite speed of propagation see E. H. Lieb and D. W. Robinson,
Commun. Math. Phys. 28 (1972) 251. For phases of mixed states and local evolutions see
M. B. Hastings, Phys. Rev. Lett. 107 (2011) 210501, and A. Coser and D. Pérez-García, Quantum 3
(2019) 174. No novelty is claimed.
-/

noncomputable section

open scoped BigOperators Topology
open Filter

namespace SKEFTHawking.QuantumNetwork.LocalDynamicsTime

open ShallowCircuitOrder
open HeatBathCircuit (HeatBath)
open HeatBathCircuit.HeatBath (OscLE)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Spin-flip dynamics in continuous time -/

/-- Turn over the spin at `x`. -/
def flipAt (x : V) (σ : V → Bool) : V → Bool := Function.update σ x (!σ x)

/-- **Spin-flip dynamics on a graph.** The spin at `x` turns over at the rate `rate x σ ≤ 1`, which
depends only on the spins at `x` and at its neighbours. An update at rate one that draws the new
spin at `x` from any law given these spins is of this form: the flip rate is the probability that
the new spin differs from the old one. The rates may differ from site to site. -/
structure SpinFlip (G : SimpleGraph V) where
  /-- The rate at which the spin at a site turns over. -/
  rate : V → (V → Bool) → ℝ
  /-- Rates are nonnegative. -/
  nonneg : ∀ x σ, 0 ≤ rate x σ
  /-- Rates are at most one. -/
  le_one : ∀ x σ, rate x σ ≤ 1
  /-- The rate at a site depends only on the spins at this site and at its neighbours. -/
  congr : ∀ x σ τ, σ x = τ x → (∀ y, G.Adj x y → σ y = τ y) → rate x σ = rate x τ

namespace SpinFlip

variable {G : SimpleGraph V} (D : SpinFlip G)

/-- The generator `(Q f) σ = ∑ x, rate x σ (f (σ with x turned over) - f σ)` on functions of the
configuration. -/
def generator : ((V → Bool) → ℝ) →L[ℝ] ((V → Bool) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f σ ↦ ∑ x, D.rate x σ * (f (flipAt x σ) - f σ)
      map_add' := fun f g ↦ funext fun σ ↦ by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      map_smul' := fun c f ↦ funext fun σ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring }

/-- The value of the generator. -/
theorem generator_apply (f : (V → Bool) → ℝ) (σ : V → Bool) :
    D.generator f σ = ∑ x, D.rate x σ * (f (flipAt x σ) - f σ) := rfl

/-- The semigroup `exp (t Q)` of the dynamics on functions. -/
def semigroup (t : ℝ) : ((V → Bool) → ℝ) →L[ℝ] ((V → Bool) → ℝ) :=
  NormedSpace.exp (t • D.generator)

/-- The law at time `t` of the dynamics started from the law `p`. -/
def lawAt (p : (V → Bool) → ℝ) (t : ℝ) (σ : V → Bool) : ℝ :=
  mean p (D.semigroup t (Pi.single σ 1))

/-- Means at time `t` are means at time zero of the function moved by the semigroup. -/
theorem mean_lawAt (p : (V → Bool) → ℝ) (t : ℝ) (f : (V → Bool) → ℝ) :
    mean (D.lawAt p t) f = mean p (D.semigroup t f) := by
  have h : f = ∑ σ, f σ • Pi.single σ (1 : ℝ) := by
    funext τ
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h, map_sum]
  simp only [map_smul, mean, lawAt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring

/-- **The forward equation.** The mean of `f` at time `t` has the derivative `E_t[Q f]`. -/
theorem hasDerivAt_mean_lawAt (p : (V → Bool) → ℝ) (f : (V → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ mean (D.lawAt p s) f) (mean (D.lawAt p t) (D.generator f)) t := by
  simp only [mean_lawAt]
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) D.generator t).clm_apply (hasDerivAt_const t f)
  have h2 := hasDerivAt_pi.mp h1
  refine (HasDerivAt.fun_sum fun σ (_ : σ ∈ Finset.univ) ↦ (h2 σ).const_mul (p σ)).congr_deriv ?_
  simp [mean, semigroup]

/-! ### Short time steps -/

/-- The step `1 + h Q`. For small `h ≥ 0` it is the transition operator of a Markov chain. -/
private def stepL (h : ℝ) : ((V → Bool) → ℝ) →L[ℝ] ((V → Bool) → ℝ) := 1 + h • D.generator

private theorem stepL_apply (h : ℝ) (f : (V → Bool) → ℝ) (σ : V → Bool) :
    D.stepL h f σ = f σ + h * ∑ x, D.rate x σ * (f (flipAt x σ) - f σ) := rfl

omit [DecidableEq V] in
private theorem sum_rate_le (σ : V → Bool) : ∑ x, D.rate x σ ≤ Fintype.card V := by
  refine (Finset.sum_le_sum fun x _ ↦ D.le_one x σ).trans ?_
  simp

private theorem stepL_eq (h : ℝ) (f : (V → Bool) → ℝ) (σ : V → Bool) :
    D.stepL h f σ = (1 - h * ∑ x, D.rate x σ) * f σ + h * ∑ x, D.rate x σ * f (flipAt x σ) := by
  rw [stepL_apply]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

private theorem stepL_mono {h : ℝ} (h0 : 0 ≤ h) (h1 : h * (Fintype.card V + 1) ≤ 1)
    {f g : (V → Bool) → ℝ} (hfg : ∀ σ, f σ ≤ g σ) (σ : V → Bool) :
    D.stepL h f σ ≤ D.stepL h g σ := by
  rw [stepL_eq, stepL_eq]
  have h2 := mul_le_mul_of_nonneg_left (D.sum_rate_le σ) h0
  refine add_le_add (mul_le_mul_of_nonneg_left (hfg σ) (by nlinarith))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left (hfg _) (D.nonneg x σ)) h0)

private theorem stepL_const (h a : ℝ) : D.stepL h (fun _ ↦ a) = fun _ ↦ a := by
  funext σ
  simp [stepL_apply]

private theorem abs_stepL_le {h : ℝ} (h0 : 0 ≤ h) (h1 : h * (Fintype.card V + 1) ≤ 1)
    {f : (V → Bool) → ℝ} {A : ℝ} (hf : ∀ σ, |f σ| ≤ A) (σ : V → Bool) :
    |D.stepL h f σ| ≤ A := by
  have h2 := D.stepL_mono h0 h1 (fun σ ↦ (abs_le.mp (hf σ)).2) σ
  have h3 := D.stepL_mono h0 h1 (fun σ ↦ (abs_le.mp (hf σ)).1) σ
  rw [stepL_const] at h2 h3
  exact abs_le.mpr ⟨h3, h2⟩

private theorem norm_stepL_le {h : ℝ} (h0 : 0 ≤ h) (h1 : h * (Fintype.card V + 1) ≤ 1)
    (f : (V → Bool) → ℝ) : ‖D.stepL h f‖ ≤ ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun σ ↦
    D.abs_stepL_le h0 h1 (fun τ ↦ norm_le_pi_norm f τ) σ

private theorem semigroup_add (s t : ℝ) (f : (V → Bool) → ℝ) :
    D.semigroup (s + t) f = D.semigroup s (D.semigroup t f) := by
  let _ : NormedAlgebra ℚ (((V → Bool) → ℝ) →L[ℝ] ((V → Bool) → ℝ)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have h : Commute (s • D.generator) (t • D.generator) :=
    ((Commute.refl D.generator).smul_left s).smul_right t
  rw [semigroup, add_smul, NormedSpace.exp_add_of_commute h]
  rfl

private theorem semigroup_zero (f : (V → Bool) → ℝ) : D.semigroup 0 f = f := by
  simp [semigroup, NormedSpace.exp_zero]

private theorem eventually_small (V : Type*) [Fintype V] (t : ℝ) :
    ∀ᶠ N : ℕ in atTop, t / N * (Fintype.card V + 1) ≤ 1 := by
  have h : Tendsto (fun N : ℕ ↦ t / N * (Fintype.card V + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat t).mul_const ((Fintype.card V : ℝ) + 1)
  exact h.eventually (ge_mem_nhds one_pos)

/-- **The semigroup is the limit of short time steps**: `(1 + (t / N) Q) ^ N → exp (t Q)`. -/
private theorem tendsto_stepL_pow {t : ℝ} (ht : 0 ≤ t) (f : (V → Bool) → ℝ) :
    Tendsto (fun N : ℕ ↦ (D.stepL (t / N) ^ N) f) atTop (𝓝 (D.semigroup t f)) := by
  rcases ht.eq_or_lt with rfl | ht
  · have h (N : ℕ) : (D.stepL (0 / N) ^ N) f = f := by simp [stepL]
    simp only [h, semigroup_zero]
    exact tendsto_const_nhds
  have hcont : Continuous fun s ↦ D.semigroup s f := by
    have h : Differentiable ℝ fun s : ℝ ↦ NormedSpace.exp (s • D.generator) := fun s ↦
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) D.generator s).differentiableAt
    exact h.continuous.clm_apply continuous_const
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hderiv : Tendsto (fun s : ℝ ↦ s⁻¹ • (D.semigroup s - 1)) (𝓝[≠] 0) (𝓝 D.generator) := by
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) D.generator 0)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
    have h2 := hasDerivAt_iff_tendsto_slope_zero.mp h
    simp only [zero_add, zero_smul, NormedSpace.exp_zero] at h2
    exact h2
  have hdiv : Tendsto (fun N : ℕ ↦ t / N) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat t,
      (eventually_gt_atTop 0).mono fun N hN ↦ (div_pos ht (Nat.cast_pos.mpr hN)).ne'⟩
  have herr : Tendsto (fun N : ℕ ↦
      t * ‖(t / N)⁻¹ • (D.semigroup (t / N) - 1) - D.generator‖ * C) atTop (𝓝 0) := by
    have h := ((hderiv.comp hdiv).sub_const D.generator).norm
    rw [sub_self, norm_zero] at h
    simpa using (h.const_mul t).mul_const C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr
  filter_upwards [eventually_small V t, eventually_gt_atTop 0] with N hN hN0
  have hN0' : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hh : 0 < t / N := div_pos ht hN0'
  have key : ∀ k ≤ N, ‖(D.stepL (t / N) ^ k) f - D.semigroup (k * (t / N)) f‖ ≤
      k * (‖D.semigroup (t / N) - D.stepL (t / N)‖ * C) := by
    intro k hk
    induction k with
    | zero => simp [semigroup_zero]
    | succ k ih =>
      have h1 : (D.stepL (t / N) ^ (k + 1)) f = D.stepL (t / N) ((D.stepL (t / N) ^ k) f) := by
        rw [pow_succ']; rfl
      have h2 : D.semigroup ((k + 1 : ℕ) * (t / N)) f =
          D.semigroup (t / N) (D.semigroup (k * (t / N)) f) := by
        rw [← semigroup_add]; congr 2; push_cast; ring
      have h3 : ‖D.semigroup (k * (t / N)) f‖ ≤ C := by
        refine hC _ ⟨by positivity, ?_⟩
        have h4 : (k : ℝ) ≤ N := Nat.cast_le.mpr (by omega)
        calc (k : ℝ) * (t / N) ≤ N * (t / N) := mul_le_mul_of_nonneg_right h4 hh.le
          _ = t := by field_simp
      let R : ((V → Bool) → ℝ) →L[ℝ] ((V → Bool) → ℝ) := D.semigroup (t / N) - D.stepL (t / N)
      have hR (g) : R g = D.semigroup (t / N) g - D.stepL (t / N) g := rfl
      rw [h1, h2, show D.stepL (t / N) ((D.stepL (t / N) ^ k) f) -
          D.semigroup (t / N) (D.semigroup (k * (t / N)) f) =
          D.stepL (t / N) ((D.stepL (t / N) ^ k) f - D.semigroup (k * (t / N)) f) -
          R (D.semigroup (k * (t / N)) f) by rw [map_sub, hR]; abel]
      refine (norm_sub_le _ _).trans ?_
      have h5 := (D.norm_stepL_le hh.le hN
        ((D.stepL (t / N) ^ k) f - D.semigroup (k * (t / N)) f)).trans (ih (by omega))
      have h6 : ‖R (D.semigroup (k * (t / N)) f)‖ ≤
          ‖D.semigroup (t / N) - D.stepL (t / N)‖ * C :=
        (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
      push_cast
      linarith
  have h1 := key N le_rfl
  rw [show (N : ℝ) * (t / N) = t by field_simp] at h1
  refine h1.trans (le_of_eq ?_)
  have h2 : D.semigroup (t / N) - D.stepL (t / N) =
      (t / N) • ((t / N)⁻¹ • (D.semigroup (t / N) - 1) - D.generator) := by
    rw [smul_sub, smul_inv_smul₀ hh.ne', stepL]
    abel
  rw [h2, norm_smul, Real.norm_of_nonneg hh.le]
  field_simp

/-- **The law at time `t ≥ 0` is a probability law.** -/
theorem isLaw_lawAt {p : (V → Bool) → ℝ} (hp : IsLaw p) {t : ℝ} (ht : 0 ≤ t) :
    IsLaw (D.lawAt p t) := by
  have hlim (f : (V → Bool) → ℝ) (σ : V → Bool) :=
    (tendsto_pi_nhds.mp (D.tendsto_stepL_pow ht f)) σ
  refine ⟨fun σ ↦ Finset.sum_nonneg fun τ _ ↦ mul_nonneg (hp.nonneg τ) ?_, ?_⟩
  · refine ge_of_tendsto (hlim (Pi.single σ 1) τ) ?_
    filter_upwards [eventually_small V t] with N hN
    have h (k : ℕ) : ∀ ζ, 0 ≤ (D.stepL (t / N) ^ k) (Pi.single σ 1) ζ := by
      induction k with
      | zero =>
        intro ζ
        change 0 ≤ (Pi.single σ 1 : (V → Bool) → ℝ) ζ
        rw [Pi.single_apply]
        split_ifs <;> norm_num
      | succ k ih =>
        intro ζ
        have h1 := D.stepL_mono (f := fun _ ↦ 0) (by positivity) hN ih ζ
        rw [stepL_const] at h1
        rw [pow_succ']
        exact h1
    exact h N τ
  · have h1 : D.semigroup t (fun _ ↦ 1) = fun _ ↦ 1 := by
      have h (N : ℕ) : (D.stepL (t / N) ^ N) (fun _ ↦ 1) = fun _ ↦ 1 := by
        generalize t / N = h
        induction N with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ']
          exact (congrArg (D.stepL h) ih).trans (D.stepL_const h 1)
      have h2 := D.tendsto_stepL_pow ht fun _ ↦ 1
      simp only [h] at h2
      exact tendsto_nhds_unique h2 tendsto_const_nhds
    have h2 := D.mean_lawAt p t fun _ ↦ 1
    rw [h1] at h2
    simpa [mean, hp.sum_eq_one] using h2

/-! ### Spread of oscillations -/

omit [Fintype V] in
private theorem flipAt_flipAt (x y : V) (σ : V → Bool) :
    flipAt x (flipAt y σ) = flipAt y (flipAt x σ) := by
  by_cases h : x = y
  · rw [h]
  · funext z
    unfold flipAt
    by_cases hx : z = x <;> by_cases hy : z = y <;> simp_all [Function.update_apply]

omit [Fintype V] in
private theorem flipAt_self (x : V) (σ : V → Bool) : flipAt x (flipAt x σ) = σ := by
  funext z
  by_cases hx : z = x <;> simp_all [flipAt, Function.update_apply]

omit [Fintype V] in
private theorem flipAt_of_ne {x z : V} (h : z ≠ x) (σ : V → Bool) : flipAt x σ z = σ z :=
  Function.update_of_ne h _ _

omit [Fintype V] in
private theorem abs_flip_le {f : (V → Bool) → ℝ} {c : V → ℝ} (hf : OscLE f c) (x : V)
    (σ : V → Bool) : |f (flipAt x σ) - f σ| ≤ c x :=
  hf x _ _ fun _ hz ↦ flipAt_of_ne hz σ

omit [Fintype V] in
private theorem oscLE_of_flip {f : (V → Bool) → ℝ} {c : V → ℝ}
    (h : ∀ x σ, |f (flipAt x σ) - f σ| ≤ c x) : OscLE f c := by
  intro y σ τ hστ
  by_cases hy : σ y = τ y
  · have he : σ = τ := funext fun z ↦ by
      by_cases hz : z = y
      · rw [hz, hy]
      · exact hστ z hz
    rw [he, sub_self, abs_zero]
    exact (abs_nonneg _).trans (h y τ)
  · have he : σ = flipAt y τ := funext fun z ↦ by
      by_cases hz : z = y
      · subst hz
        simp only [flipAt, Function.update_self]
        cases hσ : σ z <;> cases hτ : τ z <;> simp_all
      · rw [flipAt_of_ne hz, hστ z hz]
    rw [he]
    exact h y τ

variable [DecidableRel G.Adj]

/-- The matrix `1 + h A`, with `A` the adjacency matrix. It bounds the spread of oscillations in one
short step. -/
private def spreadM (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ) : Matrix V V ℝ :=
  1 + h • G.adjMatrix ℝ

open Matrix in
/-- **Oscillations after a short step.** -/
private theorem oscLE_stepL {h : ℝ} (h0 : 0 ≤ h) (h1 : h * (Fintype.card V + 1) ≤ 1)
    {f : (V → Bool) → ℝ} {c : V → ℝ} (hf : OscLE f c) :
    OscLE (D.stepL h f) (spreadM G h *ᵥ c) := by
  refine oscLE_of_flip fun w σ ↦ ?_
  have hc (x) : 0 ≤ c x := (abs_nonneg _).trans (abs_flip_le hf x σ)
  let d : ℝ := f (flipAt w σ) - f σ
  let b (x : V) : ℝ := D.rate x (flipAt w σ) * (f (flipAt x (flipAt w σ)) - f (flipAt w σ)) -
    D.rate x σ * (f (flipAt x σ) - f σ)
  let θ (x : V) : ℝ := D.rate x σ + if x = w then D.rate w (flipAt w σ) else 0
  have hd : |d| ≤ c w := abs_flip_le hf w σ
  have hb (x : V) : |b x + θ x * d| ≤ θ x * c w + if G.Adj w x then c x else 0 := by
    by_cases hx : x = w
    · subst hx
      have he : b x + θ x * d = 0 := by
        simp only [b, θ, d, flipAt_self, ite_true]
        ring
      rw [he, abs_zero]
      have h2 : 0 ≤ θ x := by
        simp only [θ, ite_true]
        exact add_nonneg (D.nonneg _ _) (D.nonneg _ _)
      have h3 := mul_nonneg h2 (hc x)
      split_ifs
      · linarith [hc x]
      · linarith
    · have hθ : θ x = D.rate x σ := by simp [θ, hx]
      have h2 : |f (flipAt w (flipAt x σ)) - f (flipAt x σ)| ≤ c w := abs_flip_le hf w _
      have h3 := mul_le_mul_of_nonneg_left h2 (D.nonneg x σ)
      by_cases hwx : G.Adj w x
      · have he : b x + θ x * d = D.rate x σ * (f (flipAt w (flipAt x σ)) - f (flipAt x σ)) +
            (D.rate x (flipAt w σ) - D.rate x σ) *
              (f (flipAt x (flipAt w σ)) - f (flipAt w σ)) := by
          simp only [b, d, hθ, flipAt_flipAt x w]
          ring
        rw [he, hθ, ite_eq_left hwx]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (D.nonneg x σ)]
        have h4 : |D.rate x (flipAt w σ) - D.rate x σ| ≤ 1 := abs_sub_le_iff.mpr
          ⟨by linarith [D.le_one x (flipAt w σ), D.nonneg x σ],
            by linarith [D.nonneg x (flipAt w σ), D.le_one x σ]⟩
        have h5 := mul_le_mul h4 (abs_flip_le hf x (flipAt w σ)) (abs_nonneg _) zero_le_one
        linarith
      · have hr : D.rate x (flipAt w σ) = D.rate x σ := D.congr _ _ _ (flipAt_of_ne hx σ)
          fun y hy ↦ flipAt_of_ne (fun h : y = w ↦ hwx (h ▸ hy.symm)) σ
        have he : b x + θ x * d =
            D.rate x σ * (f (flipAt w (flipAt x σ)) - f (flipAt x σ)) := by
          simp only [b, d, hθ, hr, flipAt_flipAt x w]
          ring
        rw [he, hθ, ite_eq_right hwx, abs_mul, abs_of_nonneg (D.nonneg x σ), add_zero]
        exact h3
  have hθ0 : ∑ x, θ x ≤ Fintype.card V + 1 := by
    simp only [θ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact add_le_add (D.sum_rate_le σ) (D.le_one _ _)
  have h2 : h * ∑ x, θ x ≤ 1 := (mul_le_mul_of_nonneg_left hθ0 h0).trans h1
  have he : D.stepL h f (flipAt w σ) - D.stepL h f σ =
      (1 - h * ∑ x, θ x) * d + h * ∑ x, (b x + θ x * d) := by
    have hs : ∑ x, (b x + θ x * d) = ∑ x, b x + (∑ x, θ x) * d := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    have hs' : ∑ x, b x =
        ∑ x, D.rate x (flipAt w σ) * (f (flipAt x (flipAt w σ)) - f (flipAt w σ)) -
          ∑ x, D.rate x σ * (f (flipAt x σ) - f σ) := Finset.sum_sub_distrib _ _
    have hd' : d = f (flipAt w σ) - f σ := rfl
    rw [stepL_apply, stepL_apply, hs, hs']
    linear_combination hd'
  have hM : (spreadM G h *ᵥ c) w = c w + h * ∑ x, if G.Adj w x then c x else 0 := by
    rw [spreadM, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
  rw [he, hM]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg h0]
  have h3 := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr h2)
  have h4 := mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hb x)) h0
  have h5 : ∑ x, (θ x * c w + if G.Adj w x then c x else 0) =
      (∑ x, θ x) * c w + ∑ x, if G.Adj w x then c x else 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]
  rw [h5] at h4
  linarith

open Matrix in
private theorem oscLE_stepL_pow {h : ℝ} (h0 : 0 ≤ h) (h1 : h * (Fintype.card V + 1) ≤ 1)
    {f : (V → Bool) → ℝ} {c : V → ℝ} (hf : OscLE f c) (k : ℕ) :
    OscLE ((D.stepL h ^ k) f) (spreadM G h ^ k *ᵥ c) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have h2 := D.oscLE_stepL h0 h1 ih
    rw [Matrix.mulVec_mulVec, ← pow_succ'] at h2
    rw [pow_succ']
    exact h2

/-! ### The covariance created in one step -/

omit [DecidableRel G.Adj] in
/-- One short step creates a covariance of at most `h ∑ c d` plus a term of second order. -/
private theorem abs_step_defect_le {h : ℝ} (h0 : 0 ≤ h) {f g : (V → Bool) → ℝ} {c d : V → ℝ}
    (hf : OscLE f c) (hg : OscLE g d) (σ : V → Bool) :
    |D.stepL h (f * g) σ - D.stepL h f σ * D.stepL h g σ| ≤
      h * ∑ x, c x * d x + h ^ 2 * ((∑ x, c x) * ∑ x, d x) := by
  have hQ {f : (V → Bool) → ℝ} {c : V → ℝ} (hf : OscLE f c) :
      |∑ x, D.rate x σ * (f (flipAt x σ) - f σ)| ≤ ∑ x, c x := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (D.nonneg x σ)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (D.le_one x σ)).trans (abs_flip_le hf x σ)
  have he : D.stepL h (f * g) σ - D.stepL h f σ * D.stepL h g σ =
      h * ∑ x, D.rate x σ * ((f (flipAt x σ) - f σ) * (g (flipAt x σ) - g σ)) -
        h ^ 2 * ((∑ x, D.rate x σ * (f (flipAt x σ) - f σ)) *
          ∑ x, D.rate x σ * (g (flipAt x σ) - g σ)) := by
    have h2 : ∑ x, D.rate x σ * ((f * g) (flipAt x σ) - (f * g) σ) =
        ∑ x, D.rate x σ * ((f (flipAt x σ) - f σ) * (g (flipAt x σ) - g σ)) +
          f σ * ∑ x, D.rate x σ * (g (flipAt x σ) - g σ) +
          g σ * ∑ x, D.rate x σ * (f (flipAt x σ) - f σ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by simp only [Pi.mul_apply]; ring
    rw [stepL_apply, stepL_apply, stepL_apply, h2, Pi.mul_apply]
    ring
  rw [he]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg h0]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _ ↦ ?_)) h0
    rw [abs_mul, abs_of_nonneg (D.nonneg x σ), abs_mul]
    refine (mul_le_of_le_one_left (by positivity) (D.le_one x σ)).trans ?_
    exact mul_le_mul (abs_flip_le hf x σ) (abs_flip_le hg x σ) (abs_nonneg _)
      ((abs_nonneg _).trans (abs_flip_le hf x σ))
  · rw [abs_mul, abs_of_nonneg (sq_nonneg h), abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hQ hf) (hQ hg) (abs_nonneg _)
      ((abs_nonneg _).trans (hQ hf))) (sq_nonneg h)

open Matrix in
private theorem abs_pow_defect_le {h : ℝ} (h0 : 0 ≤ h) (h1 : h * (Fintype.card V + 1) ≤ 1)
    {f g : (V → Bool) → ℝ} {c d : V → ℝ} (hf : OscLE f c) (hg : OscLE g d) {B : ℝ} (N : ℕ)
    (hB : ∀ k < N, h * ∑ x, (spreadM G h ^ k *ᵥ c) x * (spreadM G h ^ k *ᵥ d) x +
      h ^ 2 * ((∑ x, (spreadM G h ^ k *ᵥ c) x) * ∑ x, (spreadM G h ^ k *ᵥ d) x) ≤ B)
    (σ : V → Bool) :
    |(D.stepL h ^ N) (f * g) σ - (D.stepL h ^ N) f σ * (D.stepL h ^ N) g σ| ≤ N * B := by
  induction N generalizing σ with
  | zero => simp
  | succ N ih =>
    let F := (D.stepL h ^ N) f
    let K := (D.stepL h ^ N) g
    have h2 := D.abs_stepL_le h0 h1 (f := (D.stepL h ^ N) (f * g) - F * K)
      (ih fun k hk ↦ hB k (by omega)) σ
    have h3 := (D.abs_step_defect_le h0 (D.oscLE_stepL_pow h0 h1 hf N)
      (D.oscLE_stepL_pow h0 h1 hg N) σ).trans (hB N (by omega))
    rw [map_sub, Pi.sub_apply] at h2
    have h4 (f : (V → Bool) → ℝ) : (D.stepL h ^ (N + 1)) f σ = D.stepL h ((D.stepL h ^ N) f) σ := by
      rw [pow_succ']; rfl
    rw [h4, h4, h4]
    have h5 := (abs_add_le _ _).trans (add_le_add h2 h3)
    push_cast
    refine le_trans (le_of_eq (congrArg abs ?_)) (h5.trans (le_of_eq (by ring)))
    simp only [F, K]
    ring

/-! ### Entries of the spread matrix -/

/-- **Weighted bound.** Let `ρ` change by at most one along a bond and let the degrees be at most
`Δ`. Then the entries of `(1 + h A) ^ k` are at most `(1 + h Δ K) ^ k / K ^ ρ`. -/
private theorem spreadM_pow_le {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) {K : ℝ} (hK : 1 ≤ K) {ρ : V → V → ℕ} (hρ0 : ∀ v, ρ v v = 0)
    (hρ : ∀ x y v, G.Adj x y → ρ x v ≤ ρ y v + 1) {h : ℝ} (h0 : 0 ≤ h) (k : ℕ) (x v : V) :
    0 ≤ (spreadM G h ^ k) x v ∧ (spreadM G h ^ k) x v ≤ (1 + h * (Δ * K)) ^ k / K ^ ρ x v := by
  have hK0 : 0 < K := by linarith
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_apply, pow_zero]
    split_ifs with hx
    · subst hx; simp [hρ0]
    · exact ⟨le_rfl, by positivity⟩
  | succ k ih =>
    have he : (spreadM G h ^ (k + 1)) x v = (spreadM G h ^ k) x v +
        h * ∑ w ∈ G.neighborFinset x, (spreadM G h ^ k) w v := by
      rw [pow_succ']
      nth_rewrite 1 [spreadM]
      rw [add_mul, one_mul, Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
        SimpleGraph.adjMatrix_mul_apply]
    rw [he]
    have hsum := Finset.sum_nonneg fun w (_ : w ∈ G.neighborFinset x) ↦ (ih w).1
    refine ⟨add_nonneg (ih x).1 (mul_nonneg h0 hsum), ?_⟩
    let E : ℝ := (1 + h * (Δ * K)) ^ k
    have hE : 0 ≤ E := by positivity
    have h2 : ∑ w ∈ G.neighborFinset x, (spreadM G h ^ k) w v ≤ Δ * (K * (E / K ^ ρ x v)) := by
      refine (Finset.sum_le_card_nsmul _ _ (K * (E / K ^ ρ x v)) fun w hw ↦ ?_).trans ?_
      · refine (ih w).2.trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : K ^ ρ x v ≤ K ^ (ρ w v + 1) :=
          pow_le_pow_right₀ hK (hρ x w v ((G.mem_neighborFinset x w).mp hw))
        calc E * K ^ ρ x v ≤ E * K ^ (ρ w v + 1) := mul_le_mul_of_nonneg_left h3 hE
          _ = K * E * K ^ ρ w v := by ring
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hΔ x)) (by positivity)
    calc _ ≤ E / K ^ ρ x v + h * (Δ * (K * (E / K ^ ρ x v))) :=
          add_le_add (ih x).2 (mul_le_mul_of_nonneg_left h2 h0)
      _ = (1 + h * (Δ * K)) ^ (k + 1) / K ^ ρ x v := by simp only [E]; ring

private theorem sum_spreadM_mul (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ) (k : ℕ)
    (u v : V) :
    ∑ x, (spreadM G h ^ k) x u * (spreadM G h ^ k) x v = (spreadM G h ^ (2 * k)) u v := by
  have hT : (spreadM G h ^ k).transpose = spreadM G h ^ k := by
    rw [Matrix.transpose_pow, spreadM, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_smul, SimpleGraph.transpose_adjMatrix]
  rw [two_mul, pow_add, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  exact congrFun (congrFun hT u) x

end SpinFlip

/-! ## Product laws -/

section Product

/-- The law of independent spins, where the spin at `v` is `true` with probability `p v`. -/
def productLaw (p : V → ℝ) (σ : V → Bool) : ℝ := ∏ v, if σ v then p v else 1 - p v

variable {p : V → ℝ}

/-- A product law is a probability law. -/
theorem isLaw_productLaw (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) : IsLaw (productLaw p) := by
  refine ⟨fun σ ↦ Finset.prod_nonneg fun v _ ↦ ?_, ?_⟩
  · split_ifs
    exacts [h0 v, sub_nonneg.mpr (h1 v)]
  · unfold productLaw
    rw [← Fintype.prod_sum fun v (b : Bool) ↦ if b then p v else 1 - p v]
    exact Finset.prod_eq_one fun v _ ↦ by simp

/-- Drawing one spin after the other from a product law, as updates that read nothing. -/
private def productBath (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) :
    HeatBath (⊥ : SimpleGraph V) where
  up v _ := p v
  nonneg v _ := h0 v
  le_one v _ := h1 v
  congr _ _ _ _ := rfl

private theorem foldr_productBath (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) (f : (V → Bool) → ℝ)
    (x : V → Bool) :
    (Finset.univ : Finset V).toList.foldr (productBath h0 h1).update f x =
      mean (productLaw p) f := by
  rw [← (productBath h0 h1).sum_layerProb_mul (Finset.nodup_toList _) (fun _ _ _ _ h ↦ h) f x]
  simp [mean, productLaw, HeatBath.layerProb, HeatBath.prob, productBath]

omit [Fintype V] in
private theorem oscLE_foldr_productBath [Fintype V] (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1)
    {f : (V → Bool) → ℝ} {c : V → ℝ} (hf : OscLE f c) (l : List V) :
    OscLE (l.foldr (productBath h0 h1).update f) c := by
  induction l with
  | nil => exact hf
  | cons v l ih =>
    have h := ih.update (U := productBath h0 h1) (C := fun _ _ ↦ 0)
      (fun _ _ _ _ _ ↦ by simp [productBath]) v
    intro y σ τ hστ
    refine (h y σ τ hστ).trans ?_
    unfold MarkovSemigroups.sweepStep
    split_ifs with hy
    · exact (abs_nonneg _).trans (ih y σ τ hστ)
    · simp

/-- **Covariance in a product law.** If `c` and `d` bound the oscillations of `f` and `g`, the
covariance of `f` and `g` in a product law is at most `∑ c d / 4`. -/
theorem abs_cov_productLaw_le (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) {f g : (V → Bool) → ℝ}
    {c d : V → ℝ} (hf : OscLE f c) (hg : OscLE g d) :
    |mean (productLaw p) (f * g) - mean (productLaw p) f * mean (productLaw p) g| ≤
      (∑ x, c x * d x) / 4 := by
  let U := productBath h0 h1
  have key (l : List V) : ∀ x, |l.foldr U.update (f * g) x -
      l.foldr U.update f x * l.foldr U.update g x| ≤ (l.map fun v ↦ c v * d v).sum / 4 := by
    induction l with
    | nil => intro x; simp
    | cons v l ih =>
      intro x
      let H := l.foldr U.update (f * g)
      let F := l.foldr U.update f
      let K := l.foldr U.update g
      let a := Function.update x v true
      let b := Function.update x v false
      have hab : ∀ z, z ≠ v → a z = b z := fun z hz ↦ by simp [a, b, hz]
      have hF : |F a - F b| ≤ c v := oscLE_foldr_productBath h0 h1 hf l v a b hab
      have hK : |K a - K b| ≤ d v := oscLE_foldr_productBath h0 h1 hg l v a b hab
      have hp := h0 v
      have hp' := sub_nonneg.mpr (h1 v)
      change |(p v * H a + (1 - p v) * H b) - (p v * F a + (1 - p v) * F b) *
        (p v * K a + (1 - p v) * K b)| ≤ _
      have he : (p v * H a + (1 - p v) * H b) - (p v * F a + (1 - p v) * F b) *
          (p v * K a + (1 - p v) * K b) = p v * (H a - F a * K a) + (1 - p v) * (H b - F b * K b) +
            p v * (1 - p v) * ((F a - F b) * (K a - K b)) := by ring
      rw [he]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul (F a - F b), abs_of_nonneg hp, abs_of_nonneg hp',
        abs_of_nonneg (mul_nonneg hp hp')]
      have h2 := mul_le_mul_of_nonneg_left (ih a) hp
      have h3 := mul_le_mul_of_nonneg_left (ih b) hp'
      have h4 := mul_le_mul hF hK (abs_nonneg _) ((abs_nonneg _).trans hF)
      have h5 : p v * (1 - p v) ≤ 1 / 4 := by nlinarith [sq_nonneg (p v - 1 / 2)]
      have h6 := mul_le_mul h5 h4 (by positivity) (by norm_num)
      rw [List.map_cons, List.sum_cons]
      change p v * |H a - F a * K a| ≤ _ at h2
      change (1 - p v) * |H b - F b * K b| ≤ _ at h3
      linarith
  have h := key (Finset.univ : Finset V).toList fun _ ↦ false
  rw [foldr_productBath, foldr_productBath, foldr_productBath, Finset.sum_map_toList] at h
  exact h

end Product

/-! ## Finite speed of propagation -/

private theorem abs_mean_le {p : (V → Bool) → ℝ} (hp : IsLaw p) {f : (V → Bool) → ℝ} {A : ℝ}
    (hf : ∀ σ, |f σ| ≤ A) : |mean p f| ≤ A := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ σ, |p σ * f σ| ≤ ∑ σ, p σ * A := Finset.sum_le_sum fun σ _ ↦ by
        rw [abs_mul, abs_of_nonneg (hp.nonneg σ)]
        exact mul_le_mul_of_nonneg_left (hf σ) (hp.nonneg σ)
    _ = A := by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]

namespace SpinFlip

variable {G : SimpleGraph V} (D : SpinFlip G) [DecidableRel G.Adj]

open Matrix in
private theorem abs_cov_steps_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) {K : ℝ} (hK : 1 ≤ K)
    {ρ : V → V → ℕ} (hρ0 : ∀ v, ρ v v = 0) (hρ : ∀ x y v, G.Adj x y → ρ x v ≤ ρ y v + 1)
    {p : V → ℝ} (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) {t : ℝ} (ht : 0 ≤ t) {u v : V}
    {f g : (V → Bool) → ℝ} (hf : OscLE f (Pi.single u 2)) (hg : OscLE g (Pi.single v 2)) {N : ℕ}
    (hN0 : 0 < N) (hN : t / N * (Fintype.card V + 1) ≤ 1) :
    |mean (productLaw p) ((D.stepL (t / N) ^ N) (f * g)) -
        mean (productLaw p) ((D.stepL (t / N) ^ N) f) *
          mean (productLaw p) ((D.stepL (t / N) ^ N) g)| ≤
      (1 + 4 * t) * Real.exp (2 * (Δ * K) * t) / K ^ ρ u v +
        t ^ 2 / N * (2 * Fintype.card V * Real.exp (2 * (Δ * K) * t)) ^ 2 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  let h : ℝ := t / N
  have hh : 0 ≤ h := by positivity
  have hNh : N * h = t := by simp only [h]; field_simp
  let E : ℝ := Real.exp (2 * (Δ * K) * t)
  have hE : 0 < E := Real.exp_pos _
  have hK0 : 0 < K := by linarith
  have hpow (k : ℕ) (hk : k ≤ 2 * N) : (1 + h * (Δ * K)) ^ k ≤ E := by
    have h2 : 1 + h * (Δ * K) ≤ Real.exp (h * (Δ * K)) := by
      linarith [Real.add_one_le_exp (h * (Δ * K))]
    refine (pow_le_pow_left₀ (by positivity) h2 k).trans ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have h3 : (k : ℝ) ≤ 2 * N := by exact_mod_cast hk
    calc (k : ℝ) * (h * (Δ * K)) ≤ 2 * N * (h * (Δ * K)) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 2 * (Δ * K) * t := by rw [← hNh]; ring
  have hent (k : ℕ) (w x : V) : (spreadM G h ^ k *ᵥ Pi.single w 2) x =
      2 * (spreadM G h ^ k) x w := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  have hdot (k : ℕ) (hk : k ≤ N) : ∑ x, (spreadM G h ^ k *ᵥ Pi.single u 2) x *
      (spreadM G h ^ k *ᵥ Pi.single v 2) x ≤ 4 * (E / K ^ ρ u v) := by
    have h2 : ∑ x, (spreadM G h ^ k *ᵥ Pi.single u 2) x * (spreadM G h ^ k *ᵥ Pi.single v 2) x =
        4 * (spreadM G h ^ (2 * k)) u v := by
      rw [← sum_spreadM_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hent, hent]; ring
    rw [h2]
    refine mul_le_mul_of_nonneg_left ((spreadM_pow_le hΔ hK hρ0 hρ hh _ u v).2.trans ?_)
      (by norm_num)
    exact div_le_div_of_nonneg_right (hpow _ (by omega)) (by positivity)
  have hsum (k : ℕ) (hk : k ≤ N) (w : V) : 0 ≤ ∑ x, (spreadM G h ^ k *ᵥ Pi.single w 2) x ∧
      ∑ x, (spreadM G h ^ k *ᵥ Pi.single w 2) x ≤ 2 * Fintype.card V * E := by
    simp only [hent]
    refine ⟨Finset.sum_nonneg fun x _ ↦ mul_nonneg zero_le_two
      (spreadM_pow_le hΔ hK hρ0 hρ hh k x w).1, ?_⟩
    refine (Finset.sum_le_card_nsmul _ _ (2 * E) fun x _ ↦ ?_).trans (le_of_eq ?_)
    · refine mul_le_mul_of_nonneg_left ((spreadM_pow_le hΔ hK hρ0 hρ hh k x w).2.trans ?_)
        zero_le_two
      exact (div_le_self (by positivity) (one_le_pow₀ hK)).trans (hpow k (by omega))
    · rw [Finset.card_univ, nsmul_eq_mul]; ring
  have h2 := D.abs_pow_defect_le hh hN hf hg
    (B := h * (4 * (E / K ^ ρ u v)) + h ^ 2 * (2 * Fintype.card V * E) ^ 2) N fun k hk ↦ by
      refine add_le_add (mul_le_mul_of_nonneg_left (hdot k hk.le) hh)
        (mul_le_mul_of_nonneg_left ?_ (sq_nonneg h))
      rw [sq]
      exact mul_le_mul (hsum k hk.le u).2 (hsum k hk.le v).2 (hsum k hk.le v).1 (by positivity)
  have h3 := abs_mean_le (isLaw_productLaw h0 h1) h2
  have h4 := (abs_cov_productLaw_le h0 h1 (D.oscLE_stepL_pow hh hN hf N)
    (D.oscLE_stepL_pow hh hN hg N)).trans (div_le_div_of_nonneg_right (hdot N le_rfl) (by norm_num))
  let P := productLaw p
  let F := (D.stepL h ^ N) f
  let J := (D.stepL h ^ N) g
  let H := (D.stepL h ^ N) (f * g)
  have h5 : mean P H - mean P F * mean P J =
      mean P (fun σ ↦ H σ - F σ * J σ) + (mean P (F * J) - mean P F * mean P J) := by
    have h6 : mean P (fun σ ↦ H σ - F σ * J σ) = mean P H - mean P (F * J) := by
      simp only [mean, mul_sub, Finset.sum_sub_distrib, Pi.mul_apply]
    rw [h6]; ring
  change |mean P H - mean P F * mean P J| ≤ _
  rw [h5]
  refine (abs_add_le _ _).trans ((add_le_add h3 h4).trans (le_of_eq ?_))
  have h7 : N * (h * (4 * (E / K ^ ρ u v)) + h ^ 2 * (2 * Fintype.card V * E) ^ 2) =
      t * (4 * (E / K ^ ρ u v)) + t ^ 2 / N * (2 * Fintype.card V * E) ^ 2 := by
    simp only [h]
    field_simp
  rw [h7]
  change _ = (1 + 4 * t) * E / K ^ ρ u v + t ^ 2 / N * (2 * Fintype.card V * E) ^ 2
  ring

omit [DecidableRel G.Adj] in
private theorem tendsto_mean_steps (p : (V → Bool) → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (f : (V → Bool) → ℝ) :
    Tendsto (fun N : ℕ ↦ mean p ((D.stepL (t / N) ^ N) f)) atTop
      (𝓝 (mean (D.lawAt p t) f)) := by
  rw [mean_lawAt]
  exact tendsto_finsetSum _ fun σ _ ↦
    (tendsto_pi_nhds.mp (D.tendsto_stepL_pow ht f) σ).const_mul _

private theorem abs_cov_lawAt_le_of_oscLE {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) {K : ℝ} (hK : 1 ≤ K)
    {ρ : V → V → ℕ} (hρ0 : ∀ v, ρ v v = 0) (hρ : ∀ x y v, G.Adj x y → ρ x v ≤ ρ y v + 1)
    {p : V → ℝ} (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) {t : ℝ} (ht : 0 ≤ t) {u v : V}
    {f g : (V → Bool) → ℝ} (hf : OscLE f (Pi.single u 2)) (hg : OscLE g (Pi.single v 2)) :
    |mean (D.lawAt (productLaw p) t) (f * g) - mean (D.lawAt (productLaw p) t) f *
        mean (D.lawAt (productLaw p) t) g| ≤
      (1 + 4 * t) * Real.exp (2 * (Δ * K) * t) / K ^ ρ u v := by
  generalize hA : (1 + 4 * t) * Real.exp (2 * (Δ * K) * t) / K ^ ρ u v = A
  generalize hC : (2 * Fintype.card V * Real.exp (2 * (Δ * K) * t)) ^ 2 = C
  have hR : Tendsto (fun N : ℕ ↦ A + t ^ 2 / N * C) atTop (𝓝 A) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (t ^ 2)).mul_const C).const_add A
  have hL := ((D.tendsto_mean_steps (productLaw p) ht (f * g)).sub
    ((D.tendsto_mean_steps (productLaw p) ht f).mul
      (D.tendsto_mean_steps (productLaw p) ht g))).abs
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [eventually_small V t, eventually_gt_atTop 0] with N hN hN0
  rw [← hA, ← hC]
  exact D.abs_cov_steps_le hΔ hK hρ0 hρ h0 h1 ht hf hg hN0 hN

/-- **Finite speed of propagation.** Start spin-flip dynamics with rates at most one, on a graph
with degrees at most `Δ`, from a product law. Let `ρ` be a distance function that changes by at most
one along a bond. For functions `φ` and `ψ` of one spin with values in `[-1, 1]` and every `K ≥ 1`,
the covariance of `φ` at `u` and `ψ` at `v` at time `t ≥ 0` is at most
`(1 + 4 t) exp (2 Δ K t) / K ^ ρ u v`. -/
theorem abs_cov_lawAt_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) {K : ℝ} (hK : 1 ≤ K)
    {ρ : V → V → ℕ} (hρ0 : ∀ v, ρ v v = 0) (hρ : ∀ x y v, G.Adj x y → ρ x v ≤ ρ y v + 1)
    {p : V → ℝ} (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) {t : ℝ} (ht : 0 ≤ t) (u v : V)
    {φ ψ : Bool → ℝ} (hφ : ∀ b, |φ b| ≤ 1) (hψ : ∀ b, |ψ b| ≤ 1) :
    |mean (D.lawAt (productLaw p) t) (fun σ ↦ φ (σ u) * ψ (σ v)) -
        mean (D.lawAt (productLaw p) t) (fun σ ↦ φ (σ u)) *
          mean (D.lawAt (productLaw p) t) (fun σ ↦ ψ (σ v))| ≤
      (1 + 4 * t) * Real.exp (2 * (Δ * K) * t) / K ^ ρ u v := by
  have hosc (w : V) {χ : Bool → ℝ} (hχ : ∀ b, |χ b| ≤ 1) :
      OscLE (fun σ : V → Bool ↦ χ (σ w)) (Pi.single w 2) := by
    intro y σ τ hστ
    by_cases hy : w = y
    · subst hy
      rw [Pi.single_eq_same]
      exact (abs_sub _ _).trans (by linarith [hχ (σ w), hχ (τ w)])
    · simp [hστ w hy, Ne.symm hy]
  exact D.abs_cov_lawAt_le_of_oscLE hΔ hK hρ0 hρ h0 h1 ht (hosc u hφ) (hosc v hψ)

end SpinFlip

/-- **Heat-bath (Glauber) dynamics in continuous time.** Every site is updated by the heat bath at
rate one. The flip rate is the probability that the new spin differs from the old one. -/
def SpinFlip.ofHeatBath {G : SimpleGraph V} (U : HeatBath G) : SpinFlip G where
  rate x σ := U.prob x σ (!σ x)
  nonneg x σ := by
    have h0 := U.nonneg x σ
    have h1 := U.le_one x σ
    unfold HeatBath.prob
    split_ifs <;> linarith
  le_one x σ := by
    have h0 := U.nonneg x σ
    have h1 := U.le_one x σ
    unfold HeatBath.prob
    split_ifs <;> linarith
  congr x σ τ hx h := by rw [HeatBath.prob, HeatBath.prob, hx, U.congr x σ τ h]

/-- The generator of the heat-bath dynamics is the sum over the sites of the update minus the
identity. -/
theorem SpinFlip.generator_ofHeatBath {G : SimpleGraph V} (U : HeatBath G) (f : (V → Bool) → ℝ)
    (σ : V → Bool) :
    (SpinFlip.ofHeatBath U).generator f σ = ∑ x, (U.update x f σ - f σ) := by
  rw [SpinFlip.generator_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h : Function.update σ x (σ x) = σ := Function.update_eq_self x σ
  cases hx : σ x <;> rw [hx] at h <;>
    simp [SpinFlip.ofHeatBath, HeatBath.prob, HeatBath.update, flipAt, hx, h] <;> ring

/-! ## The variance of an average -/

section Variance

variable {Ω : Type*} [Fintype Ω]

private theorem mean_mono {p : Ω → ℝ} (hp : IsLaw p) {X Y : Ω → ℝ} (h : ∀ x, X x ≤ Y x) :
    mean p X ≤ mean p Y :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (hp.nonneg x)

private theorem mean_sq_le_one {p : Ω → ℝ} (hp : IsLaw p) {X : Ω → ℝ} (hX : ∀ x, |X x| ≤ 1) :
    mean p (fun x ↦ X x ^ 2) ≤ 1 := by
  refine (mean_mono hp fun x ↦ (sq_le_one_iff_abs_le_one _).mpr (hX x)).trans (le_of_eq ?_)
  simp [mean, hp.sum_eq_one]

private theorem variance_nonneg {p : Ω → ℝ} (hp : IsLaw p) (X : Ω → ℝ) : 0 ≤ variance p X := by
  have h : 0 ≤ ∑ x, p x * (X x - mean p X) ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) (sq_nonneg _)
  have h1 (x) : p x * (X x - mean p X) ^ 2 =
      p x * X x ^ 2 - 2 * mean p X * (p x * X x) + mean p X ^ 2 * p x := by ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hp.sum_eq_one] at h
  change 0 ≤ mean p (fun x ↦ X x ^ 2) - 2 * mean p X * mean p X + mean p X ^ 2 * 1 at h
  rw [variance]
  linarith

private theorem covariance_le_one {p : Ω → ℝ} (hp : IsLaw p) {X Y : Ω → ℝ} (hX : ∀ x, |X x| ≤ 1)
    (hY : ∀ x, |Y x| ≤ 1) : mean p (fun x ↦ X x * Y x) - mean p X * mean p Y ≤ 1 := by
  have h := variance_nonneg hp fun x ↦ X x - Y x
  have h1 : mean p (fun x ↦ (X x - Y x) ^ 2) = mean p (fun x ↦ X x ^ 2) +
      mean p (fun x ↦ Y x ^ 2) - 2 * mean p (fun x ↦ X x * Y x) := by
    simp only [mean, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have h2 : mean p (fun x ↦ X x - Y x) = mean p X - mean p Y := by
    simp only [mean, mul_sub, Finset.sum_sub_distrib]
  rw [variance, h1, h2] at h
  nlinarith [mean_sq_le_one hp hX, mean_sq_le_one hp hY, sq_nonneg (mean p X),
    sq_nonneg (mean p Y)]

variable {W : Type*} [Fintype W]

/-- **Variance of an average with decaying covariances.** Let `f v` be variables with values in
`[-1, 1]`, and let `R v` be a set of at most `N` partners of `v` such that the covariance of `f v`
and `f u` is at most `δ` whenever `u` is not in `R v`. Then the average of the `n ≥ 1` variables has
variance at most `N / n + δ`. -/
theorem variance_average_le_add [Nonempty W] {p : Ω → ℝ} (hp : IsLaw p) {f : W → Ω → ℝ}
    (hf : ∀ v x, |f v x| ≤ 1) (R : W → Finset W) {N : ℕ} (hR : ∀ v, (R v).card ≤ N) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (h : ∀ v u, u ∉ R v → mean p (fun x ↦ f v x * f u x) - mean p (f v) * mean p (f u) ≤ δ) :
    variance p (average f) ≤ N / Fintype.card W + δ := by
  classical
  have hn : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : mean p (average f) = (∑ v, mean p (f v)) / Fintype.card W := by
    simp only [mean, average, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
  have h2 : mean p (fun x ↦ average f x ^ 2) =
      (∑ v, ∑ u, mean p (fun x ↦ f v x * f u x)) / (Fintype.card W : ℝ) ^ 2 := by
    simp only [mean, average, div_pow, mul_div_assoc', ← Finset.sum_div]
    congr 1
    have h (x) : p x * (∑ v, f v x) ^ 2 = ∑ v, ∑ u, p x * (f v x * f u x) := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.mul_sum _ _ _
    simp only [h]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
  have h3 : variance p (average f) = (∑ v, ∑ u, (mean p (fun x ↦ f v x * f u x)
      - mean p (f v) * mean p (f u))) / (Fintype.card W : ℝ) ^ 2 := by
    rw [variance, h1, h2, div_pow, sq (∑ v, mean p (f v)), Finset.sum_mul_sum, ← sub_div]
    simp only [Finset.sum_sub_distrib]
  have h4 (v : W) : ∑ u, (mean p (fun x ↦ f v x * f u x) - mean p (f v) * mean p (f u)) ≤
      N + Fintype.card W * δ := by
    calc ∑ u, (mean p (fun x ↦ f v x * f u x) - mean p (f v) * mean p (f u))
        ≤ ∑ u, ((if u ∈ R v then (1 : ℝ) else 0) + δ) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          split_ifs with hu
          · exact (covariance_le_one hp (hf v) (hf u)).trans (by linarith)
          · rw [zero_add]; exact h v u hu
      _ = (R v).card + Fintype.card W * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp
      _ ≤ _ := by
          have := (Nat.cast_le (α := ℝ)).mpr (hR v)
          linarith
  have h5 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ h4 v
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h5
  rw [h3, div_le_iff₀ (by positivity)]
  refine h5.trans (le_of_eq ?_)
  field_simp

/-- **Order against variance.** Let `|X| ≤ 1`, and let `p'` be a law under which `X` has a symmetric
law and `E[X²] ≥ q`. If a law `p` is within total variation distance `δ < q / 2` of `p'` and the
variance of `X` under `p` is at most `v`, then `(q - 2 δ)² ≤ 8 v`. -/
theorem sq_le_eight_mul_variance {p p' X : Ω → ℝ} (hp : IsLaw p) (hp' : IsLaw p')
    (hX : ∀ x, |X x| ≤ 1) (hsymm : ∀ s, prob p' {x | s ≤ X x} = prob p' {x | X x ≤ -s})
    {q v δ : ℝ} (hq : q ≤ mean p' (fun x ↦ X x ^ 2)) (hv : variance p X ≤ v) (hqδ : 2 * δ < q)
    (hδ : (∑ x, |p x - p' x|) / 2 ≤ δ) : (q - 2 * δ) ^ 2 ≤ 8 * v := by
  have hδ0 : 0 ≤ δ :=
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_two).trans hδ
  have hq1 : q ≤ 1 := hq.trans (mean_sq_le_one hp' hX)
  have hv0 : 0 ≤ v := (variance_nonneg hp X).trans hv
  obtain ⟨t, ht⟩ : ∃ t, t = (q - 2 * δ) / 2 := ⟨_, rfl⟩
  have ht0 : 0 < t := by linarith
  have hst : √t ^ 2 = t := Real.sq_sqrt ht0.le
  have hs1 : √t < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have h := (totalVariation_ge hp hp' hX (Real.sqrt_pos.mpr ht0) hs1 (hsymm _) hq hv).trans hδ
  rw [hst] at h
  have h1 : (q - t) / 2 ≤ (q - t) / (2 * (1 - t)) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have h2 : t / 2 ≤ v / (v + t) := by linarith
  rw [le_div_iff₀ (by linarith)] at h2
  have h4 : q - 2 * δ = 2 * t := by linarith
  rw [h4]
  nlinarith [mul_nonneg ht0.le hv0]

end Variance

/-! ## Spin-flip dynamics in a cube -/

section Cube

open IsingOrder (cube Config)
open IsingCircuitDepth
open HeatBathCircuit (boxGraph degree_boxGraph_le)
open IsingCritical (spontMag criticalBeta)
open MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sup distance of two sites as a natural number. -/
private def supDist (x y : ι → ℤ) : ℕ := Finset.univ.sup fun i ↦ (x i - y i).natAbs

omit [DecidableEq ι] in
private theorem supDist_self (x : ι → ℤ) : supDist x x = 0 := by
  simp [supDist]

private theorem supDist_nbr {x y v : ι → ℤ} {p : ι × Bool} (h : IsingPhaseTransition.nbr x p = y) :
    supDist x v ≤ supDist y v + 1 := by
  refine Finset.sup_le fun i _ ↦ ?_
  have h1 : (y i - v i).natAbs ≤ supDist y v :=
    Finset.le_sup (f := fun i ↦ (y i - v i).natAbs) (Finset.mem_univ i)
  have h2 : y i = x i ∨ y i = x i + 1 ∨ y i = x i - 1 := by
    rw [← h, IsingPhaseTransition.nbr, IsingContour.shift_apply]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  omega

/-- At most `(2 k + 1)ᵈ` sites are within sup distance `k` of a site. -/
private theorem card_supDist_le {n : ℕ} (v : cube ι n) (k : ℕ) :
    (Finset.univ.filter fun u : cube ι n ↦ supDist v.1 u.1 ≤ k).card ≤
      (2 * k + 1) ^ Fintype.card ι := by
  have hmap : ∀ u ∈ Finset.univ.filter fun u : cube ι n ↦ supDist v.1 u.1 ≤ k,
      u.1 ∈ Finset.Icc (fun i ↦ v.1 i - k) fun i ↦ v.1 i + k := fun u hu ↦ by
    have h (i : ι) : (v.1 i - u.1 i).natAbs ≤ k :=
      (Finset.le_sup (f := fun i ↦ (v.1 i - u.1 i).natAbs) (Finset.mem_univ i)).trans
        (Finset.mem_filter.mp hu).2
    exact Finset.mem_Icc.mpr ⟨fun i ↦ by have := h i; change v.1 i - k ≤ u.1 i; omega,
      fun i ↦ by have := h i; change u.1 i ≤ v.1 i + k; omega⟩
  refine (Finset.card_le_card_of_injOn _ hmap Subtype.val_injective.injOn).trans_eq ?_
  have h (a : ℤ) : (a + k + 1 - (a - k)).toNat = 2 * k + 1 := by omega
  rw [Pi.card_Icc]
  simp only [Int.card_Icc, h, Finset.prod_const, Finset.card_univ]

/-- **The average spin concentrates at every time.** Start any spin-flip dynamics with rates at most
one in the cube of side `2 n + 1` from a product law. For every `K ≥ 1` and every `k` the variance
of the average spin at time `t ≥ 0` is at most
`(2 k + 1)ᵈ / (2 n + 1)ᵈ + (1 + 4 t) exp (4 d K t) / K ^ (k + 1)`. -/
theorem variance_magnetization_lawAt_le {n : ℕ} (D : SpinFlip (boxGraph ι n)) {p : cube ι n → ℝ}
    (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) {t : ℝ} (ht : 0 ≤ t) {K : ℝ} (hK : 1 ≤ K) (k : ℕ) :
    variance (D.lawAt (productLaw p) t) magnetization ≤
      (2 * k + 1 : ℝ) ^ Fintype.card ι / (2 * n + 1 : ℝ) ^ Fintype.card ι +
        (1 + 4 * t) * Real.exp (4 * Fintype.card ι * K * t) / K ^ (k + 1) := by
  classical
  have hK0 : 0 < K := by linarith
  have hc : 0 < (cube ι n).card := (pow_pos (Nat.succ_pos _) _).trans_eq (card_cube n).symm
  have : Nonempty (cube ι n) := (Finset.card_pos.mp hc).to_subtype
  have h := variance_average_le_add (D.isLaw_lawAt (isLaw_productLaw h0 h1) ht)
    (f := fun (w : cube ι n) x ↦ spin w (x w)) (fun w x ↦ abs_spin_le w (x w))
    (fun v ↦ Finset.univ.filter fun u : cube ι n ↦ supDist v.1 u.1 ≤ k)
    (fun v ↦ card_supDist_le v k)
    (δ := (1 + 4 * t) * Real.exp (4 * Fintype.card ι * K * t) / K ^ (k + 1)) (by positivity)
    fun v u hu ↦ ?_
  · rw [Fintype.card_coe, card_cube] at h
    push_cast at h
    exact h
  · have hlt : k + 1 ≤ supDist v.1 u.1 := by
      by_contra hcon
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩)
    refine (le_abs_self _).trans ((D.abs_cov_lawAt_le (Δ := 2 * Fintype.card ι) degree_boxGraph_le
      hK (ρ := fun x y ↦ supDist x.1 y.1) (fun v ↦ supDist_self v.1)
      (fun x y v ⟨_, hxy⟩ ↦ supDist_nbr hxy) h0 h1 ht v u (abs_spin_le v) (abs_spin_le u)).trans ?_)
    have he : 2 * (((2 * Fintype.card ι : ℕ) : ℝ) * K) * t = 4 * Fintype.card ι * K * t := by
      push_cast; ring
    rw [he]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hK hlt)

variable {μ : Measure (Config ι)} [IsProbabilityMeasure μ] {n : ℕ} {q : ℝ}

/-- **Order against time.** Let `μ` have symmetric order `q` in the cube of side `2 n + 1`. If
spin-flip dynamics with rates at most one, started from a product law, is at time `t ≥ 0` within
total variation distance `δ < q / 2` of the law of `μ` in the cube, then for every `K ≥ 1` and `k`
`(q - 2 δ)² ≤ 8 ((2 k + 1)ᵈ / (2 n + 1)ᵈ + (1 + 4 t) exp (4 d K t) / K ^ (k + 1))`. -/
theorem sq_le_of_dynamics (h : SymmetricOrder μ n q) (D : SpinFlip (boxGraph ι n))
    {p : cube ι n → ℝ} (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) {t : ℝ} (ht : 0 ≤ t) {δ : ℝ}
    (hqδ : 2 * δ < q) (hδ : (∑ ξ, |D.lawAt (productLaw p) t ξ - cubeLaw μ n ξ|) / 2 ≤ δ) {K : ℝ}
    (hK : 1 ≤ K) (k : ℕ) :
    (q - 2 * δ) ^ 2 ≤ 8 * ((2 * k + 1 : ℝ) ^ Fintype.card ι / (2 * n + 1 : ℝ) ^ Fintype.card ι +
      (1 + 4 * t) * Real.exp (4 * Fintype.card ι * K * t) / K ^ (k + 1)) :=
  sq_le_eight_mul_variance (D.isLaw_lawAt (isLaw_productLaw h0 h1) ht) (isLaw_cubeLaw μ n)
    (abs_average_le fun v x ↦ abs_spin_le v (x v))
    (prob_magnetization_symm (cubeLaw_flip h.map_not n))
    (h.le_mean_sq.trans_eq (mean_sq_cubeLaw μ n).symm)
    (variance_magnetization_lawAt_le D h0 h1 ht hK k) hqδ hδ

/-- **Times below a multiple of the side.** Let `d ≥ 1` and `a > 0`. For every cube of side
`L = 2 n + 1` with `n` large, depending on `d` and `a` only, every measure with symmetric order `q`
in the cube, every spin-flip dynamics with rates at most one, every product law as the start and
every time `0 ≤ t < (a² / 16) ^ (1 / d) L / (16 e d)`, the law at time `t` has total variation
distance more than `(q - a) / 2` from the law of the measure in the cube. -/
theorem exists_lt_totalVariation (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] {a : ℝ}
    (ha : 0 < a) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (μ : Measure (Config ι)) [IsProbabilityMeasure μ] (q : ℝ),
      SymmetricOrder μ n q → ∀ (D : SpinFlip (boxGraph ι n)) (p : cube ι n → ℝ),
        (∀ v, 0 ≤ p v) → (∀ v, p v ≤ 1) → ∀ t : ℝ, 0 ≤ t →
          t < (a ^ 2 / 16) ^ (Fintype.card ι : ℝ)⁻¹ * (2 * n + 1) /
            (16 * Real.exp 1 * Fintype.card ι) →
          (q - a) / 2 < (∑ ξ, |D.lawAt (productLaw p) t ξ - cubeLaw μ n ξ|) / 2 := by
  let s : ℝ := (a ^ 2 / 16) ^ (Fintype.card ι : ℝ)⁻¹
  have hs : 0 < s := by positivity
  let y₀ : ℝ := max 1 (8 * (1 / 2 - Real.log (a ^ 2 / 256)))
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (y₀ / s)
  refine ⟨n₀, fun n hn μ _ q hμ D p h0 h1 t ht htlt ↦ ?_⟩
  by_contra! hcon
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  let y : ℝ := s * (2 * n + 1)
  have hy : y₀ ≤ y := by
    rw [div_le_iff₀ hs] at hn₀
    have h2 : (n₀ : ℝ) ≤ n := Nat.cast_le.mpr hn
    have h3 : (n₀ : ℝ) ≤ 2 * n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc y₀ ≤ n₀ * s := hn₀
      _ ≤ (2 * n + 1) * s := mul_le_mul_of_nonneg_right h3 hs.le
      _ = y := mul_comm _ _
  have hy1 : 1 ≤ y := (le_max_left _ _).trans hy
  have hy2 : 8 * (1 / 2 - Real.log (a ^ 2 / 256)) ≤ y := (le_max_right _ _).trans hy
  change t < y / (16 * Real.exp 1 * Fintype.card ι) at htlt
  rw [lt_div_iff₀ (by positivity)] at htlt
  let k : ℕ := ⌊(y - 1) / 2⌋₊
  have hk1 : (k : ℝ) ≤ (y - 1) / 2 := Nat.floor_le (by linarith)
  have hk2 : (y - 1) / 2 < k + 1 := Nat.lt_floor_add_one _
  have h := sq_le_of_dynamics hμ D h0 h1 ht (δ := (q - a) / 2) (by linarith) hcon he1 k
  have hq : (q - 2 * ((q - a) / 2)) ^ 2 = a ^ 2 := by ring
  rw [hq] at h
  have h2 : (2 * k + 1 : ℝ) ^ Fintype.card ι / (2 * n + 1 : ℝ) ^ Fintype.card ι ≤ a ^ 2 / 16 := by
    rw [div_le_iff₀ (by positivity)]
    calc (2 * k + 1 : ℝ) ^ Fintype.card ι ≤ y ^ Fintype.card ι :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = a ^ 2 / 16 * (2 * n + 1 : ℝ) ^ Fintype.card ι := by
          simp only [y, s]
          rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero]
  have h3 : (1 + 4 * t) * Real.exp (4 * Fintype.card ι * Real.exp 1 * t) / Real.exp 1 ^ (k + 1) ≤
      a ^ 2 / 32 := by
    have h4 : 1 + 4 * t ≤ 8 * Real.exp (y / 8) := by
      have h5 : t * 16 ≤ t * (16 * Real.exp 1 * Fintype.card ι) := by
        refine mul_le_mul_of_nonneg_left ?_ ht
        nlinarith [mul_le_mul he1 hd1 zero_le_one (by linarith)]
      linarith [Real.add_one_le_exp (y / 8)]
    have h6 : Real.exp (4 * Fintype.card ι * Real.exp 1 * t) / Real.exp 1 ^ (k + 1) ≤
        Real.exp (1 / 2 - y / 4) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_sub]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      linarith
    have h7 : Real.exp (1 / 2 - y / 8) ≤ a ^ 2 / 256 := by
      rw [← Real.le_log_iff_exp_le (by positivity)]
      linarith
    calc _ = (1 + 4 * t) * (Real.exp (4 * Fintype.card ι * Real.exp 1 * t) /
          Real.exp 1 ^ (k + 1)) := mul_div_assoc _ _ _
      _ ≤ 8 * Real.exp (y / 8) * Real.exp (1 / 2 - y / 4) :=
          mul_le_mul h4 h6 (by positivity) (by positivity)
      _ = 8 * Real.exp (1 / 2 - y / 8) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ a ^ 2 / 32 := by linarith
  have h8 : 0 < a ^ 2 := by positivity
  linarith

/-- **Above the critical value every local dynamics needs a time proportional to the side.** Let
`d ≥ 2` and let `β` be above the critical value, so that the spontaneous magnetisation `m` is
positive. There is `n₀`, which depends on `d` and `β` only, such that for every cube of side
`L = 2 n + 1` with `n ≥ n₀`, every spin-flip dynamics in the cube
with rates at most one that depend on the spin and its neighbours, every product law as the start
and every time `0 ≤ t < (m⁴ / 64) ^ (1 / d) L / (16 e d)`, the law at time `t` has total variation
distance more than `m² / 4` from the law of the symmetric Ising state in the cube, and also from the
mean of the finite-volume laws with plus and with minus spins outside. -/
theorem ising_dynamics_of_criticalBeta_lt {d : ℕ} (hd : 2 ≤ d) {β : ℝ}
    (h : criticalBeta (Fin d) < β) :
    0 < spontMag (Fin d) β ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (D : SpinFlip (boxGraph (Fin d) n))
      (p : cube (Fin d) n → ℝ), (∀ v, 0 ≤ p v) → (∀ v, p v ≤ 1) → ∀ t : ℝ, 0 ≤ t →
        t < (spontMag (Fin d) β ^ 4 / 64) ^ (d : ℝ)⁻¹ * (2 * n + 1) / (16 * Real.exp 1 * d) →
        spontMag (Fin d) β ^ 2 / 4 < (∑ ξ, |D.lawAt (productLaw p) t ξ -
          cubeLaw (IsingPlusState.symState (Fin d) β) n ξ|) / 2 ∧
        spontMag (Fin d) β ^ 2 / 4 < (∑ ξ, |D.lawAt (productLaw p) t ξ -
          cubeLaw (boxSymState (Fin d) β n) n ξ|) / 2 := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  have hβ : 0 ≤ β :=
    le_trans (by positivity) ((IsingCritical.criticalBeta_mem_Icc (ι := Fin d)).1.trans h.le)
  have hm := IsingCritical.spontMag_pos_of_criticalBeta_lt h
  obtain ⟨n₀, hn₀⟩ := exists_lt_totalVariation (Fin d) (a := spontMag (Fin d) β ^ 2 / 2)
    (by positivity)
  refine ⟨hm, n₀, fun n hn D p h0 h1 t ht htlt ↦ ?_⟩
  have ha : (spontMag (Fin d) β ^ 2 / 2) ^ 2 / 16 = spontMag (Fin d) β ^ 4 / 64 := by ring
  have hq : (spontMag (Fin d) β ^ 2 - spontMag (Fin d) β ^ 2 / 2) / 2 =
      spontMag (Fin d) β ^ 2 / 4 := by ring
  have key (μ : Measure (Config (Fin d))) [IsProbabilityMeasure μ]
      (hμ : SymmetricOrder μ n (spontMag (Fin d) β ^ 2)) : spontMag (Fin d) β ^ 2 / 4 <
        (∑ ξ, |D.lawAt (productLaw p) t ξ - cubeLaw μ n ξ|) / 2 := by
    have h2 := hn₀ n hn μ _ hμ D p h0 h1 t ht
    rw [ha, Fintype.card_fin, hq] at h2
    exact h2 htlt
  exact ⟨key _ (symmetricOrder_symState hβ n), key _ (symmetricOrder_boxSymState hβ n)⟩

/-- The hypotheses of `ising_dynamics_of_criticalBeta_lt` hold for instance in dimension two at
`β = 1`, with heat-bath dynamics for plus spins outside the square and independent unbiased spins at
the start. The bound on the time is positive there. -/
example : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 ≤ t → t < T →
    spontMag (Fin 2) 1 ^ 2 / 4 < (∑ ξ, |(SpinFlip.ofHeatBath
      (HeatBathCircuit.isingHeatBath 1 n fun _ ↦ true)).lawAt (productLaw fun _ ↦ 1 / 2) t ξ -
        cubeLaw (IsingPlusState.symState (Fin 2) 1) n ξ|) / 2 := by
  have hc : criticalBeta (Fin 2) < 1 :=
    (IsingCritical.criticalBeta_mem_Icc (ι := Fin 2)).2.trans_lt (by norm_num)
  obtain ⟨hm, n₀, h⟩ := ising_dynamics_of_criticalBeta_lt le_rfl hc
  refine ⟨n₀, fun n hn ↦ ⟨_, ?_, fun t ht htlt ↦ (h n hn _ (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) t ht htlt).1⟩⟩
  positivity

end Cube

end SKEFTHawking.QuantumNetwork.LocalDynamicsTime
