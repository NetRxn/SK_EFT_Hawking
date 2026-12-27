import Mathlib
import SKEFTHawking.SMFermionData

/-!
# Baryon number in sphaleron equilibrium

In the symmetric phase the sphalerons, the Yukawa interactions and the gauge interactions are fast.
They fix all chemical potentials up to one number per conserved charge. This file solves the
conditions for `N` generations and `m` Higgs doublets.

* Sphalerons conserve `B − L`: the sum of `B − L` over the left-handed doublets is zero
  (`sum_doublets_bMinusL`). Right-handed neutrinos are not doublets and do not enter.
* `B = (8N + 4m)/(22N + 13m) · (B − L)` (`baryon_eq`). For the Standard Model this is `28/79`
  (`baryon_eq_sm`), and `L = −51/79 · (B − L)` (`lepton_eq_sm`).
* If `B − L = 0` then `B = 0` (`baryon_eq_zero`). At this order equilibrium removes a baryon
  asymmetry that carries no `B − L`. A process that makes `B − L`, such as the decay of heavy Majorana
  neutrinos, leaves a baryon asymmetry if the `B − L` survives until the sphalerons stop.

Assumptions: symmetric phase; all the named reactions in equilibrium; no net hypercharge, isospin or
color; one chemical potential for all Higgs doublets; leading order in the chemical potentials;
massless particles and no corrections from the couplings; no background hypermagnetic field; no light
right-handed neutrinos, which could store lepton number outside equilibrium. The potentials are taken
equal in all generations for simplicity, and `baryon_eq_of_generations` removes this.

In the Standard Model the sphalerons stop below the crossover. There the Higgs field is not zero, and
the fraction lies between `12/37` and `28/79` (`fraction_sm_mem`).
-/

noncomputable section

namespace SKEFTHawking.SphaleronEquilibrium

open SMFermion

/-- `SU(2)` doublets that a sphaleron creates. -/
def isDoublet : SMFermion → Bool
  | .Q_L | .L => true
  | _ => false

/-- **A sphaleron conserves `B − L`.** `components / 2` counts the doublets of each kind. -/
theorem sum_doublets_bMinusL :
    ∑ f ∈ Finset.univ.filter (isDoublet · = true), (components f / 2 : ℚ) * bMinusL f = 0 := by
  have h : Finset.univ.filter (isDoublet · = true) = {Q_L, L} := by decide
  rw [h, Finset.sum_pair (by decide)]
  norm_num [components, bMinusL]

/-- Chemical potentials, equal in all generations: quark doublet `q`, up and down singlets `u`, `d`,
    lepton doublet `l`, charged lepton singlet `e`, Higgs doublet `h`. -/
structure Potentials where
  (q u d l e h : ℝ)

/-- Baryon number in units of `T²/6`: three colors, each quark with baryon number 1/3. -/
def baryon (N : ℝ) (p : Potentials) : ℝ := N * (2 * p.q + p.u + p.d)

/-- Lepton number in units of `T²/6`. -/
def lepton (N : ℝ) (p : Potentials) : ℝ := N * (2 * p.l + p.e)

/-- Hypercharge in units of `T²/6`. A boson counts twice as much as a chiral fermion. -/
def hypercharge (N m : ℝ) (p : Potentials) : ℝ :=
  N * (6 * (1 / 6) * p.q + 3 * (2 / 3) * p.u + 3 * (-1 / 3) * p.d + 2 * (-1 / 2) * p.l - p.e)
    + 2 * m * (2 * (1 / 2) * p.h)

/-- Yukawa interactions and sphalerons are in equilibrium, and the plasma has no hypercharge. -/
structure Equilibrium (N m : ℝ) (p : Potentials) : Prop where
  up : p.u = p.q + p.h
  down : p.d = p.q - p.h
  electron : p.e = p.l - p.h
  sphaleron : 3 * p.q + p.l = 0
  neutral : hypercharge N m p = 0

/-- **Baryon number is a fixed part of `B − L`.** -/
theorem baryon_eq {N m : ℝ} (hN : 0 < N) (hm : 0 ≤ m) {p : Potentials} (h : Equilibrium N m p) :
    baryon N p = (8 * N + 4 * m) / (22 * N + 13 * m) * (baryon N p - lepton N p) := by
  have hl : p.l = -3 * p.q := by linear_combination h.sphaleron
  have hn : N * (8 * p.q + 4 * p.h) + 2 * m * p.h = 0 := by
    have := h.neutral
    rw [hypercharge, h.up, h.down, h.electron, hl] at this
    linear_combination this
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), baryon, lepton, h.up, h.down, h.electron, hl]
  linear_combination -(2 * N) * hn

theorem baryon_eq_sm {p : Potentials} (h : Equilibrium 3 1 p) :
    baryon 3 p = 28 / 79 * (baryon 3 p - lepton 3 p) := by
  have := baryon_eq (by norm_num) (by norm_num) h
  norm_num at this ⊢
  exact this

theorem lepton_eq_sm {p : Potentials} (h : Equilibrium 3 1 p) :
    lepton 3 p = -(51 / 79) * (baryon 3 p - lepton 3 p) := by
  linear_combination baryon_eq_sm h

/-- **Without `B − L` there is no baryon number.** -/
theorem baryon_eq_zero {N m : ℝ} (hN : 0 < N) (hm : 0 ≤ m) {p : Potentials}
    (h : Equilibrium N m p) (h0 : baryon N p - lepton N p = 0) : baryon N p = 0 := by
  rw [baryon_eq hN hm h, h0, mul_zero]

/-- Equilibria with any given `B − L` exist, so the relations are not empty. -/
theorem exists_equilibrium (x : ℝ) :
    ∃ p, Equilibrium 3 1 p ∧ baryon 3 p - lepton 3 p = x := by
  refine ⟨⟨7 * x / 237, -(5 * x) / 237, 19 * x / 237, -(21 * x) / 237, -(9 * x) / 237,
    -(12 * x) / 237⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [hypercharge, baryon, lepton] <;> ring


/-! ## Coefficients from the field content -/

/-- Chemical potential of each left-handed Weyl field; the right-handed neutrino is absent. -/
def weyl (p : Potentials) : SMFermion → ℝ
  | .Q_L => p.q | .u_R_bar => -p.u | .d_R_bar => -p.d | .L => p.l | .e_R_bar => -p.e | .nu_R_bar => 0

theorem univ_eq : (Finset.univ : Finset SMFermion) = {Q_L, u_R_bar, d_R_bar, L, e_R_bar, nu_R_bar} := by
  decide

/-- The coefficients in `hypercharge` are the charges and multiplicities of `SMFermionData`. -/
theorem hypercharge_eq_sum (N m : ℝ) (p : Potentials) :
    hypercharge N m p = N * ∑ f, (components f : ℝ) * (hyperchargeY f : ℝ) * weyl p f
      + 2 * m * p.h := by
  have : ∑ f, (components f : ℝ) * (hyperchargeY f : ℝ) * weyl p f
      = p.q + 2 * p.u - p.d - p.l - p.e := by
    rw [univ_eq]
    simp [components, hyperchargeY, weyl]
    ring
  rw [this, hypercharge]
  ring

theorem bMinusL_eq_sum (N : ℝ) (p : Potentials) :
    baryon N p - lepton N p = N * ∑ f, (components f : ℝ) * (bMinusL f : ℝ) * weyl p f := by
  have : ∑ f, (components f : ℝ) * (bMinusL f : ℝ) * weyl p f
      = 2 * p.q + p.u + p.d - 2 * p.l - p.e := by
    rw [univ_eq]
    simp [components, bMinusL, weyl]
    ring
  rw [this, baryon, lepton]
  ring

/-- The sphaleron condition: each doublet of a generation enters once. -/
theorem sphaleron_eq_sum (p : Potentials) :
    3 * p.q + p.l = ∑ f ∈ Finset.univ.filter (isDoublet · = true), (components f / 2 : ℝ) * weyl p f := by
  have h : Finset.univ.filter (isDoublet · = true) = {Q_L, L} := by decide
  rw [h, Finset.sum_pair (by decide)]
  norm_num [components, weyl]

/-! ## Different generations -/

/-- **Generations may differ.** The relation needs only the sums over generations. -/
theorem baryon_eq_of_generations {n : ℕ} (hn : 0 < n) {m h : ℝ} (hm : 0 ≤ m) (q u d l e : Fin n → ℝ)
    (hu : ∀ i, u i = q i + h) (hd : ∀ i, d i = q i - h) (he : ∀ i, e i = l i - h)
    (hs : ∑ i, (3 * q i + l i) = 0)
    (hY : ∑ i, (q i + 2 * u i - d i - l i - e i) + 2 * m * h = 0) :
    ∑ i, (2 * q i + u i + d i) = (8 * n + 4 * m) / (22 * n + 13 * m) *
      (∑ i, (2 * q i + u i + d i) - ∑ i, (2 * l i + e i)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [hu, hd, he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at *
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linear_combination (-2 * (n : ℝ)) * hY + (20 * (n : ℝ) + 12 * m) * hs

/-! ## Through the crossover -/

/-- Equilibrium at Higgs field `φ = x T`. `w` is the potential of the third isospin component and
    `h - w/2` that of the neutral Higgs field. The field carries charge density `6x²(h - w/2)`.
    The plasma has no hypercharge and no isospin. -/
structure EquilibriumAt (N m x : ℝ) (p : Potentials) (w : ℝ) : Prop where
  up : p.u = p.q + p.h
  down : p.d = p.q - p.h
  electron : p.e = p.l - p.h
  sphaleron : 3 * p.q + p.l = 0
  neutral : hypercharge N m p + 3 * x ^ 2 * (p.h - w / 2) = 0
  isospin : (2 * N + m + 4) * w - 3 * x ^ 2 * (p.h - w / 2) = 0

/-- The fraction of `B - L` in baryons at `φ = x T`. -/
def fraction (N m x : ℝ) : ℝ :=
  4 * ((2 * N + m) * (2 * (2 * N + m + 4) + 3 * x ^ 2) + 3 * x ^ 2 * (2 * N + m + 4)) /
    ((22 * N + 13 * m) * (2 * (2 * N + m + 4) + 3 * x ^ 2) + 39 * x ^ 2 * (2 * N + m + 4))

theorem baryon_eq_at {N m x : ℝ} (hN : 0 < N) (hm : 0 ≤ m) {p : Potentials} {w : ℝ}
    (h : EquilibriumAt N m x p w) :
    baryon N p = fraction N m x * (baryon N p - lepton N p) := by
  have hl : p.l = -3 * p.q := by linear_combination h.sphaleron
  have h1 := h.neutral
  rw [hypercharge, h.up, h.down, h.electron, hl] at h1
  have h2 := h.isospin
  have hw : (2 * (2 * N + m + 4) + 3 * x ^ 2) * w = 6 * x ^ 2 * p.h := by linear_combination 2 * h2
  have h3 : (8 * N * p.q + (4 * N + 2 * m) * p.h) * (2 * (2 * N + m + 4) + 3 * x ^ 2)
      + 6 * x ^ 2 * (2 * N + m + 4) * p.h = 0 := by
    linear_combination (2 * (2 * N + m + 4) + 3 * x ^ 2) * h1 + 3 * x ^ 2 / 2 * hw
  rw [fraction, div_mul_eq_mul_div, eq_div_iff (by positivity), baryon, lepton, h.up, h.down,
    h.electron, hl]
  linear_combination -(2 * N) * h3

/-- The fraction for the Standard Model in closed form. -/
theorem fraction_sm (x : ℝ) : fraction 3 1 x = 4 * (77 + 27 * x ^ 2) / (869 + 333 * x ^ 2) := by
  rw [fraction, div_eq_div_iff (by positivity) (by positivity)]; ring

/-- The fraction falls when the Higgs field grows. -/
theorem fraction_sm_strictAntiOn : StrictAntiOn (fraction 3 1) (Set.Ici 0) := by
  intro x hx y _ hxy
  have : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx two_ne_zero
  rw [fraction_sm, fraction_sm, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- For a large Higgs field the fraction approaches `12/37`. -/
theorem tendsto_fraction_sm :
    Filter.Tendsto (fraction 3 1) Filter.atTop (nhds (12 / 37 : ℝ)) := by
  have h : fraction 3 1 = fun x : ℝ => 12 / 37 + 968 / 37 / (869 + 333 * x ^ 2) := by
    funext x
    rw [fraction_sm, div_add_div _ _ (by norm_num) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [h]
  have h2 : Filter.Tendsto (fun x : ℝ => 869 + 333 * x ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ _
      ((Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num))
  simpa using (h2.const_div_atTop (968 / 37 : ℝ)).const_add (12 / 37 : ℝ)

/-- **Through the crossover.** For the Standard Model the fraction stays between `12/37` and
    `28/79` for every value of the Higgs field. -/
theorem fraction_sm_mem (x : ℝ) : fraction 3 1 x ∈ Set.Ioc (12 / 37 : ℝ) (28 / 79) := by
  rw [fraction_sm]
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith [sq_nonneg x]
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg x]

/-- Baryon number vanishes exactly when `B - L` does, at every value of the Higgs field. -/
theorem baryon_eq_zero_iff_at {x : ℝ} {p : Potentials} {w : ℝ} (h : EquilibriumAt 3 1 x p w) :
    baryon 3 p = 0 ↔ baryon 3 p - lepton 3 p = 0 := by
  have h1 := baryon_eq_at (by norm_num) (by norm_num) h
  have h2 := (fraction_sm_mem x).1
  constructor
  · intro h0
    rw [h0] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (by linarith) |> fun h => by rw [h0]; exact h
  · intro h0; rw [h1, h0, mul_zero]

/-- Such equilibria exist for every `x` and every `B - L`. -/
theorem exists_equilibriumAt (x y : ℝ) :
    ∃ p w, EquilibriumAt 3 1 x p w ∧ baryon 3 p - lepton 3 p = y := by
  have hD : (869 + 333 * x ^ 2 : ℝ) ≠ 0 := by positivity
  refine ⟨⟨y * (77 + 27 * x ^ 2) / (3 * (869 + 333 * x ^ 2)),
    y * (77 + 27 * x ^ 2) / (3 * (869 + 333 * x ^ 2)) - 4 * y * (22 + 3 * x ^ 2) / (2 * (869 + 333 * x ^ 2)),
    y * (77 + 27 * x ^ 2) / (3 * (869 + 333 * x ^ 2)) + 4 * y * (22 + 3 * x ^ 2) / (2 * (869 + 333 * x ^ 2)),
    -(y * (77 + 27 * x ^ 2) / (869 + 333 * x ^ 2)),
    -(y * (77 + 27 * x ^ 2) / (869 + 333 * x ^ 2)) + 4 * y * (22 + 3 * x ^ 2) / (2 * (869 + 333 * x ^ 2)),
    -(4 * y * (22 + 3 * x ^ 2) / (2 * (869 + 333 * x ^ 2)))⟩,
    -(12 * x ^ 2 * y / (869 + 333 * x ^ 2)), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [hypercharge, baryon, lepton] <;> field_simp <;> ring

/-- `x = 0` gives the symmetric phase. -/
theorem fraction_zero {N m : ℝ} (hN : 0 < N) (hm : 0 ≤ m) :
    fraction N m 0 = (8 * N + 4 * m) / (22 * N + 13 * m) := by
  rw [fraction, div_eq_div_iff (by positivity) (by positivity)]; ring

end SKEFTHawking.SphaleronEquilibrium
