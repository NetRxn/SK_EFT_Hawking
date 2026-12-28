import SKEFTHawking.LinearizedEFE

/-!
# The field of a static source and the post-Newtonian parameter γ

The linearized field equation in de Donder gauge has one coupling `G` for every component of the
metric. For static dust it is solved here exactly at each wave number.

## Main results

* `solvesStatic_iff`: the solution is `h_μν = (8πGρ/k²) δ_μν`.
* `gamma_eq_one`, `gamma_eq_one_emergent`: the ratio of the spatial to the temporal potential, which
  is the post-Newtonian parameter `γ`, is 1 for every nonzero `G`. For the emergent constant it is 1
  for every nonzero `α_ADW`.
* `static_field_eq_of_mul_eq`: the field depends on `G` and `ρ` only through `Gρ`. Orbits determine
  that product. Rescaling `G` with `Gρ` fixed therefore changes no component of the field.

`α_ADW` therefore does not appear in light deflection at this order once the mass is measured by
orbits. The result is about the linear equation. The parameter `β` needs the second order.
-/

@[expose] public section

namespace SKEFTHawking.StaticSource

open Real SKEFTHawking.LinearizedEFE

/-- Stress tensor of static dust of density `ρ`: only the `00` component is nonzero. -/
noncomputable def dust (ρ : ℝ) (μ ν : Fin 4) : ℝ := if μ = 0 ∧ ν = 0 then ρ else 0

/-- The perturbation `h` solves the linearized field equation `G^(1)_μν = 8πG T_μν` in de Donder
gauge at wave number squared `k_sq`, with static dust of density `ρ` as the source. For a static
field `k_sq` is the square of the spatial wave vector. The gauge condition is not part of the predicate:
uniqueness below is for the gauge-fixed equation, whose solution satisfies `k^μ h̄_μν = 0` because only
`h̄₀₀` is nonzero and a static field has `k₀ = 0`. -/
def SolvesStatic (G k_sq ρ : ℝ) (h : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∀ μ ν, linEinsteinDeDonder k_sq (trace_reverse h) μ ν = 8 * π * G * dust ρ μ ν

/-- **The static solution.** At `k² ≠ 0` the field equation has exactly one solution,
`h_μν = (8πGρ/k²) δ_μν`. -/
theorem solvesStatic_iff {G k_sq ρ : ℝ} (hk : k_sq ≠ 0) {h : Fin 4 → Fin 4 → ℝ} :
    SolvesStatic G k_sq ρ h ↔
      ∀ μ ν, h μ ν = if μ = ν then 8 * π * G * ρ / k_sq else 0 := by
  constructor
  · intro H μ ν
    have e : ∀ μ ν, trace_reverse h μ ν = 16 * π * G / k_sq * dust ρ μ ν := by
      intro μ ν
      have := H μ ν
      unfold linEinsteinDeDonder at this
      field_simp
      linarith
    have := trace_reverse_involutive h μ ν
    rw [← this]
    have e' : trace_reverse h = fun μ ν => 16 * π * G / k_sq * dust ρ μ ν := by
      ext μ ν; exact e μ ν
    rw [e']
    unfold trace_reverse
    rw [trace_h_eq]
    fin_cases μ <;> fin_cases ν <;> simp [dust, η] <;> ring
  · intro H μ ν
    have e : h = fun μ ν => if μ = ν then 8 * π * G * ρ / k_sq else 0 := by
      ext μ ν; exact H μ ν
    rw [e]
    unfold linEinsteinDeDonder trace_reverse
    rw [trace_h_eq]
    fin_cases μ <;> fin_cases ν <;> simp [dust, η] <;> field_simp <;> ring_nf <;> simp

/-- **`γ = 1` for every coupling.** The spatial and temporal potentials of a static source are
equal. -/
theorem gamma_eq_one {G k_sq ρ : ℝ} (hG : G ≠ 0) (hk : k_sq ≠ 0) (hρ : ρ ≠ 0)
    {h : Fin 4 → Fin 4 → ℝ} (H : SolvesStatic G k_sq ρ h) (i : Fin 3) :
    h i.succ i.succ / h 0 0 = 1 := by
  rw [solvesStatic_iff hk] at H
  rw [H, H]
  have := pi_ne_zero
  simp only [ite_true]
  exact div_self (by positivity)

/-- `γ = 1` for the emergent Newton constant at every nonzero `α_ADW`. -/
theorem gamma_eq_one_emergent {Λ N_f α k_sq ρ : ℝ} (hΛ : 0 < Λ) (hN : 0 < N_f) (hα : α ≠ 0)
    (hk : k_sq ≠ 0) (hρ : ρ ≠ 0) {h : Fin 4 → Fin 4 → ℝ}
    (H : SolvesStatic (G_N_emerg Λ N_f α) k_sq ρ h) (i : Fin 3) :
    h i.succ i.succ / h 0 0 = 1 :=
  gamma_eq_one (fun h0 => hα ((G_N_emerg_zero_iff hΛ hN).1 h0)) hk hρ H i

/-- The static field depends on `G` and `ρ` only through the product `Gρ`. -/
theorem static_field_eq_of_mul_eq {G G' k_sq ρ ρ' : ℝ} (hk : k_sq ≠ 0) (hGM : G * ρ = G' * ρ')
    {h h' : Fin 4 → Fin 4 → ℝ} (H : SolvesStatic G k_sq ρ h) (H' : SolvesStatic G' k_sq ρ' h') :
    h = h' := by
  rw [solvesStatic_iff hk] at H H'
  ext μ ν
  rw [H, H', mul_assoc _ G, hGM, ← mul_assoc]

end SKEFTHawking.StaticSource

end
