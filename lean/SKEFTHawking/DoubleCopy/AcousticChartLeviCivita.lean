import SKEFTHawking.DoubleCopy.AcousticCartanDerivatives

/-!
# Levi-Civita coefficients of the acoustic chart frame

In the orthonormal acoustic frame, the Koszul coefficients satisfy the
torsion identity for the actual chart bracket and preserve the constant
diagonal metric. Those two identities determine every connection coefficient
at each chart point.
-/

noncomputable section

namespace SKEFTHawking.DoubleCopy.AcousticChartLeviCivita

open AcousticCartanCurvature AcousticChartFrame AcousticCartanDerivatives

/-- Coefficients indexed by output, derivative direction, and input. -/
abbrev FrameConnection := Fin 4 → Fin 4 → Fin 4 → ℝ

/-- Metric compatibility in the orthonormal frame with constant metric. -/
def MetricCompatible (Γ : FrameConnection) : Prop :=
  ∀ k i j, frameSign k * Γ k i j + frameSign j * Γ j i k = 0

/-- Vanishing torsion relative to the specified frame bracket. -/
def TorsionFree (C Γ : FrameConnection) : Prop :=
  ∀ k i j, Γ k i j - Γ k j i = C k i j

private theorem frameSign_mul_self (k : Fin 4) : frameSign k * frameSign k = 1 := by
  by_cases h : k = 0 <;> simp [frameSign, h]

private theorem frameSign_ne_zero (k : Fin 4) : frameSign k ≠ 0 := by
  by_cases h : k = 0 <;> simp [frameSign, h]

private theorem lowerKoszul (C : FrameConnection) (k i j : Fin 4) :
    frameSign k * koszul C k i j =
      (frameSign k * C k i j - frameSign i * C i j k + frameSign j * C j k i) / 2 := by
  unfold koszul
  rw [← mul_div_assoc, ← mul_assoc, frameSign_mul_self, one_mul]

/-- The actual chart bracket is antisymmetric in the two vector inputs. -/
theorem chartCommutator_antisymm (c A B r : ℝ) (k i j : Fin 4) :
    chartCommutator c A B r k j i = -chartCommutator c A B r k i j := by
  unfold chartCommutator
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- The normalized Cartan connection coefficients evaluated on the chart. -/
def chartGamma (c A B r : ℝ) : FrameConnection :=
  gamma (A / c) (B / c) r⁻¹

theorem chartGamma_eq_koszul (c A B r : ℝ) (k i j : Fin 4) (hc : 0 < c) (hr : 0 < r) :
    chartGamma c A B r k i j = koszul (chartCommutator c A B r) k i j := by
  simp only [chartGamma, gamma, koszul, chartCommutator_eq c A B r _ _ _ hc hr]
  ring

/-- The chart-bound Koszul connection has zero torsion for the actual bracket. -/
theorem chartGamma_torsionFree (c A B r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    TorsionFree (chartCommutator c A B r) (chartGamma c A B r) := by
  intro k i j
  simp only [chartGamma_eq_koszul c A B r _ _ _ hc hr]
  let C := chartCommutator c A B r
  have hAnti (k i j : Fin 4) : C k j i = -C k i j := chartCommutator_antisymm c A B r k i j
  have h : frameSign k * (koszul C k i j - koszul C k j i - C k i j) = 0 := by
    rw [mul_sub, mul_sub, lowerKoszul, lowerKoszul,
      hAnti k i j, hAnti j k i, hAnti i j k]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (frameSign_ne_zero k))

/-- The chart-bound Koszul connection preserves the orthonormal-frame metric. -/
theorem chartGamma_metricCompatible (c A B r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    MetricCompatible (chartGamma c A B r) := by
  intro k i j
  simp only [chartGamma_eq_koszul c A B r _ _ _ hc hr, lowerKoszul]
  rw [chartCommutator_antisymm c A B r k i j, chartCommutator_antisymm c A B r j k i,
    chartCommutator_antisymm c A B r i j k]
  ring

private theorem connection_unique (C Γ Γ' : FrameConnection)
    (hT : TorsionFree C Γ) (hT' : TorsionFree C Γ')
    (hM : MetricCompatible Γ) (hM' : MetricCompatible Γ') : Γ = Γ' := by
  let D (k i j : Fin 4) := frameSign k * (Γ k i j - Γ' k i j)
  have hSym (k i j : Fin 4) : D k i j = D k j i := by
    dsimp [D]
    linear_combination frameSign k * (hT k i j - hT' k i j)
  have hSkew (k i j : Fin 4) : D k i j = -D j i k := by
    dsimp [D]
    linear_combination hM k i j - hM' k i j
  funext k i j
  have hCycle : D k i j = -D k i j := calc
    D k i j = D k j i := hSym k i j
    _ = -D i j k := hSkew k j i
    _ = -D i k j := congrArg Neg.neg (hSym i j k)
    _ = D j k i := by rw [hSkew i k j, neg_neg]
    _ = D j i k := hSym j k i
    _ = -D k i j := hSkew j i k
  have hZero : D k i j = 0 := by linear_combination (1 / 2 : ℝ) * hCycle
  exact sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left (frameSign_ne_zero k))

/-- In this chart, every metric-compatible torsion-free coefficient family
equals the normalized Koszul family. -/
theorem chartGamma_unique (c A B r : ℝ) (hc : 0 < c) (hr : 0 < r)
    (Γ : FrameConnection) (hT : TorsionFree (chartCommutator c A B r) Γ)
    (hM : MetricCompatible Γ) : Γ = chartGamma c A B r :=
  connection_unique _ _ _ hT (chartGamma_torsionFree c A B r hc hr)
    hM (chartGamma_metricCompatible c A B r hc hr)

/-- Existence and uniqueness of the Levi-Civita coefficient family in the
acoustic frame at each positive-radius chart point. -/
theorem chartLeviCivita_existsUnique (c A B r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∃! Γ : FrameConnection, TorsionFree (chartCommutator c A B r) Γ ∧ MetricCompatible Γ :=
  ⟨chartGamma c A B r, ⟨chartGamma_torsionFree c A B r hc hr,
    chartGamma_metricCompatible c A B r hc hr⟩,
    fun Γ hΓ => chartGamma_unique c A B r hc hr Γ hΓ.1 hΓ.2⟩

/-- The finite curvature expression uses the unique chart connection
coefficients, their chart derivatives, and the chart brackets. -/
theorem curvature_eq_chartGamma (c A B r : ℝ) (k l i j : Fin 4)
    (hc : 0 < c) (hr : 0 < r) :
    curvature (A / c) (B / c) r⁻¹ k l i j =
      dualFrameMatrix c A B r 1 i * deriv (fun x => chartGamma c A B x k j l) r -
      dualFrameMatrix c A B r 1 j * deriv (fun x => chartGamma c A B x k i l) r +
      ∑ m : Fin 4, (chartGamma c A B r k i m * chartGamma c A B r m j l -
        chartGamma c A B r k j m * chartGamma c A B r m i l -
        chartCommutator c A B r m i j * chartGamma c A B r k m l) :=
  curvature_eq_chart c A B r k l i j hc hr

end SKEFTHawking.DoubleCopy.AcousticChartLeviCivita
