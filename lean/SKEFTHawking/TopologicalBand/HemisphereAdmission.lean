import SKEFTHawking.BlochBundle

/-!
# Directional hemisphere admission for two-band fields

A positive rational cell margin gives a common real lower bound on the pairing of the cell's
axis with the field, its vertex interpolant, and their straight homotopy on each triangle.
The margin uses the Haldane weights `(1, 1, 6)` from issue #219. The directed center and
derivative enclosures and the real Taylor remainder are explicit certificate inputs. Applying
the check to the Haldane field requires certificates for those model-specific bounds.
-/

namespace SKEFTHawking.TopologicalBand

open Matrix SKEFTHawking.Topological

/-- A rational outer half-width and directed bounds for the center value and the two
absolute directional partial derivatives. -/
structure DirectionalBounds where
  radius : ℚ
  centerLower : ℚ
  dxUpper : ℚ
  dyUpper : ℚ

/-- Rational counterpart of the fixed axis used over one closed cell. -/
def realAxis (u : Fin 3 → ℚ) : Fin 3 → ℝ := fun i => (u i : ℝ)

/-- The exact rational lower margin with the quadratic Haldane weights. -/
def DirectionalBounds.margin (b : DirectionalBounds) (u : Fin 3 → ℚ) : ℚ :=
  b.centerLower - b.radius * (b.dxUpper + b.dyUpper) -
    b.radius ^ 2 * (|u 0| + |u 1| + 6 * |u 2|)

/-- The arithmetic admission test, including the domain of the rational radius. -/
def DirectionalBounds.accepts (b : DirectionalBounds) (u : Fin 3 → ℚ) : Bool :=
  decide (0 ≤ b.radius ∧ 0 < b.margin u)

/-- A closed square centered at `c` with half-width `r`. -/
def hemisphereCell (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (c.1 - r) (c.1 + r) ×ˢ Set.Icc (c.2 - r) (c.2 + r)

/-- Analytic obligations for the directional arithmetic test. The slopes refer to the
actual projected field at the center. The last field is a one-sided Taylor estimate
over the entire closed square. -/
structure DirectionalCertificate (b : DirectionalBounds) (u : Fin 3 → ℚ)
    (d : ℝ × ℝ → Fin 3 → ℝ) (c : ℝ × ℝ) (dx dy : ℝ) : Prop where
  hasDerivX : HasDerivAt (fun x => realAxis u ⬝ᵥ d (x, c.2)) dx c.1
  hasDerivY : HasDerivAt (fun y => realAxis u ⬝ᵥ d (c.1, y)) dy c.2
  centerBound : (b.centerLower : ℝ) ≤ realAxis u ⬝ᵥ d c
  dxBound : |dx| ≤ (b.dxUpper : ℝ)
  dyBound : |dy| ≤ (b.dyUpper : ℝ)
  remainder : ∀ p ∈ hemisphereCell c (b.radius : ℝ),
    -((b.radius : ℝ) ^ 2 * (|realAxis u 0| + |realAxis u 1| + 6 * |realAxis u 2|)) ≤
      (realAxis u ⬝ᵥ d p) - (realAxis u ⬝ᵥ d c) -
        (p.1 - c.1) * dx - (p.2 - c.2) * dy

private theorem neg_mul_le_of_abs_le {δ slope r upper : ℝ}
    (hr : 0 ≤ r) (hδ : |δ| ≤ r) (hslope : |slope| ≤ upper) :
    -(r * upper) ≤ δ * slope := by
  apply neg_le_of_abs_le
  rw [abs_mul]
  exact mul_le_mul hδ hslope (abs_nonneg _) hr

/-- The rational margin bounds the real directional projection of every point in the cell. -/
theorem cellMargin_le_direction {b : DirectionalBounds} {u : Fin 3 → ℚ}
    {d : ℝ × ℝ → Fin 3 → ℝ} {c p : ℝ × ℝ} {dx dy : ℝ}
    (h : DirectionalCertificate b u d c dx dy)
    (hp : p ∈ hemisphereCell c (b.radius : ℝ)) :
    (b.margin u : ℝ) ≤ realAxis u ⬝ᵥ d p := by
  have hrem := h.remainder p hp
  obtain ⟨⟨hxlo, hxhi⟩, ⟨hylo, hyhi⟩⟩ := hp
  have hx : |p.1 - c.1| ≤ (b.radius : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy : |p.2 - c.2| ≤ (b.radius : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hr := (abs_nonneg _).trans hx
  have hdx := neg_mul_le_of_abs_le hr hx h.dxBound
  have hdy := neg_mul_le_of_abs_le hr hy h.dyBound
  unfold DirectionalBounds.margin
  push_cast
  change (b.centerLower : ℝ) - (b.radius : ℝ) * ((b.dxUpper : ℝ) + (b.dyUpper : ℝ)) -
      (b.radius : ℝ) ^ 2 * (|realAxis u 0| + |realAxis u 1| + 6 * |realAxis u 2|) ≤ _
  linarith only [h.centerBound, hdx, hdy, hrem]

theorem DirectionalBounds.margin_pos {b : DirectionalBounds} {u : Fin 3 → ℚ}
    (ha : b.accepts u = true) : 0 < (b.margin u : ℝ) := by
  have h : 0 ≤ b.radius ∧ 0 < b.margin u := of_decide_eq_true ha
  exact_mod_cast h.2

/-- An accepted certificate places the actual field in the strict positive half-space. -/
theorem cellDirection_pos {b : DirectionalBounds} {u : Fin 3 → ℚ}
    {d : ℝ × ℝ → Fin 3 → ℝ} {c p : ℝ × ℝ} {dx dy : ℝ}
    (ha : b.accepts u = true) (h : DirectionalCertificate b u d c dx dy)
    (hp : p ∈ hemisphereCell c (b.radius : ℝ)) :
    0 < realAxis u ⬝ᵥ d p :=
  (DirectionalBounds.margin_pos ha).trans_le (cellMargin_le_direction h hp)

/-- Barycentric interpolation of three vertices, either in momentum space or in
the real three-component field. -/
noncomputable def triangleAffine {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin 3 → E) (w : Fin 3 → ℝ) : E :=
  ∑ i, w i • v i

/-- The entire barycentric triangle lies in the closed cell whenever its vertices do. -/
theorem triangleAffine_mem_cell {c : ℝ × ℝ} {r : ℝ} {v : Fin 3 → ℝ × ℝ} {w : Fin 3 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hv : ∀ i, v i ∈ hemisphereCell c r) : triangleAffine v w ∈ hemisphereCell c r := by
  have hconvex : Convex ℝ (hemisphereCell c r) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  exact hconvex.sum_mem (fun i _ => hw i) hsum (fun i _ => hv i)

/-- Barycentric interpolation preserves a common lower bound on a fixed projection. -/
theorem le_direction_triangleAffine {u : Fin 3 → ℝ} {L : ℝ}
    {v : Fin 3 → Fin 3 → ℝ} {w : Fin 3 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hv : ∀ i, L ≤ u ⬝ᵥ v i) : L ≤ u ⬝ᵥ triangleAffine v w := by
  unfold triangleAffine
  rw [dotProduct_sum, ← one_mul L, ← hsum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hv i) (hw i)

/-- At time zero use the actual field at the barycentric point. At time one use
the affine interpolant of the sampled field. -/
noncomputable def triangleHomotopy (d : ℝ × ℝ → Fin 3 → ℝ) (v : Fin 3 → ℝ × ℝ)
    (w : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  (1 - t) • d (triangleAffine v w) + t • triangleAffine (fun i => d (v i)) w

@[simp] theorem triangleHomotopy_zero (d : ℝ × ℝ → Fin 3 → ℝ) (v : Fin 3 → ℝ × ℝ)
    (w : Fin 3 → ℝ) : triangleHomotopy d v w 0 = d (triangleAffine v w) := by
  simp [triangleHomotopy]

@[simp] theorem triangleHomotopy_one (d : ℝ × ℝ → Fin 3 → ℝ) (v : Fin 3 → ℝ × ℝ)
    (w : Fin 3 → ℝ) : triangleHomotopy d v w 1 = triangleAffine (fun i => d (v i)) w := by
  simp [triangleHomotopy]

/-- The cell margin bounds the whole straight homotopy, including both endpoints. -/
theorem cellMargin_le_triangleHomotopy {b : DirectionalBounds} {u : Fin 3 → ℚ}
    {d : ℝ × ℝ → Fin 3 → ℝ} {c : ℝ × ℝ} {dx dy t : ℝ}
    {v : Fin 3 → ℝ × ℝ} {w : Fin 3 → ℝ}
    (h : DirectionalCertificate b u d c dx dy) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hv : ∀ i, v i ∈ hemisphereCell c (b.radius : ℝ))
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (b.margin u : ℝ) ≤ realAxis u ⬝ᵥ triangleHomotopy d v w t := by
  have hd := cellMargin_le_direction h (triangleAffine_mem_cell hw hsum hv)
  have ha := le_direction_triangleAffine hw hsum fun i => cellMargin_le_direction h (hv i)
  have hleft := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ht.2)
  have hright := mul_le_mul_of_nonneg_left ha ht.1
  simp only [triangleHomotopy, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith only [hleft, hright]

/-- An admitted homotopy preserves the strict hemisphere condition. -/
theorem triangleHomotopy_direction_pos {b : DirectionalBounds} {u : Fin 3 → ℚ}
    {d : ℝ × ℝ → Fin 3 → ℝ} {c : ℝ × ℝ} {dx dy t : ℝ}
    {v : Fin 3 → ℝ × ℝ} {w : Fin 3 → ℝ}
    (ha : b.accepts u = true) (h : DirectionalCertificate b u d c dx dy) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hv : ∀ i, v i ∈ hemisphereCell c (b.radius : ℝ))
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < realAxis u ⬝ᵥ triangleHomotopy d v w t :=
  (DirectionalBounds.margin_pos ha).trans_le (cellMargin_le_triangleHomotopy h hw hsum hv ht)

/-- The straight homotopy of an admitted triangle avoids the zero field. -/
theorem triangleHomotopy_ne_zero {b : DirectionalBounds} {u : Fin 3 → ℚ}
    {d : ℝ × ℝ → Fin 3 → ℝ} {c : ℝ × ℝ} {dx dy t : ℝ}
    {v : Fin 3 → ℝ × ℝ} {w : Fin 3 → ℝ}
    (ha : b.accepts u = true) (h : DirectionalCertificate b u d c dx dy) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hv : ∀ i, v i ∈ hemisphereCell c (b.radius : ℝ))
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    triangleHomotopy d v w t ≠ 0 := by
  intro hz
  have hp := triangleHomotopy_direction_pos ha h hw hsum hv ht
  simp [hz] at hp

/-- The two bands of an admitted triangle remain gapped over the straight homotopy. -/
theorem triangleHomotopy_gap_pos {b : DirectionalBounds} {u : Fin 3 → ℚ}
    {d : ℝ × ℝ → Fin 3 → ℝ} {c : ℝ × ℝ} {dx dy t : ℝ}
    {v : Fin 3 → ℝ × ℝ} {w : Fin 3 → ℝ}
    (ha : b.accepts u = true) (h : DirectionalCertificate b u d c dx dy) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hv : ∀ i, v i ∈ hemisphereCell c (b.radius : ℝ))
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < Real.sqrt (dNormSq (triangleHomotopy d v w t)) :=
  blochPauli_gap_pos _ (triangleHomotopy_ne_zero ha h hw hsum hv ht)

/-- For a continuous field, the triangle homotopy varies continuously in time and
barycentric coordinates. -/
theorem continuous_triangleHomotopy {d : ℝ × ℝ → Fin 3 → ℝ} (hd : Continuous d)
    (v : Fin 3 → ℝ × ℝ) :
    Continuous (fun q : ℝ × (Fin 3 → ℝ) => triangleHomotopy d v q.2 q.1) := by
  have hpoint : Continuous (fun w => triangleAffine v w) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hfield : Continuous (fun w => triangleAffine (fun i => d (v i)) w) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  exact ((continuous_const.sub continuous_fst).smul (hd.comp (hpoint.comp continuous_snd))).add
    (continuous_fst.smul (hfield.comp continuous_snd))

section Controls

private def controlAxis : Fin 3 → ℚ := ![1, 0, 0]

@[simp] private theorem controlAxis_zero : controlAxis 0 = 1 := rfl
@[simp] private theorem controlAxis_one : controlAxis 1 = 0 := rfl
@[simp] private theorem controlAxis_two : controlAxis 2 = 0 := rfl

private noncomputable def controlField (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![2 + p.1 - 2 * p.2 - p.1 ^ 2, p.1, p.2]

private def controlBounds (r : ℚ) : DirectionalBounds := ⟨r, 2, 1, 2⟩

private theorem controlDirection (p : ℝ × ℝ) :
    realAxis controlAxis ⬝ᵥ controlField p = 2 + p.1 - 2 * p.2 - p.1 ^ 2 := by
  norm_num [dotProduct, Fin.sum_univ_three, realAxis, controlField]

private theorem controlDerivX :
    HasDerivAt (fun x => realAxis controlAxis ⬝ᵥ controlField (x, 0)) 1 0 := by
  simp only [controlDirection, mul_zero, sub_zero]
  change HasDerivAt ((fun _ : ℝ => 2) + id - id ^ 2) 1 0
  simpa using
    (((hasDerivAt_const (0 : ℝ) (2 : ℝ)).add (hasDerivAt_id 0)).sub
      ((hasDerivAt_id (0 : ℝ)).pow 2))

private theorem controlCertificate (r : ℚ) :
    DirectionalCertificate (controlBounds r) controlAxis controlField (0, 0) 1 (-2) := by
  refine ⟨controlDerivX, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [controlDirection, add_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
    change HasDerivAt ((fun _ : ℝ => (2 : ℝ)) - fun y : ℝ => 2 * y) (-2 : ℝ) 0
    simpa using
      (hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).const_mul 2)
  · norm_num [controlBounds, controlDirection]
  · norm_num [controlBounds]
  · norm_num [controlBounds]
  · intro p hp
    have hx : |p.1| ≤ (r : ℝ) := by
      simpa [hemisphereCell, controlBounds, abs_le, Set.mem_prod, Set.mem_Icc] using hp.1
    have hsq : p.1 ^ 2 ≤ (r : ℝ) ^ 2 := by
      rw [← sq_abs p.1]
      exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hx)).mpr hx
    simp only [controlDirection, sub_zero]
    norm_num [controlBounds, realAxis]
    linarith only [hsq]

-- Both derivative terms and the quadratic term are active. The corner attains the margin.
example : (controlBounds (1 / 4)).accepts controlAxis = true := by
  norm_num [DirectionalBounds.accepts, DirectionalBounds.margin, controlBounds]

example : (19 : ℝ) / 16 ≤ realAxis controlAxis ⬝ᵥ controlField (-1 / 4, 1 / 4) := by
  have hp : ((-1 / 4, 1 / 4) : ℝ × ℝ) ∈
      hemisphereCell (0, 0) ((controlBounds (1 / 4)).radius : ℝ) := by
    norm_num [hemisphereCell, Set.mem_prod, Set.mem_Icc, controlBounds]
  have hm : (((controlBounds (1 / 4)).margin controlAxis : ℚ) : ℝ) = 19 / 16 := by
    norm_num [DirectionalBounds.margin, controlBounds]
  rw [← hm]
  exact cellMargin_le_direction (controlCertificate (1 / 4)) hp

example : realAxis controlAxis ⬝ᵥ controlField (-1 / 4, 1 / 4) = (19 : ℝ) / 16 := by
  norm_num [controlDirection]

-- The same certified data on a larger square fail, with a negative corner value.
example : (controlBounds 1).accepts controlAxis = false := by
  norm_num [DirectionalBounds.accepts, DirectionalBounds.margin, controlBounds]

example : realAxis controlAxis ⬝ᵥ controlField (-1, 1) = -2 := by
  norm_num [controlDirection]

-- The margin arithmetic alone would accept these underreported slopes.
example : (DirectionalBounds.mk 1 2 0 0).accepts controlAxis = true := by
  norm_num [DirectionalBounds.accepts, DirectionalBounds.margin, controlBounds]

example (dx dy : ℝ) :
    ¬ DirectionalCertificate ⟨1, 2, 0, 0⟩ controlAxis controlField (0, 0) dx dy := by
  intro h
  have hdx : dx = 1 := h.hasDerivX.unique controlDerivX
  have hbound := h.dxBound
  norm_num [hdx] at hbound

-- Strict admission excludes an exact zero margin.
example : (DirectionalBounds.mk 1 4 1 2).accepts controlAxis = false := by
  norm_num [DirectionalBounds.accepts, DirectionalBounds.margin, controlBounds]

-- The coefficient 6 on the third component is load-bearing for this refusal.
example : (DirectionalBounds.mk (1 / 2) (5 / 4) 0 0).accepts
    (fun i => if i = (2 : Fin 3) then 1 else 0) = false := by
  have h0 : (0 : Fin 3) ≠ 2 := by decide
  have h1 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [DirectionalBounds.accepts, DirectionalBounds.margin, h0, h1]

private noncomputable def controlVertices : Fin 3 → ℝ × ℝ
  | 0 => (-1 / 4, 0)
  | 1 => (1 / 4, 0)
  | 2 => (0, 1 / 4)

private noncomputable def edgeMidpoint : Fin 3 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 2
  | 2 => 0

-- At the midpoint of an edge, the nonlinear field differs from its affine sample.
example :
    realAxis controlAxis ⬝ᵥ triangleHomotopy controlField controlVertices edgeMidpoint 0 = 2 := by
  rw [triangleHomotopy_zero, controlDirection]
  norm_num [triangleAffine, Fin.sum_univ_three, edgeMidpoint, controlVertices,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

example :
    realAxis controlAxis ⬝ᵥ triangleHomotopy controlField controlVertices edgeMidpoint 1 =
      31 / 16 := by
  rw [triangleHomotopy_one, triangleAffine, dotProduct_sum]
  simp only [Fin.sum_univ_three, dotProduct_smul, smul_eq_mul, controlDirection]
  norm_num [edgeMidpoint, controlVertices]

end Controls

end SKEFTHawking.TopologicalBand
