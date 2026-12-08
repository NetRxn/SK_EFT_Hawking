import SKEFTHawking.TopologicalBand.BlochFHS

/-!
# Oriented Bloch projector phases

The positive Pauli projector uses the unit vector `n` of the occupied state. For the lower
band of the Hamiltonian `d · σ` this convention takes `n = -d / ‖d‖`. In the ordered trace
`Tr(P(a) P(b) P(c))` the cross term has sign `a · (b × c)`. For spinor representatives it
is the product of overlaps in the order `a → b → c → a`.

The coordinate phase uses the Van Vleck expression from Physlib's
`QuantumInfo.States.Pure.BlochSphere` at pin `c48433678e8fb6306ebcd48453300c8e16058a62`.
Identification with signed spherical area and the principal-branch bound when adding
the two triangle phases require further geometric results.
-/

open Complex Matrix SKEFTHawking.Topological

namespace SKEFTHawking.TopologicalBand

/-- The positive Pauli projector at a unit Bloch vector. -/
noncomputable def sphereProjector (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2⁻¹ : ℂ) • (1 + blochPauli n)

private theorem blochPauli_smul_real (x : ℝ) (d : Fin 3 → ℝ) :
    blochPauli (x • d) = (x : ℂ) • blochPauli d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochPauli, Pi.smul_apply, smul_eq_mul] <;> ring

/-- The occupied state's Bloch vector for the lower band of a gapped `d · σ` Hamiltonian. -/
noncomputable def occupiedBlochVector (d : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (-(Real.sqrt (dNormSq d))⁻¹) • d

theorem dNormSq_occupiedBlochVector {d : Fin 3 → ℝ} (hd : d ≠ 0) :
    dNormSq (occupiedBlochVector d) = 1 := by
  let r := Real.sqrt (dNormSq d)
  have hr : r ≠ 0 := (blochPauli_gap_pos d hd).ne'
  have hr2 : r ^ 2 = dNormSq d := Real.sq_sqrt (dNormSq_nonneg d)
  change dNormSq ((-r⁻¹) • d) = 1
  simp only [dNormSq, Pi.smul_apply, smul_eq_mul] at hr2 ⊢
  field_simp [hr]
  nlinarith only [hr2]

/-- The projector phase convention agrees with the repository's lower-band spectral
projector on the occupied Bloch vector. -/
theorem sphereProjector_occupiedBlochVector (d : Fin 3 → ℝ) :
    sphereProjector (occupiedBlochVector d) = blochProj d := by
  rw [sphereProjector, occupiedBlochVector, blochPauli_smul_real, blochProj]
  push_cast
  simp [sub_eq_add_neg]

/-- The Van Vleck complex number for an oriented triangle of unit Bloch vectors. -/
noncomputable def vanVleckNumber (a b c : Fin 3 → ℝ) : ℂ :=
  ((1 + a ⬝ᵥ b + b ⬝ᵥ c + c ⬝ᵥ a : ℝ) : ℂ) + ((a ⬝ᵥ b ⨯₃ c : ℝ) : ℂ) * I

private theorem sphereProjector_entries (n : Fin 3 → ℝ) :
    sphereProjector n =
      !![(1 + (n 2 : ℂ)) / 2, ((n 0 : ℂ) - I * (n 1 : ℂ)) / 2;
         ((n 0 : ℂ) + I * (n 1 : ℂ)) / 2, (1 - (n 2 : ℂ)) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sphereProjector, blochPauli, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, smul_eq_mul, div_eq_mul_inv] <;>
    ring

/-- The ordered Pauli projector trace has the real Van Vleck denominator and the
positively oriented scalar triple product in its imaginary part. This polynomial
identity holds for arbitrary coordinate vectors. -/
theorem four_mul_trace_sphereProjector_triangle (a b c : Fin 3 → ℝ) :
    4 * (sphereProjector a * sphereProjector b * sphereProjector c).trace =
      vanVleckNumber a b c := by
  simp only [sphereProjector_entries, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.of_apply, vanVleckNumber, dotProduct, Fin.sum_univ_three, cross_apply,
    Matrix.cons_val_two, Matrix.tail_cons]
  apply Complex.ext <;>
    norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.div_re,
      Complex.div_im, Complex.normSq_apply] <;>
    ring

/-- Reversing the oriented triangle conjugates the Van Vleck number. -/
theorem vanVleckNumber_reverse (a b c : Fin 3 → ℝ) :
    vanVleckNumber a c b = (starRingEnd ℂ) (vanVleckNumber a b c) := by
  unfold vanVleckNumber
  apply Complex.ext <;>
    simp [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Complex.mul_re, Complex.mul_im] <;>
    ring

/-- Reversing the oriented triangle conjugates the projector trace. -/
theorem trace_sphereProjector_triangle_reverse (a b c : Fin 3 → ℝ) :
    (sphereProjector a * sphereProjector c * sphereProjector b).trace =
      (starRingEnd ℂ) (sphereProjector a * sphereProjector b * sphereProjector c).trace := by
  have h := vanVleckNumber_reverse a b c
  rw [← four_mul_trace_sphereProjector_triangle, ← four_mul_trace_sphereProjector_triangle,
    map_mul, map_ofNat] at h
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h

/-- The ordered projector trace gives half the coordinate Van Vleck angle, with
the full-quadrant principal argument. -/
theorem arg_trace_sphereProjector_triangle (a b c : Fin 3 → ℝ) :
    (sphereProjector a * sphereProjector b * sphereProjector c).trace.arg =
      (vanVleckNumber a b c).arg := by
  rw [← four_mul_trace_sphereProjector_triangle, ← Complex.ofReal_ofNat]
  exact (Complex.arg_real_mul _ (by norm_num)).symm

/-- The outer product of a spinor and its Hermitian dual. It is the rank-one
orthogonal projector when the spinor is normalized. -/
noncomputable def spinorProjector {n : ℕ} (u : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vecMulVec u (fun i => (starRingEnd ℂ) (u i))

/-- Every unit Bloch vector has a spinor whose outer product is its Pauli projector.
The south pole is included by choosing the second coordinate vector there. -/
theorem exists_spinorProjector_eq {n : Fin 3 → ℝ} (hn : dNormSq n = 1) :
    ∃ u : Fin 2 → ℂ, spinorProjector u = sphereProjector n := by
  unfold dNormSq at hn
  by_cases hpole : n 2 = -1
  · have hz : n 0 ^ 2 + n 1 ^ 2 = 0 := by nlinarith [hn, hpole]
    have hx : n 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (n 1)])
    have hy : n 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (n 0)])
    refine ⟨![0, 1], ?_⟩
    rw [sphereProjector_entries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [spinorProjector, Matrix.vecMulVec_apply, Matrix.of_apply, hx, hy, hpole]
  · have hsq : |n 2| ^ 2 ≤ 1 ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have habs := (sq_le_sq₀ (abs_nonneg (n 2)) (zero_le_one' ℝ)).mp hsq
    have hh : 0 < (1 + n 2) / 2 := by
      have := lt_of_le_of_ne (abs_le.mp habs).1 (Ne.symm hpole)
      linarith
    let r := Real.sqrt ((1 + n 2) / 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hh
    have hr2 : r ^ 2 = (1 + n 2) / 2 := Real.sq_sqrt hh.le
    have hprod := congrArg (fun x : ℝ => 2 * x * (1 - n 2)) hr2
    have hdiag : (n 0 / (2 * r)) ^ 2 + (n 1 / (2 * r)) ^ 2 = (1 - n 2) / 2 := by
      field_simp [hr.ne']
      nlinarith only [hn, hprod]
    refine ⟨![(r : ℂ), (n 0 / (2 * r) : ℝ) + (n 1 / (2 * r) : ℝ) * I], ?_⟩
    rw [sphereProjector_entries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      norm_num [spinorProjector, Matrix.vecMulVec_apply, Matrix.of_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.div_re, Complex.div_im,
        Complex.normSq_apply] <;>
      first
      | rfl
      | nlinarith only [hr2, hdiag]
      | field_simp [hr.ne'] <;> nlinarith only [hn, hprod]

private theorem spinorOuter_mul {n : ℕ} (u v w x : Fin n → ℂ) :
    Matrix.vecMulVec u (fun i => (starRingEnd ℂ) (v i)) *
      Matrix.vecMulVec w (fun i => (starRingEnd ℂ) (x i)) =
      frameOverlap v w • Matrix.vecMulVec u (fun i => (starRingEnd ℂ) (x i)) := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  rfl

/-- The ordered rank-one triangle trace is the product of forward overlaps. -/
theorem trace_spinorProjector_triangle {n : ℕ} (a b c : Fin n → ℂ) :
    (spinorProjector a * spinorProjector b * spinorProjector c).trace =
      frameOverlap a b * frameOverlap b c * frameOverlap c a := by
  simp only [spinorProjector, spinorOuter_mul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_vecMulVec, smul_eq_mul]
  rw [dotProduct_comm a]
  simp only [frameOverlap, dotProduct]
  ring

/-- The four-projector trace is the product of overlaps oriented along the boundary. -/
theorem trace_spinorProjector_boundary {n : ℕ} (a b c d : Fin n → ℂ) :
    (spinorProjector a * spinorProjector b * spinorProjector c * spinorProjector d).trace =
      frameOverlap a b * frameOverlap b c * frameOverlap c d * frameOverlap d a := by
  simp only [spinorProjector, spinorOuter_mul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_vecMulVec, smul_eq_mul]
  rw [dotProduct_comm a]
  simp only [frameOverlap, dotProduct]
  ring

private theorem frameOverlap_reversed {n : ℕ} (u v : Fin n → ℂ) :
    frameOverlap v u = (starRingEnd ℂ) (frameOverlap u v) := by
  simp [frameOverlap, map_sum, map_mul, mul_comm]

/-- The oriented triangles `a,b,c` and `a,c,d` traverse their shared diagonal in
opposite directions. Their trace product differs from the boundary trace by the
squared modulus of the diagonal overlap. -/
theorem trace_spinorProjector_triangles_mul {n : ℕ} (a b c d : Fin n → ℂ) :
    (spinorProjector a * spinorProjector b * spinorProjector c).trace *
        (spinorProjector a * spinorProjector c * spinorProjector d).trace =
      (Complex.normSq (frameOverlap a c) : ℂ) *
        (spinorProjector a * spinorProjector b * spinorProjector c * spinorProjector d).trace := by
  rw [trace_spinorProjector_triangle, trace_spinorProjector_triangle,
    trace_spinorProjector_boundary, ← Complex.mul_conj, frameOverlap_reversed a c]
  ring

/-- A nonzero diagonal overlap contributes a positive real factor, so the principal
argument of the product of the two oriented triangle traces equals the boundary phase. -/
theorem arg_trace_spinorProjector_triangles_mul {n : ℕ} (a b c d : Fin n → ℂ)
    (hac : frameOverlap a c ≠ 0) :
    ((spinorProjector a * spinorProjector b * spinorProjector c).trace *
        (spinorProjector a * spinorProjector c * spinorProjector d).trace).arg =
      (spinorProjector a * spinorProjector b * spinorProjector c * spinorProjector d).trace.arg := by
  rw [trace_spinorProjector_triangles_mul]
  exact Complex.arg_real_mul _ (Complex.normSq_pos.mpr hac)

/-- For a pair of spinor projectors, the trace is the overlap's squared modulus. -/
theorem trace_spinorProjector_pair {n : ℕ} (a b : Fin n → ℂ) :
    (spinorProjector a * spinorProjector b).trace = (Complex.normSq (frameOverlap a b) : ℂ) := by
  simp only [spinorProjector, spinorOuter_mul, Matrix.trace_smul, Matrix.trace_vecMulVec,
    smul_eq_mul]
  rw [dotProduct_comm a, ← Complex.mul_conj, ← frameOverlap_reversed a b]
  rfl

/-- The exact shared-diagonal identity for the unit Pauli projectors. -/
theorem trace_sphereProjector_triangles_mul {a b c d : Fin 3 → ℝ}
    (ha : dNormSq a = 1) (hb : dNormSq b = 1) (hc : dNormSq c = 1) (hd : dNormSq d = 1) :
    (sphereProjector a * sphereProjector b * sphereProjector c).trace *
        (sphereProjector a * sphereProjector c * sphereProjector d).trace =
      (sphereProjector a * sphereProjector c).trace *
        (sphereProjector a * sphereProjector b * sphereProjector c * sphereProjector d).trace := by
  obtain ⟨u, hu⟩ := exists_spinorProjector_eq ha
  obtain ⟨v, hv⟩ := exists_spinorProjector_eq hb
  obtain ⟨w, hw⟩ := exists_spinorProjector_eq hc
  obtain ⟨x, hx⟩ := exists_spinorProjector_eq hd
  rw [← hu, ← hv, ← hw, ← hx, trace_spinorProjector_pair]
  exact trace_spinorProjector_triangles_mul u v w x

/-- The shared-diagonal factor in coordinates. It is real for every pair of vectors. -/
theorem trace_sphereProjector_pair (a b : Fin 3 → ℝ) :
    (sphereProjector a * sphereProjector b).trace = (((1 + a ⬝ᵥ b) / 2 : ℝ) : ℂ) := by
  simp only [sphereProjector_entries, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.of_apply, dotProduct, Fin.sum_univ_three]
  apply Complex.ext <;>
    norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.div_re,
      Complex.div_im, Complex.normSq_apply] <;>
    ring

/-- A common open hemisphere makes the shared-diagonal factor positive for unit
Bloch vectors. -/
theorem sphereProjector_diagonal_pos {u a c : Fin 3 → ℝ}
    (ha : dNormSq a = 1) (hc : dNormSq c = 1)
    (hua : 0 < u ⬝ᵥ a) (huc : 0 < u ⬝ᵥ c) :
    0 < (1 + a ⬝ᵥ c) / 2 := by
  have hsum : a + c ≠ 0 := by
    intro hz
    have hpos : 0 < u ⬝ᵥ (a + c) := by simpa only [dotProduct_add] using add_pos hua huc
    simp [hz] at hpos
  have hnorm := Real.sqrt_pos.mp (blochPauli_gap_pos (a + c) hsum)
  have hexpand : dNormSq (a + c) = dNormSq a + dNormSq c + 2 * (a ⬝ᵥ c) := by
    simp only [dNormSq, Pi.add_apply, dotProduct, Fin.sum_univ_three]
    ring
  linarith only [hnorm, hexpand, ha, hc]

/-- In a common open hemisphere the principal argument of the product of the two
triangle traces equals the principal argument of the boundary trace. -/
theorem arg_trace_sphereProjector_triangles_mul {u a b c d : Fin 3 → ℝ}
    (ha : dNormSq a = 1) (hb : dNormSq b = 1) (hc : dNormSq c = 1) (hd : dNormSq d = 1)
    (hua : 0 < u ⬝ᵥ a) (huc : 0 < u ⬝ᵥ c) :
    ((sphereProjector a * sphereProjector b * sphereProjector c).trace *
        (sphereProjector a * sphereProjector c * sphereProjector d).trace).arg =
      (sphereProjector a * sphereProjector b * sphereProjector c * sphereProjector d).trace.arg := by
  rw [trace_sphereProjector_triangles_mul ha hb hc hd, trace_sphereProjector_pair]
  exact Complex.arg_real_mul _ (sphereProjector_diagonal_pos ha hc hua huc)

section Controls

private noncomputable def quadrantA : Fin 3 → ℝ := ![760 / 761, 0, 39 / 761]
private noncomputable def quadrantB : Fin 3 → ℝ := ![-2400 / 4757, 4100 / 4757, 243 / 4757]
private noncomputable def quadrantC : Fin 3 → ℝ := ![-2400 / 4757, -4100 / 4757, 243 / 4757]

private noncomputable def quadrantTrace : ℂ :=
  (sphereProjector quadrantA * sphereProjector quadrantB * sphereProjector quadrantC).trace

private theorem quadrantTrace_exact :
    quadrantTrace = (-2101694811 / 17220706289 : ℝ) + (570474000 / 17220706289 : ℝ) * I := by
  unfold quadrantTrace
  apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
  rw [four_mul_trace_sphereProjector_triangle]
  apply Complex.ext <;>
    norm_num [vanVleckNumber, dotProduct, Fin.sum_univ_three, cross_apply,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, quadrantA, quadrantB, quadrantC,
      Complex.mul_re, Complex.mul_im]

-- All three rational stereographic points are on the unit sphere above the equator.
example :
    dNormSq quadrantA = 1 ∧ dNormSq quadrantB = 1 ∧ dNormSq quadrantC = 1 ∧
      0 < quadrantA 2 ∧ 0 < quadrantB 2 ∧ 0 < quadrantC 2 := by
  norm_num [dNormSq, quadrantA, quadrantB, quadrantC, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

-- Reversing this triangle flips its nonzero imaginary part.
example :
    (sphereProjector quadrantA * sphereProjector quadrantC * sphereProjector quadrantB).trace.im =
      -(570474000 / 17220706289 : ℝ) := by
  rw [trace_sphereProjector_triangle_reverse]
  change ((starRingEnd ℂ) quadrantTrace).im = _
  rw [Complex.conj_im, quadrantTrace_exact]
  norm_num [Complex.mul_im]

-- A shared diagonal need not contribute unit magnitude.
example : (sphereProjector ![0, 0, 1] * sphereProjector ![1, 0, 0]).trace = (1 / 2 : ℂ) := by
  rw [trace_sphereProjector_pair]
  norm_num [dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

-- An antipodal shared diagonal has zero overlap.
example : (sphereProjector ![0, 0, 1] * sphereProjector ![0, 0, -1]).trace = 0 := by
  rw [trace_sphereProjector_pair]
  norm_num [dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

-- The principal phase really lies in quadrant II despite the common north hemisphere.
example : Real.pi / 2 < quadrantTrace.arg ∧ quadrantTrace.arg < Real.pi := by
  have hre : quadrantTrace.re < 0 := by rw [quadrantTrace_exact]; norm_num [Complex.mul_re]
  have him : 0 < quadrantTrace.im := by rw [quadrantTrace_exact]; norm_num [Complex.mul_im]
  have hne : quadrantTrace ≠ 0 := by
    intro hz
    simp [hz] at him
  refine ⟨lt_of_le_of_ne ?_ ?_, lt_of_le_of_ne (Complex.arg_le_pi _) ?_⟩
  · exact le_of_not_gt (fun h => (Complex.arg_lt_pi_div_two_iff.mp h).elim
      (fun h => (not_lt_of_ge hre.le) h) (fun h => h.elim (fun h => him.not_gt h) hne))
  · intro h
    rw [eq_comm, Complex.arg_eq_pi_div_two_iff] at h
    exact hre.ne h.1
  · intro h
    exact him.ne' (Complex.arg_eq_pi_iff.mp h).2

end Controls

end SKEFTHawking.TopologicalBand
