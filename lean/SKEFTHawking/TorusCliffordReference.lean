import SKEFTHawking.AmbientClifford

/-!
# Ordered torus reference in the real Clifford algebra

The transverse tangent and ordered sum and difference of the radial vectors determine the
reference directly in the two Euclidean planes. Its matrix image is the product reference
constructed from these same velocities.
-/
namespace SKEFTHawking.AmbientPin

open CliffordAlgebra SurfaceAdapted CircleWindingCocycle KummerHomologyT2
open ADW.SimplicialSelection ADW.FiniteGrassmannCoframe

noncomputable section

private def pairedVec (z w : PlanePoint) : E :=
  WithLp.toLp 2 ![z 0, z 1, w 0, w 1]

/-- The transverse direction in the two azimuthal axes. -/
def transverseVec (p : PlanePoint × PlanePoint) (u v : ℝ) : E :=
  WithLp.toLp 2 ![-(u * p.1 1), u * p.1 0, -(v * p.2 1), v * p.2 0]

/-- The normalized sum of the two radial directions. -/
def normalPlusVec (p : PlanePoint × PlanePoint) : E :=
  (Real.sqrt 2)⁻¹ • pairedVec p.1 p.2

/-- The normalized difference of the two radial directions. -/
def normalMinusVec (p : PlanePoint × PlanePoint) : E :=
  (Real.sqrt 2)⁻¹ • pairedVec p.1 (-p.2)

private theorem coord_squares (a : Edge) (d : Parameter) :
    ((coords a d).1 0) ^ 2 + ((coords a d).1 1) ^ 2 = 1 ∧
    ((coords a d).2 0) ^ 2 + ((coords a d).2 1) ^ 2 = 1 := by
  have hn (z : ↥(SingularSphereAcyclic.Sph 1)) : z.val 0 ^ 2 + z.val 1 ^ 2 = 1 := by
    have h : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
    have hs : ‖z.val‖ ^ 2 = ∑ i : Fin 2, z.val i ^ 2 := EuclideanSpace.real_norm_sq_eq z.val
    rwa [h, one_pow, Fin.sum_univ_two, eq_comm] at hs
  exact ⟨hn (rl (X := TwoTorus) a d).1, hn (rl (X := TwoTorus) a d).2⟩

private theorem q_coordinates (x y z w : ℝ) :
    Q (WithLp.toLp 2 ![x, y, z, w] : E) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
  rw [q_apply, Fin.sum_univ_four]
  change x * x + y * y + z * z + w * w = _
  simp only [pow_two]

theorem q_transverseVec (a : Edge) (d : Parameter) (u v : ℝ)
    (h : u ^ 2 + v ^ 2 = 1) : Q (transverseVec (coords a d) u v) = 1 := by
  obtain ⟨h₁, h₂⟩ := coord_squares a d
  rw [transverseVec, q_coordinates]
  calc
    _ = u ^ 2 * (((coords a d).1 0) ^ 2 + ((coords a d).1 1) ^ 2) +
        v ^ 2 * (((coords a d).2 0) ^ 2 + ((coords a d).2 1) ^ 2) := by ring
    _ = 1 := by rw [h₁, h₂, mul_one, mul_one, h]

private theorem sqrt_two_inv_mul :
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, ← pow_two, Real.sq_sqrt (by norm_num)]

theorem q_normalPlusVec (a : Edge) (d : Parameter) : Q (normalPlusVec (coords a d)) = 1 := by
  obtain ⟨h₁, h₂⟩ := coord_squares a d
  rw [normalPlusVec, Q.map_smul, sqrt_two_inv_mul, pairedVec, q_coordinates, smul_eq_mul,
    add_assoc (_ + _) (_ ^ 2) (_ ^ 2), h₁, h₂]
  norm_num

theorem q_normalMinusVec (a : Edge) (d : Parameter) : Q (normalMinusVec (coords a d)) = 1 := by
  obtain ⟨h₁, h₂⟩ := coord_squares a d
  rw [normalMinusVec, Q.map_smul, sqrt_two_inv_mul, pairedVec, q_coordinates, smul_eq_mul]
  simp only [PiLp.neg_apply, neg_sq]
  rw [add_assoc (_ + _) (_ ^ 2) (_ ^ 2), h₁, h₂]
  norm_num

private theorem repr_coordinates (x y z w : ℝ) :
    reprCl (ι Q (WithLp.toLp 2 ![x, y, z, w])) =
      (x : ℂ) • gamma 0 + (y : ℂ) • gamma 1 + (z : ℂ) • gamma 2 + (w : ℂ) • gamma 3 := by
  rw [reprCl_vec]
  change (∑ i : Fin 4, ((WithLp.toLp 2 ![x, y, z, w] : E) i : ℂ) • gamma i) = _
  rw [Fin.sum_univ_four]
  rfl

private theorem repr_pairedVec (z w : PlanePoint) :
    reprCl (ι Q (pairedVec z w)) = productVector (z, w) := by
  rw [pairedVec, repr_coordinates, productVector, radial, radial, add_assoc]

/-- The represented transverse vector is the same linear combination of azimuthal axes. -/
theorem repr_transverseVec (p : PlanePoint × PlanePoint) (u v : ℝ) :
    reprCl (ι Q (transverseVec p u v)) =
      (u : ℂ) • azimuth 0 1 p.1 + (v : ℂ) • azimuth 2 3 p.2 := by
  rw [transverseVec, repr_coordinates]
  simp only [azimuth, Complex.ofReal_mul, Complex.ofReal_neg, smul_add, smul_smul,
    mul_neg, add_assoc]

/-- The product of the transverse, first normal, and second normal Clifford vectors. -/
def realReference (p : PlanePoint × PlanePoint) (u v : ℝ) : CliffordAlgebra Q :=
  ι Q (transverseVec p u v) * (ι Q (normalPlusVec p) * ι Q (normalMinusVec p))

theorem repr_realReference (p : PlanePoint × PlanePoint) (u v : ℝ) :
    reprCl (realReference p u v) = productReference p u v := by
  rw [realReference, map_mul, map_mul, repr_transverseVec, normalPlusVec, normalMinusVec,
    map_smul, map_smul, map_smul, map_smul, repr_pairedVec, repr_pairedVec,
    reference_from_velocities]
  have h : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, sqrt_two_inv_mul, Complex.ofReal_inv]
    norm_num
  change _ * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • productVector (p.1, p.2) *
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • productVector (p.1, -p.2)) = _
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, h]

end
end SKEFTHawking.AmbientPin
