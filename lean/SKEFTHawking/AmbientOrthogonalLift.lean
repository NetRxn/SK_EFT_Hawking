import SKEFTHawking.AmbientPositiveCocycle
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Positive-square lifts of real orthogonal transformations in dimension four

The chart convention acts on the right. A real unit vector acts by reflection,
and finite products act with the determinant sign. Cartan–Dieudonné bounds
a lift by four factors, counting an identity for a zero reflection vector.
The gamma commutant and the real reversion norm force two lifts to agree
up to sign. This uses the positive-square words, independently of Mathlib's
star-unitary subgroup.
-/

namespace SKEFTHawking.AmbientPin
open CliffordAlgebra Submodule SurfaceComparison SurfacePinReturn ADW.SimplicialSelection
open scoped RealInnerProductSpace
noncomputable section

abbrev Orth := E ≃ₗᵢ[ℝ] E

/-- Right action on the Clifford generators in the frame convention. -/
def Acts (x : CliffordAlgebra Q) (T : Orth) : Prop :=
  ∀ v : E, star x * ι Q v * x = ι Q (T v)

theorem norm_form (x : E) : Q x = ‖x‖ ^ 2 := by
  rw [q_apply, EuclideanSpace.real_norm_sq_eq]
  simp [pow_two]

theorem vector_injective : Function.Injective (ι Q) := by
  intro v w h
  have hz : ι Q (v - w) = 0 := by rw [map_sub, h, sub_self]
  have he := congrArg reprCl (ι_sq_scalar Q (v - w))
  rw [hz, zero_mul, map_zero, AlgHom.commutes, norm_form, Algebra.algebraMap_eq_smul_one] at he
  have hv : ‖v - w‖ ^ 2 = 0 := (smul_eq_zero.mp he.symm).resolve_right one_ne_zero
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hv))

theorem polar_inner (x v : E) : QuadraticMap.polar Q x v = 2 * ⟪x, v⟫ := by
  rw [QuadraticMap.polar, norm_form, norm_form, norm_form, norm_add_sq_real]
  ring

theorem vector_acts {x : E} (h : Q x = 1) :
    Acts (ι Q x) (Submodule.reflection (ℝ ∙ x)ᗮ) := by
  intro v
  rw [star_ι, neg_mul, neg_mul, reflection h, polar_inner, reflection_orthogonal_apply,
    reflection_singleton_apply, RCLike.ofReal_real_eq_id, id_eq, ← norm_form, h]
  simp [two_smul, mul_smul, neg_sub]

theorem Acts.mul {x y : CliffordAlgebra Q} {S T : Orth} (h : Acts x S) (k : Acts y T) :
    Acts (y * x) (S * T) := by
  intro v
  rw [star_mul, mul_assoc _ _ (y * x), mul_assoc (star x), ← mul_assoc (ι Q v), ← mul_assoc (star y),
    ← mul_assoc (star y), k, ← mul_assoc]
  exact h (T v)

theorem Acts.unique {x : CliffordAlgebra Q} {S T : Orth} (h : Acts x S) (k : Acts x T) :
    S = T := LinearIsometryEquiv.ext fun v ↦ vector_injective ((h v).symm.trans (k v))

theorem acts_one : Acts 1 1 := by
  intro v
  rw [star_one, one_mul, mul_one]
  rfl

def orientation (T : Orth) := LinearMap.det T.toLinearMap

theorem orientation_mul (S T : Orth) : orientation (S * T) = orientation S * orientation T :=
  LinearMap.det_comp S.toLinearMap T.toLinearMap

theorem acts_with_orientation {x : CliffordAlgebra Q} (hx : x ∈ positiveWords) :
    ∃ T, Acts x T ∧ star x = orientation T • reverse x ∧
      (orientation T = 1 ∨ orientation T = -1) := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    have hn : v ≠ 0 := by
      rintro rfl
      simp at hv
    have hd : orientation (Submodule.reflection (ℝ ∙ v)ᗮ) = -1 := by
      rw [orientation, det_reflection, orthogonal_orthogonal, finrank_span_singleton hn, pow_one]
    refine ⟨_, vector_acts hv, ?_, .inr hd⟩
    rw [hd, star_ι, reverse_ι, neg_smul, one_smul]
  | one =>
    have hd : orientation 1 = 1 := LinearMap.det_id
    exact ⟨1, acts_one, by rw [star_one, hd, one_smul, reverse.map_one], .inl hd⟩
  | mul x y _ _ h k =>
    obtain ⟨S, hs, hx, hd⟩ := h
    obtain ⟨T, ht, hy, he⟩ := k
    refine ⟨_, ht.mul hs, ?_, ?_⟩
    · rw [star_mul, hx, hy, orientation_mul, reverse.map_mul, smul_mul_assoc, mul_smul_comm,
        smul_smul]
    rw [orientation_mul]
    rcases hd with h|h <;> rcases he with k|k <;> simp [h,k]

theorem Acts.star_eq {x : CliffordAlgebra Q} {T : Orth} (h : Acts x T)
    (hx : x ∈ positiveWords) : star x = orientation T • reverse x := by
  obtain ⟨S, hs, he, _⟩ := acts_with_orientation hx
  rwa [h.unique hs]

open ADW.FiniteGrassmannCoframe

/-- Relative lifts commute with each gamma matrix, hence differ by a real sign. -/
theorem Acts.sign {x y : CliffordAlgebra Q} {T : Orth} (h : Acts x T) (k : Acts y T)
    (hx : x ∈ positiveWords) (hy : y ∈ positiveWords) : x = y ∨ x = -y := by
  have hd : orientation T ≠ 0 := by
    obtain ⟨S, hs, _, he⟩ := acts_with_orientation hx
    rw [h.unique hs]
    rcases he with he|he <;> simp [he]
  have hcomm (i : Fin 4) : Commute (reprCl (x * reverse y)) (gamma i) := by
    have he := (h (e i)).trans (k (e i)).symm
    rw [h.star_eq hx, k.star_eq hy, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc] at he
    have he' := smul_right_injective (CliffordAlgebra Q) hd he
    have hz := congrArg (fun m ↦ x * m * reverse y) he'
    simp only [← mul_assoc, (reverse_inverse hx).1, one_mul] at hz
    rw [mul_assoc (x * reverse y * ι Q (e i)), (reverse_inverse hy).1, mul_one,
      mul_assoc (ι Q (e i))] at hz
    rw [← repr_e]
    exact (show Commute (x * reverse y) (ι Q (e i)) from hz.symm).map reprCl
  obtain ⟨c,hc⟩ := gamma_central _ hcomm
  have hr : reprCl x = c • reprCl y := by
    have hq := congrArg (fun m ↦ m * reprCl y) hc
    simpa only [← map_mul, mul_assoc, (reverse_inverse hy).2, mul_one, smul_mul_assoc,
      one_mul] using hq
  have hn (z : CliffordAlgebra Q) (hz : z ∈ positiveWords) :
      reprCl z * sharp (reprCl z) = 1 := by
    rw [← repr_reverse, ← map_mul, (reverse_inverse hz).1, map_one]
  have hsq : c ^ 2 = 1 := by
    have he := hn x hx
    rw [hr, sharp_smul, smul_mul_assoc, mul_smul_comm, hn y hy, smul_smul] at he
    have hh := congrArg (fun m : Mat ↦ m 0 0) he
    simpa [pow_two] using hh
  have hc' : c = 1 ∨ c = -1 := eq_or_eq_neg_of_sq_eq_sq _ _ (by simpa using hsq)
  rcases hc' with h|h
  · left
    apply reprCl_injective
    simpa [h] using hr
  · right
    apply reprCl_injective
    simpa [h] using hr

theorem reverse_mem {x : CliffordAlgebra Q} (hx : x ∈ positiveWords) : reverse x ∈ positiveWords := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [reverse_ι]
    exact vector_mem hv
  | one => rw [reverse.map_one]; exact positiveWords.one_mem
  | mul x y _ _ h k => rw [reverse.map_mul]; exact positiveWords.mul_mem k h

theorem neg_one_mem : (-1 : CliffordAlgebra Q) ∈ positiveWords := by
  have hm := positiveWords.mul_mem (vector_mem (q_e 0))
    (vector_mem (show Q (-e 0) = 1 by rw [norm_form, norm_neg, ← norm_form, q_e]))
  rwa [map_neg, mul_neg, unit_square (q_e 0)] at hm

theorem neg_mem {x : CliffordAlgebra Q} (hx : x ∈ positiveWords) : -x ∈ positiveWords := by
  simpa only [neg_one_mul] using positiveWords.mul_mem neg_one_mem hx

theorem Acts.neg {x : CliffordAlgebra Q} {T : Orth} (h : Acts x T) : Acts (-x) T := by
  intro v
  rw [star_neg, neg_mul, neg_mul_neg, h]

open scoped Pointwise
open Metric Submodule

/-- Allow padding by the identity to get a fixed finite product of compact sets. -/
def factors : Set (CliffordAlgebra Q) :=
  insert 1 (ι Q '' sphere (0 : E) 1)

def short : ℕ → Set (CliffordAlgebra Q)
  | 0 => {1}
  | n+1 => short n * factors

theorem factor_positive {x : CliffordAlgebra Q} (hx : x ∈ factors) : x ∈ positiveWords := by
  rcases hx with rfl|⟨v,hv,rfl⟩
  · exact positiveWords.one_mem
  · exact vector_mem (by rw [norm_form, mem_sphere_zero_iff_norm.mp hv, one_pow])

theorem short_positive {n : ℕ} {x : CliffordAlgebra Q} (hx : x ∈ short n) :
    x ∈ positiveWords := by
  induction n generalizing x with
  | zero =>
    have h : x = 1 := hx
    exact h.symm ▸ positiveWords.one_mem
  | succ n ih =>
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    exact positiveWords.mul_mem (ih hy) (factor_positive hz)

theorem short_one (n : ℕ) : (1 : CliffordAlgebra Q) ∈ short n := by
  induction n with
  | zero => exact Set.mem_singleton _
  | succ n ih => exact ⟨1, ih, 1, Set.mem_insert _ _, one_mul _⟩

theorem factor_lift (v : E) :
    ∃ x ∈ factors, Acts x (Submodule.reflection (ℝ ∙ v)ᗮ) := by
  by_cases hv : v = 0
  · have e : Submodule.reflection (ℝ ∙ v)ᗮ = (1 : Orth) := by
      subst v
      ext w
      rw [reflection_orthogonal_apply, reflection_singleton_apply]
      simp
    exact ⟨1, Set.mem_insert _ _, e.symm ▸ acts_one⟩
  have hn := norm_ne_zero_iff.mpr hv
  have hu : Q (‖v‖⁻¹ • v) = 1 := by
    rw [norm_form, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn, one_pow]
  refine ⟨_, Set.mem_insert_of_mem _ ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr ?_, rfl⟩, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  simpa only [span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hn)) v]
    using vector_acts hu

theorem bounded_lift (T : Orth) :
    ∃ x ∈ short (Module.finrank ℝ E), Acts x T := by
  obtain ⟨l, hl, rfl⟩ := T.reflections_generate_dim
  generalize Module.finrank ℝ E = n at *
  induction l generalizing n with
  | nil => exact ⟨1, short_one _, acts_one⟩
  | cons v vs ih =>
    cases n with
    | zero => simp at hl
    | succ n =>
      obtain ⟨x, hx, h⟩ := factor_lift v
      obtain ⟨y, hy, k⟩ := ih n (Nat.le_of_succ_le_succ hl)
      exact ⟨_, ⟨y,hy,x,hx,rfl⟩, h.mul k⟩

theorem lift_exists (T : Orth) : ∃ x ∈ positiveWords, Acts x T := by
  obtain ⟨x, hx, h⟩ := bounded_lift T
  exact ⟨x, short_positive hx, h⟩

/-- The two possible lifts are distinct, including over the identity. -/
theorem two_lifts (T : Orth) :
    ∃ x : CliffordAlgebra Q, x ≠ -x ∧
      ∀ y, y ∈ positiveWords ∧ Acts y T ↔ y = x ∨ y = -x := by
  obtain ⟨x, hx, h⟩ := lift_exists T
  refine ⟨x, ?_, fun y ↦ ⟨fun k ↦ k.2.sign h k.1 hx, ?_⟩⟩
  · intro he
    have hn := congrArg (fun z ↦ z * reverse x) he
    rw [neg_mul, (reverse_inverse hx).1] at hn
    have hc := congrArg (fun z ↦ reprCl z 0 0) hn
    norm_num at hc
  · rintro (rfl|rfl)
    · exact ⟨hx,h⟩
    · exact ⟨neg_mem hx,h.neg⟩

end
end SKEFTHawking.AmbientPin
