import SKEFTHawking.PinPlusSemicircle
import SKEFTHawking.RP2EquatorialInclusion
import SKEFTHawking.PinPlusGaussDeck

/-!
# The equatorial zero set and its two normal directions

The last two coordinates are odd on the double cover. Their simultaneous
zero set is exactly the embedded projective plane. On the lifted sphere
the two differentials are independent even after restriction to tangent
vectors, with normal coordinates changing sign under the deck map.
-/
namespace SKEFTHawking.SurfaceNormal
open RP2PointSet RP4PointSet RP2EquatorialInclusion PinPlusSymbol
open PinPlusAngularOperator PinPlusSpinorRestriction PinPlusSpectralRealization
noncomputable section

def cut : R5 →ₗ[ℝ] ℝ × ℝ where
  toFun w := (w.2 2, w.2 3)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def normal : ℝ × ℝ →ₗ[ℝ] R5 where
  toFun v := (0, ![0,0,v.1,v.2])
  map_add' x y := by
    ext i <;> simp
  map_smul' a x := by
    ext i <;> simp

theorem section_cut (v : ℝ × ℝ) : cut (normal v) = v := rfl

theorem range_iff (p : SymTFT.S4) :
    p ∈ Set.range embS2 ↔ cut (Deck.splitSphere p).val = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    rfl
  intro hp
  change (p.val 3,p.val 4) = ((0:ℝ), (0:ℝ)) at hp
  obtain ⟨h3,h4⟩ := Prod.mk.inj hp
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![p.val 0,p.val 1,p.val 2]
  have h : euclIncl x = p.val := by
    ext j
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact h3.symm
    · exact h4.symm
  have hx : ‖x‖ = 1 := by rw [← euclIncl_norm, h]; simp
  exact ⟨⟨x, mem_sphere_zero_iff_norm.mpr hx⟩, Subtype.ext h⟩

theorem projected_iff (p : SymTFT.S4) :
    (Quotient.mk'' p : RP4) ∈ Set.range embRP2 ↔ cut (Deck.splitSphere p).val = 0 := by
  rw [← range_iff]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := Quotient.exists_rep x
    rw [embRP2_mk] at hx
    obtain ⟨u,hu⟩ := Quotient.exact hx
    change u • p = embS2 y at hu
    exact ⟨u⁻¹ • y, by rw [embS2_smul,← hu,inv_smul_smul]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨Quotient.mk'' x,rfl⟩

theorem normal_dot (p : R5) (v : ℝ × ℝ) :
    dot p (normal v) = (cut p).1 * v.1 + (cut p).2 * v.2 := by
  simp [dot, normal, cut, Fin.sum_univ_four]

theorem normal_tangent {p : UnitSphere} (h : cut p.val = 0) (v : ℝ × ℝ) :
    dot p.val (normal v) = 0 := by rw [normal_dot, h]; simp

/-- The two odd coordinates have arbitrary simultaneous velocities at every zero. -/
theorem transverse {p : UnitSphere} (h : cut p.val = 0) (v : ℝ × ℝ) :
    HasDerivAt (fun t ↦ cut (path p (normal v) (normal_tangent h v) t).val) v 0 := by
  have hd : HasDerivAt (denom (normal v)) 0 0 := by
    unfold denom
    simpa using ((((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (dot (normal v) (normal v))).const_add
      1).sqrt (by norm_num)
  have he (a b : ℝ) :
      HasDerivAt (fun t ↦ (a + t*b) / denom (normal v) t) b 0 := by
    have h0 : denom (normal v) 0 = 1 := by simp [denom]
    simpa [h0] using! (((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a).div hd
      (by simp [h0])
  exact (he (p.val.2 2) v.1).prodMk (he (p.val.2 3) v.2)

theorem cut_deck (p : SymTFT.S4) :
    cut (Deck.splitSphere (-p)).val = -cut (Deck.splitSphere p).val := rfl

/-- The ordered normal frame is the pair of parallel transverse axes 2 and 3. -/
theorem normal_frame (t : ℝ) (v : ℝ × ℝ) :
    normal v = v.1 • Semicircle.frame 0 2 t + v.2 • Semicircle.frame 0 3 t := by
  apply Prod.ext
  · simp [normal, Semicircle.frame]
  funext j
  fin_cases j <;> simp [normal, Semicircle.frame]

end
end SKEFTHawking.SurfaceNormal
