import SKEFTHawking.TopologicalBand.FHSProjectorPhase
import SKEFTHawking.TopologicalBand.SphericalTriangleArea

/-!
# Spherical triangle areas of sampled FHS plaquettes

The counterclockwise FHS boundary has the same principal phase as the ordered
occupied projector trace. The common open hemisphere keeps each normalized affine
triangle defined. An accepted phase check identifies the plaquette phase with half
the sum of the two signed triangle areas. The finite lattice integrality theorem
then evaluates the sum of those areas for an admitted sampled frame.
-/

namespace SKEFTHawking.TopologicalBand

open Complex Matrix SKEFTHawking.Topological

noncomputable section

section SpectralProjectors

private theorem frameOverlap_eq_conj_reverse {n : ℕ} (u v : Fin n → ℂ) :
    frameOverlap u v = (starRingEnd ℂ) (frameOverlap v u) := by
  simp [frameOverlap, map_sum, map_mul, mul_comm]

private theorem spinorProjector_apply_spinor {n : ℕ} (v u : Fin n → ℂ) :
    spinorProjector v *ᵥ u = frameOverlap v u • v := by
  funext i
  simp only [spinorProjector, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, frameOverlap,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem spinorProjector_scale_spinor {n : ℕ} (s : ℂ) (v : Fin n → ℂ) :
    spinorProjector (s • v) = (s * (starRingEnd ℂ) s) • spinorProjector v := by
  ext i j
  simp only [spinorProjector, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, map_mul, Matrix.smul_apply]
  ring

private theorem blochProj_mulVec_of_lower {d : Fin 3 → ℝ} {u : Fin 2 → ℂ}
    (hd : d ≠ 0) (hleft : blochPauli d *ᵥ u =
      (-(Real.sqrt (dNormSq d)) : ℂ) • u) :
    blochProj d *ᵥ u = u := by
  have hr : ((Real.sqrt (dNormSq d) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (blochPauli_gap_pos d hd).ne'
  rw [blochProj, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, hleft]
  funext i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp [hr]
  ring

/-- A normalized lower-band eigenstate represents the exact occupied spectral projector. -/
theorem spinorProjector_lowerBandFrame {N₁ N₂ : ℕ}
    (F : BlochLowerBandFrame N₁ N₂) (k : Torus N₁ N₂) :
    spinorProjector (F.state k) = blochProj (F.dField k) := by
  let u := F.state k
  let d := F.dField k
  have hu : frameOverlap u u = 1 := F.normalized k
  have hd : d ≠ 0 := F.gapped k
  have hFix := blochProj_mulVec_of_lower hd (F.lowerBand k)
  obtain ⟨v, hv⟩ := exists_spinorProjector_eq (dNormSq_occupiedBlochVector hd)
  rw [sphereProjector_occupiedBlochVector] at hv
  change blochProj d *ᵥ u = u at hFix
  rw [← hv, spinorProjector_apply_spinor] at hFix
  let s := frameOverlap v u
  have hnorm : s * (starRingEnd ℂ) s = 1 := by
    calc
      s * (starRingEnd ℂ) s = s * frameOverlap u v := by rw [frameOverlap_eq_conj_reverse u v]
      _ = frameOverlap u (fun i => s * v i) := (frameOverlap_smul_right s u v).symm
      _ = 1 := by
        change frameOverlap u (s • v) = 1
        rw [hFix, hu]
  calc
    spinorProjector u = spinorProjector (s • v) := congrArg spinorProjector hFix.symm
    _ = blochProj d := by rw [spinorProjector_scale_spinor, hnorm, one_smul, hv]

private theorem trace_spinorProjector_eq_self_overlap {n : ℕ} (u : Fin n → ℂ) :
    (spinorProjector u).trace = frameOverlap u u := by
  simp [spinorProjector, Matrix.trace_vecMulVec, frameOverlap, dotProduct, mul_comm]

private theorem trace_blochProj_eq_one (d : Fin 3 → ℝ) : (blochProj d).trace = 1 := by
  have hz : (blochPauli d).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, blochPauli]
  simp [blochProj, hz, Matrix.trace_sub, Matrix.trace_smul]

private theorem lower_of_blochProj_mulVec {d : Fin 3 → ℝ} {u : Fin 2 → ℂ}
    (hd : d ≠ 0) (hfix : blochProj d *ᵥ u = u) :
    blochPauli d *ᵥ u = (-(Real.sqrt (dNormSq d)) : ℂ) • u := by
  have hr : ((Real.sqrt (dNormSq d) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (blochPauli_gap_pos d hd).ne'
  rw [blochProj, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec] at hfix
  funext i
  have hi := congr_fun hfix i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
  field_simp [hr] at hi
  linear_combination -hi

/-- Positive adjacent projector overlaps permit a sampled lower-band frame with the given field. -/
theorem exists_frame_of_projector_overlaps {N₁ N₂ : ℕ}
    (d : Torus N₁ N₂ → Fin 3 → ℝ)
    (hg : ∀ k, d k ≠ 0)
    (hedge : ∀ μ : Fin 2, ∀ k,
      0 < ((blochProj (d k) * blochProj (d (shift N₁ N₂ μ k))).trace).re) :
    ∃ F : BlochLowerBandFrame N₁ N₂, F.dField = d := by
  classical
  choose v hv using fun k => exists_spinorProjector_eq (dNormSq_occupiedBlochVector (hg k))
  have hP (k : Torus N₁ N₂) : spinorProjector (v k) = blochProj (d k) := by
    rw [hv, sphereProjector_occupiedBlochVector]
  have hnorm (k : Torus N₁ N₂) : frameOverlap (v k) (v k) = 1 := by
    rw [← trace_spinorProjector_eq_self_overlap, hP, trace_blochProj_eq_one]
  refine ⟨{
    state := v
    normalized := hnorm
    overlap_ne := ?_
    dField := d
    gapped := hg
    lowerBand := ?_ }, rfl⟩
  · intro μ k hzero
    have hp := hedge μ k
    rw [← hP k, ← hP (shift N₁ N₂ μ k), trace_spinorProjector_pair, hzero] at hp
    simp at hp
  · intro k
    apply lower_of_blochProj_mulVec (hg k)
    rw [← hP, spinorProjector_apply_spinor, hnorm, one_smul]

end SpectralProjectors

section LocalArea

/-- The FHS plaquette phase equals half the sum of the two normalized affine
triangle integrals. The four corners lie in a common open hemisphere, match
the frame projectors, and pass the principal-branch check. -/
theorem plaquetteArg_linkOfFrame_eq_half_area {N₁ N₂ : ℕ}
    (F : AdmissibleBandFrame N₁ N₂ 2) (k : Torus N₁ N₂)
    {u a b c d : Fin 3 → ℝ}
    (hA : spinorProjector (F.state k) = sphereProjector a)
    (hB : spinorProjector (F.state (shift N₁ N₂ 0 k)) = sphereProjector b)
    (hC : spinorProjector (F.state (shift N₁ N₂ 1 (shift N₁ N₂ 0 k))) = sphereProjector c)
    (hD : spinorProjector (F.state (shift N₁ N₂ 1 k)) = sphereProjector d)
    (ha : dNormSq a = 1) (hb : dNormSq b = 1) (hc : dNormSq c = 1) (hd : dNormSq d = 1)
    (hua : 0 < u ⬝ᵥ a) (hub : 0 < u ⬝ᵥ b) (huc : 0 < u ⬝ᵥ c) (hud : 0 < u ⬝ᵥ d)
    (h : complexPhaseBranchAccepts (sphereTriangleTrace a b c) (sphereTriangleTrace a c d) = true) :
    plaquetteArg N₁ N₂ (linkOfFrame F) k =
      (orientedAffineTriangleArea a b c + orientedAffineTriangleArea a c d) / 2 := by
  rw [plaquetteArg_linkOfFrame_eq_triangle_sum F k hA hB hC hD ha hb hc hd hua huc h,
    orientedAffineTriangleArea_eq_two_projector_arg ha hb hc hua hub huc,
    orientedAffineTriangleArea_eq_two_projector_arg ha hc hd hua huc hud]
  unfold sphereTriangleTrace
  ring

end LocalArea

section SampledArea

/-- Unit occupied Bloch vector determined by the sampled, gapped two-band field. -/
def sampledOccupiedVector {N₁ N₂ : ℕ} (F : BlochLowerBandFrame N₁ N₂)
    (k : Torus N₁ N₂) : Fin 3 → ℝ :=
  occupiedBlochVector (F.dField k)

/-- Sum of the two oriented affine-normalized triangle integrals in the FHS
plaquette order. Each integral represents spherical area when the plaquette
vertices share an open hemisphere. -/
def sampledOccupiedPlaquetteArea {N₁ N₂ : ℕ} (F : BlochLowerBandFrame N₁ N₂)
    (k : Torus N₁ N₂) : ℝ :=
  let n := sampledOccupiedVector F
  let a := n k
  let b := n (shift N₁ N₂ 0 k)
  let c := n (shift N₁ N₂ 1 (shift N₁ N₂ 0 k))
  let d := n (shift N₁ N₂ 1 k)
  orientedAffineTriangleArea a b c + orientedAffineTriangleArea a c d

/-- The sampled lower-band spectral law supplies all four corner projector
identities. The common hemisphere and local branch check give the area formula. -/
theorem plaquetteArg_lowerBandFrame_eq_half_area {N₁ N₂ : ℕ}
    (F : BlochLowerBandFrame N₁ N₂) (k : Torus N₁ N₂) {u : Fin 3 → ℝ}
    (h₁ : 0 < u ⬝ᵥ sampledOccupiedVector F k)
    (h₂ : 0 < u ⬝ᵥ sampledOccupiedVector F (shift N₁ N₂ 0 k))
    (h₃ : 0 < u ⬝ᵥ sampledOccupiedVector F (shift N₁ N₂ 1 (shift N₁ N₂ 0 k)))
    (h₄ : 0 < u ⬝ᵥ sampledOccupiedVector F (shift N₁ N₂ 1 k))
    (hbranch : complexPhaseBranchAccepts
      (sphereTriangleTrace (sampledOccupiedVector F k)
        (sampledOccupiedVector F (shift N₁ N₂ 0 k))
        (sampledOccupiedVector F (shift N₁ N₂ 1 (shift N₁ N₂ 0 k))))
      (sphereTriangleTrace (sampledOccupiedVector F k)
        (sampledOccupiedVector F (shift N₁ N₂ 1 (shift N₁ N₂ 0 k)))
        (sampledOccupiedVector F (shift N₁ N₂ 1 k))) = true) :
    plaquetteArg N₁ N₂ (linkOfFrame F.toAdmissibleBandFrame) k =
      sampledOccupiedPlaquetteArea F k / 2 := by
  have proj (v : Torus N₁ N₂) : spinorProjector (F.state v) =
      sphereProjector (sampledOccupiedVector F v) :=
    (spinorProjector_lowerBandFrame F v).trans (sphereProjector_occupiedBlochVector _).symm
  have unit (v : Torus N₁ N₂) : dNormSq (sampledOccupiedVector F v) = 1 :=
    dNormSq_occupiedBlochVector (F.gapped v)
  exact plaquetteArg_linkOfFrame_eq_half_area F.toAdmissibleBandFrame k
    (proj k) (proj _) (proj _) (proj _) (unit k) (unit _) (unit _) (unit _)
    h₁ h₂ h₃ h₄ hbranch

/-- With a common hemisphere at each plaquette and an accepted branch check,
the sum of the oriented spherical triangle areas is `4π` times the finite FHS
lattice Chern number. -/
theorem sum_sampledOccupiedPlaquetteArea_eq_four_pi_mul_chern {N₁ N₂ : ℕ}
    [NeZero N₁] [NeZero N₂] (F : BlochLowerBandFrame N₁ N₂)
    (h : ∀ k,
      let n := sampledOccupiedVector F
      let a := n k
      let b := n (shift N₁ N₂ 0 k)
      let c := n (shift N₁ N₂ 1 (shift N₁ N₂ 0 k))
      let d := n (shift N₁ N₂ 1 k)
      ∃ u, 0 < u ⬝ᵥ a ∧ 0 < u ⬝ᵥ b ∧ 0 < u ⬝ᵥ c ∧ 0 < u ⬝ᵥ d ∧
        complexPhaseBranchAccepts (sphereTriangleTrace a b c) (sphereTriangleTrace a c d) = true) :
    ∑ k, sampledOccupiedPlaquetteArea F k =
      4 * Real.pi * (blochLatticeChern F.toAdmissibleBandFrame : ℝ) := by
  calc
    _ = ∑ k, 2 * plaquetteArg N₁ N₂ (linkOfFrame F.toAdmissibleBandFrame) k := by
      apply Finset.sum_congr rfl
      intro k _
      obtain ⟨u, ha, hb, hc, hd, hbranch⟩ := h k
      have hk := plaquetteArg_lowerBandFrame_eq_half_area F k ha hb hc hd hbranch
      linarith only [hk]
    _ = 2 * ∑ k, plaquetteArg N₁ N₂ (linkOfFrame F.toAdmissibleBandFrame) k :=
      (Finset.mul_sum ..).symm
    _ = _ := by
      rw [blochLatticeChern_integrality]
      ring

end SampledArea

section Controls

private def axisX : Fin 3 → ℝ := ![1, 0, 0]
private def axisY : Fin 3 → ℝ := ![0, 1, 0]
private def axisZ : Fin 3 → ℝ := ![0, 0, 1]
private def octantAxis : Fin 3 → ℝ := ![1, 1, 1]

private theorem arg_one_add_I : (1 + Complex.I).arg = Real.pi / 4 := by
  have ht : Real.pi / 4 ∈ Set.Ioc (-Real.pi) Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  have h := Complex.arg_cos_add_sin_mul_I ht
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
    show ((√(2 : ℝ) / 2 : ℝ) : ℂ) + ((√(2 : ℝ) / 2 : ℝ) : ℂ) * Complex.I =
        ((√(2 : ℝ) / 2 : ℝ) : ℂ) * (1 + Complex.I) by ring,
    Complex.arg_real_mul _ (by positivity)] at h
  exact h

private theorem arg_one_sub_I : (1 - Complex.I).arg = -(Real.pi / 4) := by
  have hc : (starRingEnd ℂ) (1 + Complex.I) = 1 - Complex.I := by simp [sub_eq_add_neg]
  rw [← hc, Complex.arg_conj, arg_one_add_I, if_neg (by linarith [Real.pi_pos])]

/-- The positive octant has area `π/2`. Reversing the order reverses its sign. -/
theorem orientedAffineTriangleArea_octant :
    orientedAffineTriangleArea ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] = Real.pi / 2 ∧
      orientedAffineTriangleArea ![1, 0, 0] ![0, 0, 1] ![0, 1, 0] = -(Real.pi / 2) := by
  change orientedAffineTriangleArea axisX axisY axisZ = Real.pi / 2 ∧
    orientedAffineTriangleArea axisX axisZ axisY = -(Real.pi / 2)
  have hx : dNormSq axisX = 1 := by norm_num [dNormSq, axisX, Matrix.cons_val_two]
  have hy : dNormSq axisY = 1 := by norm_num [dNormSq, axisY, Matrix.cons_val_two]
  have hz : dNormSq axisZ = 1 := by norm_num [dNormSq, axisZ, Matrix.cons_val_two]
  have hux : 0 < octantAxis ⬝ᵥ axisX := by
    norm_num [octantAxis, axisX, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  have huy : 0 < octantAxis ⬝ᵥ axisY := by
    norm_num [octantAxis, axisY, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  have huz : 0 < octantAxis ⬝ᵥ axisZ := by
    norm_num [octantAxis, axisZ, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  have hp : vanVleckNumber axisX axisY axisZ = 1 + Complex.I := by
    norm_num [vanVleckNumber, axisX, axisY, axisZ, dotProduct, Fin.sum_univ_three, cross_apply,
      Matrix.cons_val_two]
  have hm : vanVleckNumber axisX axisZ axisY = 1 - Complex.I := by
    norm_num [vanVleckNumber, axisX, axisY, axisZ, dotProduct, Fin.sum_univ_three, cross_apply,
      Matrix.cons_val_two, sub_eq_add_neg]
  constructor
  · rw [orientedAffineTriangleArea_eq_two_vanVleck_arg hx hy hz hux huy huz, hp, arg_one_add_I]
    ring
  · rw [orientedAffineTriangleArea_eq_two_vanVleck_arg hx hz hy hux huz huy, hm, arg_one_sub_I]
    ring

end Controls

end

end SKEFTHawking.TopologicalBand
