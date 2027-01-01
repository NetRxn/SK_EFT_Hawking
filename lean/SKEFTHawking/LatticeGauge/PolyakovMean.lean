import SKEFTHawking.CenterSymmetryConfinement
import SKEFTHawking.LatticeGauge.LinkAverageBound

/-!
# The Polyakov loop average in a finite periodic box

On the periodic lattice `(ℤ/N)ᵈ` multiply every link in direction `τ` that starts in one fixed
time slice by a central element `ζ`. Every plaquette contains such links in pairs of opposite
orientation, so all plaquette holonomies are unchanged. The loop that winds once around the
direction `τ` crosses the slice once and is multiplied by `ζ`. Haar measure is invariant, so the
average of an observable that picks up a phase different from one is zero.

* `integral_eq_zero_of_twist`, `integral_tilted_eq_zero_of_twist`: the general statement for a
  measure-preserving map and for a weight `exp S` that is invariant under it.
* `integral_windingLoop_eq_zero`: any group and any log-weight that is a function of the plaquette
  holonomies.
* `integral_trace_windingLoop_eq_zero`: SU(N) for every `N ≥ 2`, with the phase `exp (2 π i / N)`.
* `wilson_windingLoop_mean_eq_zero`: the normalized Wilson law of SU(N), with weight
  `exp (β Σ_p Re tr U_p)`, at every `β`. Here `β` multiplies `Re tr` directly, without `1 / N`.
* `integral_polyakov_eq_zero`: the SU(2) law `gaugeLaw` of `CoarseWilson`.
* `confining_mean_every_coupling`: the average satisfies `Confining` at every coupling, while every
  absolute moment is strictly positive.

## Scope

The box is finite and periodic, with the same number `L` of sites in all directions. The SU(2)
statements are for the three-dimensional anisotropic Wilson law. Nothing is said about the infinite
volume or about either phase. The statement is standard (A. M. Polyakov, Phys. Lett. B 72 (1978)
477; L. Susskind, Phys. Rev. D 20 (1979) 2610), and no novelty is claimed.
-/

open MeasureTheory

noncomputable section

namespace SKEFTHawking.LatticeGauge.PolyakovMean

open GaussianField (FinLatticeSites)
open CenterSymmetryConfinement (CenterZN Z2 Z3 centerPhase centerPhase_ne_one Confining)

/-! ## The general statement -/

section Twist

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α} {O : α → ℂ} {ζ : ℂ}

/-- If a measure-preserving map multiplies an observable by a constant `ζ ≠ 1`, the integral of the
observable is zero. The constant need not be a root of unity. For an observable that is not
integrable the integral is zero by convention. -/
theorem integral_eq_zero_of_twist (hT : MeasurePreserving T μ μ) (hζ : ζ ≠ 1)
    (hO : ∀ x, O (T x) = ζ * O x) : ∫ x, O x ∂μ = 0 := by
  by_cases hi : Integrable O μ
  · have hm := integral_map hT.aemeasurable (f := O) (by rw [hT.map_eq]; exact hi.1)
    rw [hT.map_eq] at hm
    simp only [hO, integral_const_mul] at hm
    have h : (1 - ζ) * ∫ x, O x ∂μ = 0 := by linear_combination hm
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hζ.symm)
  · exact integral_undef hi

/-- The same for the normalized law with weight `exp S`, when the map preserves the reference
measure and the log-weight `S`. If `exp S` is not integrable, `μ.tilted S` is the zero measure and
the statement has no content. -/
theorem integral_tilted_eq_zero_of_twist (hT : MeasurePreserving T μ μ) {S : α → ℝ}
    (hS : ∀ x, S (T x) = S x) (hζ : ζ ≠ 1) (hO : ∀ x, O (T x) = ζ * O x) :
    ∫ x, O x ∂μ.tilted S = 0 := by
  rw [integral_tilted]
  refine integral_eq_zero_of_twist hT hζ fun x ↦ ?_
  simp only [hS, hO, Complex.real_smul]
  ring

end Twist

/-! ## One time slice multiplied by a central element -/

section Lattice

variable {G : Type*} [Group G] {d N : ℕ}

/-- The field equal to `ζ` on the links in direction `τ` that start in the slice `t`, and to one on
all other links. Multiplication by it is the centre transformation. -/
def twist (ζ : G) (τ : Fin d) (t : ZMod N) : LatticeLink d N → G :=
  fun l ↦ if l.dir = τ ∧ l.site τ = t then ζ else 1

/-- The loop that starts at `x` and winds once around the periodic direction `τ`. -/
def windingLoop (τ : Fin d) (x : FinLatticeSites d N) (U : LatticeLink d N → G) : G :=
  (List.ofFn fun j : Fin N ↦ U ⟨Function.update x τ (x τ + (j.val : ZMod N)), τ⟩).prod

/-- **The centre transformation changes no plaquette holonomy**, in any dimension. -/
theorem plaquetteHolonomy_twist_mul {ζ : G} (hζ : ζ ∈ Subgroup.center G) (τ : Fin d) (t : ZMod N)
    (U : LatticeLink d N → G) (p : LatticePlaquette d N) :
    plaquetteHolonomy (G := G) (twist ζ τ t * U) p = plaquetteHolonomy (G := G) U p := by
  have hc := Subgroup.mem_center_iff.mp hζ
  have h1 (a b c : G) : ζ * a * b * (ζ * c)⁻¹ = a * b * c⁻¹ := by
    have h : ζ * a * b * (ζ * c)⁻¹ = ζ * (a * b * c⁻¹) * ζ⁻¹ := by group
    rw [h, ← hc, mul_inv_cancel_right]
  have h2 (a b c e : G) : a * (ζ * b) * c⁻¹ * (ζ * e)⁻¹ = a * b * c⁻¹ * e⁻¹ := by
    have h : a * (ζ * b) * c⁻¹ * (ζ * e)⁻¹ = a * ζ * (b * c⁻¹ * e⁻¹) * ζ⁻¹ := by group
    rw [h, hc, mul_assoc ζ, ← hc, mul_inv_cancel_right]
    group
  obtain ⟨y, a, b, hab⟩ := p
  simp only [plaquetteHolonomy, LatticePlaquette.boundaryLinks, Pi.mul_apply, twist, siteShift]
  by_cases ha : a = τ
  · subst ha
    have hb : b ≠ a := hab.ne'
    by_cases ht : y a = t <;> simp [hb, hb.symm, ht, h1, -mul_inv_rev]
  · by_cases hb : b = τ
    · subst hb
      by_cases ht : y b = t <;> simp [ha, Ne.symm ha, ht, h2, -mul_inv_rev]
    · simp [ha, hb]

private theorem prod_ofFn_mul {ζ : G} (hζ : ∀ g : G, g * ζ = ζ * g) {n : ℕ} (X Y : Fin n → G)
    (i : Fin n) (he : X i = ζ * Y i) (h : ∀ j, j ≠ i → X j = Y j) :
    (List.ofFn X).prod = ζ * (List.ofFn Y).prod := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      rw [he, show (fun j : Fin n ↦ X j.succ) = fun j ↦ Y j.succ from
        funext fun j ↦ h _ (Fin.succ_ne_zero j), mul_assoc]
    | succ i =>
      rw [ih (fun j ↦ X j.succ) (fun j ↦ Y j.succ) i he fun j hj ↦ h j.succ (by simpa),
        h _ (Fin.succ_ne_zero i).symm, ← mul_assoc, hζ, mul_assoc]

/-- **The winding loop crosses the slice once**, so the centre transformation multiplies it by
`ζ`. -/
theorem windingLoop_twist_mul [NeZero N] {ζ : G} (hζ : ζ ∈ Subgroup.center G) (τ : Fin d)
    (t : ZMod N) (x : FinLatticeSites d N) (U : LatticeLink d N → G) :
    windingLoop τ x (twist ζ τ t * U) = ζ * windingLoop τ x U := by
  have hv : (((t - x τ).val : ℕ) : ZMod N) = t - x τ := ZMod.natCast_zmod_val _
  refine prod_ofFn_mul (Subgroup.mem_center_iff.mp hζ) _ _ ⟨(t - x τ).val, ZMod.val_lt _⟩ ?_ ?_
  · simp [twist, hv]
  · intro j hj
    have hne : x τ + (j.val : ZMod N) ≠ t := fun h ↦ hj (Fin.ext (by
      change j.val = (t - x τ).val
      rw [← h, add_sub_cancel_left, ZMod.val_natCast_of_lt j.isLt]))
    simp [twist, hne]

variable [MeasurableSpace G] [MeasurableMul G] [Fintype (LatticeLink d N)] {ν : Measure G}
  [SigmaFinite ν] [ν.IsMulLeftInvariant]

/-- **The average of a winding loop is zero for every weight built from plaquettes.** The links are
independent with a left-invariant law `ν`, and the log-weight is any function `A` of the plaquette
holonomies, with any couplings. The observable `χ` of the loop picks up the phase `z ≠ 1` under
multiplication by the central element `ζ`. If `exp A` is not integrable, the tilted measure is zero
and the statement has no content. -/
theorem integral_windingLoop_eq_zero [NeZero N] (A : (LatticePlaquette d N → G) → ℝ) {ζ : G}
    (hζ : ζ ∈ Subgroup.center G) {χ : G → ℂ} {z : ℂ} (hz : z ≠ 1) (hχ : ∀ g, χ (ζ * g) = z * χ g)
    (τ : Fin d) (x : FinLatticeSites d N) :
    ∫ U, χ (windingLoop τ x U) ∂(Measure.pi fun _ : LatticeLink d N ↦ ν).tilted
      (fun U ↦ A (plaquetteHolonomy (G := G) U)) = 0 := by
  refine integral_tilted_eq_zero_of_twist (measurePreserving_mul_left _ (twist ζ τ 0))
    (fun U ↦ ?_) hz fun U ↦ ?_
  · exact congrArg A (funext (plaquetteHolonomy_twist_mul hζ τ 0 U))
  · rw [windingLoop_twist_mul hζ, hχ]

end Lattice

/-! ## SU(N) -/

/-- The scalar matrix `exp (2 π i / N)` as an element of SU(N). -/
def centerElement (Z : CenterZN) : Matrix.specialUnitaryGroup (Fin Z.N) ℂ :=
  ⟨centerPhase Z • 1, by
    have hn := CenterSymmetryConfinement.centerPhase_norm_one Z
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · rw [star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hn]
      simp
    · rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
        CenterSymmetryConfinement.centerPhase_pow_N]⟩

/-- The scalar matrix is central. -/
theorem centerElement_mem_center (Z : CenterZN) :
    centerElement Z ∈ Subgroup.center (Matrix.specialUnitaryGroup (Fin Z.N) ℂ) :=
  Subgroup.mem_center_iff.mpr fun g ↦ Subtype.ext (by
    change g.val * (centerPhase Z • 1) = (centerPhase Z • 1) * g.val
    simp)

/-- **SU(N), every `N ≥ 2`.** The average of the normalized trace of the loop that winds once around
a periodic direction is zero, in any dimension and for any log-weight `A` that is a function of the
plaquette holonomies. If `exp A` is not integrable, the tilted measure is zero and the statement has
no content. -/
theorem integral_trace_windingLoop_eq_zero (Z : CenterZN)
    [MeasurableSpace (Matrix.specialUnitaryGroup (Fin Z.N) ℂ)]
    [MeasurableMul (Matrix.specialUnitaryGroup (Fin Z.N) ℂ)]
    {ν : Measure (Matrix.specialUnitaryGroup (Fin Z.N) ℂ)} [SigmaFinite ν] [ν.IsMulLeftInvariant]
    {d N : ℕ} [NeZero N] [Fintype (LatticeLink d N)]
    (A : (LatticePlaquette d N → Matrix.specialUnitaryGroup (Fin Z.N) ℂ) → ℝ)
    (τ : Fin d) (x : FinLatticeSites d N) :
    ∫ U, (windingLoop τ x U).val.trace / Z.N ∂(Measure.pi fun _ : LatticeLink d N ↦ ν).tilted
      (fun U ↦ A (plaquetteHolonomy (G := Matrix.specialUnitaryGroup (Fin Z.N) ℂ) U)) = 0 :=
  integral_windingLoop_eq_zero A (centerElement_mem_center Z)
    (χ := fun g ↦ g.val.trace / Z.N) (centerPhase_ne_one Z) (fun g ↦ by
      change ((centerPhase Z • 1) * g.val).trace / _ = _
      rw [smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]) τ x

/-! ## The SU(2) Wilson law -/

section SU2

open CoarseWilson
open SKEFTHawking.ADW.FiniteGrassmannCoframe (SU2)
open SKEFTHawking.ADW.FiniteGrassmannDiracBerezin (su2Haar su2HaarInvariant su2MeasurableSpace)

variable {L : ℕ}

/-- The normalized trace of the loop from `o` that winds once around the vertical direction. -/
def polyakov (o : FinLatticeSites 3 L) (H : Field L) : ℂ := (windingLoop 2 o H).val.trace / 2

/-- The loop is a continuous function of the links. -/
theorem continuous_polyakov (o : FinLatticeSites 3 L) : Continuous (polyakov o) := by
  have h : Continuous fun H : Field L ↦ windingLoop (G := SU2) 2 o H := by
    simp only [windingLoop, List.ofFn_eq_map]
    exact continuous_list_prod _ fun j _ ↦ continuous_apply _
  exact (continuous_subtypeVal.comp h).matrix_trace.div_const 2

/-- At the trivial field the loop is one. -/
theorem polyakov_one (o : FinLatticeSites 3 L) : polyakov o (1 : Field L) = 1 := by
  simp [polyakov, windingLoop]

variable [NeZero L] [Fintype (LatticeLink 3 L)]

/-- **The SU(2) Polyakov loop average is zero at every coupling**, positive, zero or negative, in
the periodic box with `L` sites in each of the three directions, for every `L ≥ 1`. -/
theorem integral_polyakov_eq_zero (βh βv : ℝ) (o : FinLatticeSites 3 L) :
    ∫ H, polyakov o H ∂gaugeLaw L βh βv = 0 :=
  @integral_trace_windingLoop_eq_zero Z2 su2MeasurableSpace (inferInstanceAs (MeasurableMul SU2))
    su2Haar (inferInstanceAs (SigmaFinite su2Haar)) su2HaarInvariant 3 L _ _
    (fun W ↦ -∑ x, (βh * (2 - (W ⟨x, 0, 1, by decide⟩).val.trace.re) +
      βv * ((2 - (W ⟨x, 0, 2, by decide⟩).val.trace.re) +
        (2 - (W ⟨x, 1, 2, by decide⟩).val.trace.re)))) 2 o

/-- **Every absolute moment of the loop is strictly positive**, at every coupling. So the zero
average is a cancellation and the observable is not zero. -/
theorem integral_norm_polyakov_pow_pos (βh βv : ℝ) (o : FinLatticeSites 3 L) (k : ℕ) :
    0 < ∫ H, ‖polyakov o H‖ ^ k ∂gaugeLaw L βh βv := by
  have hP : Continuous fun H : Field L ↦ ‖polyakov o H‖ ^ k := (continuous_polyakov o).norm.pow k
  have hi : Integrable (fun H : Field L ↦ ‖polyakov o H‖ ^ k) (gaugeLaw L βh βv) :=
    hP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hac : (Measure.pi fun _ : LatticeLink 3 L ↦ su2Haar) ≪ gaugeLaw L βh βv := by
    refine absolutelyContinuous_tilted ?_
    by_contra h
    have h0 : gaugeLaw L βh βv = 0 := tilted_of_not_integrable h
    exact IsProbabilityMeasure.ne_zero (gaugeLaw L βh βv) h0
  have : (gaugeLaw L βh βv).IsOpenPosMeasure := hac.isOpenPosMeasure
  refine hP.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun H ↦ by positivity) (x := 1) ?_
  simp [polyakov_one]

/-- **A test on the finite-volume average cannot separate phases.** For all couplings, small and
large, the average of the loop satisfies `Confining`, and the average of its absolute value does
not. So `Confining` applied to this average is true at every coupling and carries no information on
the phase. The single-loop modulus is also positive at every coupling, so it does not separate
phases either; the usual observable is the modulus of the spatial average. -/
theorem confining_mean_every_coupling (o : FinLatticeSites 3 L) (βh βv : ℝ) :
    Confining (∫ H, polyakov o H ∂gaugeLaw L βh βv) ∧
      ¬ Confining ((∫ H, ‖polyakov o H‖ ∂gaugeLaw L βh βv : ℝ) : ℂ) := by
  refine ⟨integral_polyakov_eq_zero βh βv o, fun h ↦ ?_⟩
  have hp := integral_norm_polyakov_pow_pos βh βv o 1
  simp only [pow_one] at hp
  exact hp.ne' (Complex.ofReal_eq_zero.mp h)

end SU2

/-- The link set of every finite periodic box is finite, so the theorems above apply to each box,
for example to `L = 3`. -/
example (L : ℕ) [NeZero L] : Nonempty (Fintype (LatticeLink 3 L)) :=
  ⟨Fintype.ofInjective (fun l : LatticeLink 3 L ↦ (l.site, l.dir)) fun a b h ↦ by
    cases a; cases b; simp_all⟩

/-! ## The Wilson weight for SU(N), and SU(3) -/

section WilsonWeight

variable {n : ℕ}

private theorem su_continuousInv : ContinuousInv (Matrix.specialUnitaryGroup (Fin n) ℂ) where
  continuous_inv := continuous_induced_rng.mpr continuous_subtypeVal.star

private theorem su_topologicalGroup :
    IsTopologicalGroup (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
  { su_continuousInv with }

private theorem su_secondCountable :
    SecondCountableTopology (Matrix.specialUnitaryGroup (Fin n) ℂ) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  exact (Topology.IsInducing.subtypeVal
    (t := (Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))))
      |>.secondCountableTopology

/-- **The Wilson weight of SU(N), every `N ≥ 2`.** Put normalized Haar measure on every link of a
finite periodic box and take the weight `exp (β Σ_p Re tr U_p)`. The weight is integrable, so the
normalized law is a probability measure, and the average of the winding loop is zero at every `β`.
This is an instance of `integral_trace_windingLoop_eq_zero` in which the law is not zero. -/
theorem wilson_windingLoop_mean_eq_zero (Z : CenterZN)
    [MeasurableSpace (Matrix.specialUnitaryGroup (Fin Z.N) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin Z.N) ℂ)]
    {d N : ℕ} [NeZero N] [Fintype (LatticeLink d N)] [Fintype (LatticePlaquette d N)]
    (β : ℝ) (τ : Fin d) (x : FinLatticeSites d N) :
    let _ : IsTopologicalGroup (Matrix.specialUnitaryGroup (Fin Z.N) ℂ) := su_topologicalGroup
    let P : Measure (LatticeLink d N → Matrix.specialUnitaryGroup (Fin Z.N) ℂ) :=
      (Measure.pi fun _ ↦ Measure.haarMeasure ⊤).tilted fun U ↦ β * ∑ p, (plaquetteHolonomy
        (G := Matrix.specialUnitaryGroup (Fin Z.N) ℂ) U p).val.trace.re
    IsProbabilityMeasure P ∧ ∫ U, (windingLoop τ x U).val.trace / Z.N ∂P = 0 := by
  intro _ P
  have := su_secondCountable (n := Z.N)
  let ν : Measure (Matrix.specialUnitaryGroup (Fin Z.N) ℂ) := Measure.haarMeasure ⊤
  have hν : IsProbabilityMeasure ν := ⟨by
    simpa only [ν, TopologicalSpace.PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts
        (Matrix.specialUnitaryGroup (Fin Z.N) ℂ))))⟩
  have hc : Continuous fun U : LatticeLink d N → Matrix.specialUnitaryGroup (Fin Z.N) ℂ ↦
      β * ∑ p, (plaquetteHolonomy
        (G := Matrix.specialUnitaryGroup (Fin Z.N) ℂ) U p).val.trace.re := by
    refine continuous_const.mul (continuous_finsetSum _ fun p _ ↦ ?_)
    have h : Continuous fun U : LatticeLink d N → Matrix.specialUnitaryGroup (Fin Z.N) ℂ ↦
        plaquetteHolonomy (G := Matrix.specialUnitaryGroup (Fin Z.N) ℂ) U p := by
      simp only [plaquetteHolonomy]
      fun_prop
    exact Complex.continuous_re.comp (continuous_subtypeVal.comp h).matrix_trace
  constructor
  · exact isProbabilityMeasure_tilted
      ((Real.continuous_exp.comp hc).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  · exact integral_trace_windingLoop_eq_zero Z (ν := ν)
      (fun W ↦ β * ∑ p, (W p).val.trace.re) τ x

/-- **SU(3).** The averaged winding loop, normalized by the trace of the unit matrix, is zero for
the Wilson weight at every coupling in a four-dimensional periodic box with three sites per
direction. -/
example [MeasurableSpace (Matrix.specialUnitaryGroup (Fin Z3.N) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin Z3.N) ℂ)]
    [Fintype (LatticeLink 4 3)] [Fintype (LatticePlaquette 4 3)]
    (β : ℝ) (τ : Fin 4) (x : FinLatticeSites 4 3) :=
  wilson_windingLoop_mean_eq_zero Z3 β τ x

end WilsonWeight

end SKEFTHawking.LatticeGauge.PolyakovMean
