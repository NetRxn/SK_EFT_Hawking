import SKEFTHawking.PinPlusSpectralRealization
import SKEFTHawking.PinPlusSpinorDerivatives

/-!
# The angular operator on the polynomial spinor tower

Radially project each tangent line back to the sphere. Its normalization has
zero derivative at the origin, so the velocity is unchanged. The resulting
derivative depends only on the restricted function, even when the same function
is written as a sum of restrictions in different ways. Contracting with the
Clifford generators recovers the formal angular expression on both families.

We calculate the projected Abel limit and phase for this algebraic operator.
We do not identify the intrinsic Dirac operator, a completed spectrum, the APS
regularization or a physical field.
-/
namespace SKEFTHawking.PinPlusAngularOperator
open PinPlusSpinorDerivatives PinPlusSpinorTower PinPlusSpinorRestriction PinPlusSpectralRealization
noncomputable section

abbrev R5 := ℝ × (Fin 4 → ℝ)
abbrev C5 := ℂ × (Fin 4 → ℂ)
def dot (v w : R5) : ℝ := v.1 * w.1 + ∑ i, v.2 i * w.2 i
def complexify (w : R5) : C5 := (w.1, fun i ↦ w.2 i)

theorem dot_self (p : UnitSphere) : dot p.val p.val = 1 := by
  simpa [dot, pow_two] using p.property

def tangent (p : UnitSphere) (v : R5) : R5 := v - dot p.val v • p.val

theorem orthogonal (p : UnitSphere) (v : R5) : dot p.val (tangent p v) = 0 := by
  have he : dot p.val (tangent p v) = dot p.val v - dot p.val v * dot p.val p.val := by
    simp only [tangent, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    generalize ht : (p.val.1 * v.1 + ∑ i, p.val.2 i * v.2 i) = t
    simp only [mul_left_comm (p.val.2 _) t, ← Finset.mul_sum]
    rw [← ht]
    ring
  rw [he, dot_self, mul_one, sub_self]

def denom (w : R5) (t : ℝ) := Real.sqrt (1 + t^2 * dot w w)

theorem denom_pos (w : R5) (t : ℝ) : 0 < denom w t := by
  unfold denom dot
  simp_rw [← sq]
  positivity

def path (p : UnitSphere) (w : R5) (hw : dot p.val w = 0) (t : ℝ) : UnitSphere :=
  ⟨((p.val.1 + t*w.1) / denom w t, fun i ↦ (p.val.2 i + t*w.2 i) / denom w t), by
    have hp := (denom_pos w t).ne'
    change ((p.val.1 + t*w.1) / denom w t)^2 +
      ∑ i, ((p.val.2 i + t*w.2 i) / denom w t)^2 = 1
    simp_rw [div_pow, ← Finset.sum_div, ← add_div]
    rw [div_eq_one_iff_eq (pow_ne_zero 2 hp), denom, Real.sq_sqrt
      (Real.sqrt_pos.mp (denom_pos w t)).le]
    have he (a b : ℝ) : (a + t*b)^2 = a^2 + (2*t)*(a*b) + t^2*(b*b) := by ring
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold dot at hw ⊢
    linear_combination p.property + 2*t*hw⟩

theorem path_zero (p : UnitSphere) (w : R5) (hw : dot p.val w = 0) :
    path p w hw 0 = p := by
  ext <;> simp [path, denom]

theorem velocity (p : UnitSphere) (w : R5) (hw : dot p.val w = 0) :
    HasDerivAt (fun t ↦ coords (path p w hw t)) (complexify w) 0 := by
  have h : HasDerivAt (denom w) 0 0 := by
    unfold denom
    simpa using ((((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (dot w w)).const_add
      1).sqrt (by norm_num)
  have hd (a b : ℝ) : HasDerivAt (fun t ↦ ((a + t*b) / denom w t : ℝ) : ℝ → ℂ) (b : ℂ) 0 := by
    have h0 : denom w 0 = 1 := by simp [denom]
    simpa [h0] using (((((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a).div h
      (by simp [h0])).ofReal_comp)
  exact (hd _ _).prodMk (hasDerivAt_pi.mpr fun i ↦ hd (p.val.2 i) (w.2 i))

def curve (p : UnitSphere) (v : R5) : ℝ → UnitSphere :=
  path p (tangent p v) (orthogonal p v)

def diff (f : UnitSphere → Spinor) (p : UnitSphere) (v : R5) :=
  deriv (fun t ↦ f (curve p v t)) 0

/-- Each ambient coordinate direction is projected onto the tangent plane before
differentiating. This formula depends only on values on the sphere. -/
def angular (f : UnitSphere → Spinor) (p : UnitSphere) : Spinor :=
  clifford (coords p) (normalGenerator (diff f p (1,0)) +
    ∑ i, tangentGenerator i (diff f p (0, Pi.single i 1))) - (2 : ℂ) • f p

def represents (f : UnitSphere → Spinor) (p : UnitSphere) (j : Jet) : Prop :=
  j.value = f p ∧ ∀ v, HasDerivAt (fun t ↦ f (curve p v t))
    (direction j (complexify (tangent p v))) 0

theorem sphere_rep (n : ℕ) (u : solutions diracMatrices n) (p : UnitSphere) :
    represents (mode (false,n) u) p (polynomialJet (coords p) n u.val) := by
  refine ⟨polynomialJet_value n (coords p) u.val, fun v ↦ ?_⟩
  have h := eval_deriv n u.val (velocity p _ (orthogonal p v))
  simp only [path_zero] at h
  exact h

theorem radial_rep (n : ℕ) (u : solutions diracMatrices n) (p : UnitSphere) :
    represents (mode (true,n) u) p ((polynomialJet (coords p) n u.val).radial (coords p)) := by
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Jet.radial, polynomialJet_value]
    rfl
  · have h := radial_deriv n u.val (velocity p _ (orthogonal p v))
    simp only [path_zero] at h
    exact h

private theorem projected (p : UnitSphere) (v : R5) (j : Jet) :
    direction j (complexify (tangent p v)) =
      direction j (complexify v) - (dot p.val v : ℂ) • j.euler (coords p) := by
  simp only [direction, complexify, tangent, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_mul, sub_smul, Finset.sum_sub_distrib, Jet.euler, coords, smul_add,
    Finset.smul_sum, mul_smul]
  abel


/-- The tangential contraction uses only values along sphere curves. -/
def contraction (f : UnitSphere → Spinor) (p : UnitSphere) : Spinor :=
  normalGenerator (diff f p (1,0)) +
    ∑ i, tangentGenerator i (diff f p (0, Pi.single i 1))

theorem contraction_eq {f : UnitSphere → Spinor} {p : UnitSphere} {j : Jet}
    (h : represents f p j) :
    contraction f p = j.flat - clifford (coords p) (j.euler (coords p)) := by
  have h0 : diff f p (1,0) = j.dt - (coords p).1 • j.euler (coords p) := by
    rw [diff, (h.2 _).deriv, projected]
    simp [direction, dot, complexify, coords]
  have hi (i : Fin 4) : diff f p (0, Pi.single i 1) =
      j.dx i - (coords p).2 i • j.euler (coords p) := by
    rw [diff, (h.2 _).deriv, projected]
    simp [direction, dot, complexify, coords, Pi.single_apply, ite_smul]
  have hc (x : Spinor) : clifford (coords p) x = (coords p).1 • normalGenerator x +
      ∑ i, (coords p).2 i • tangentGenerator i x := by
    rw [clifford_decompose]
    simp
  unfold contraction
  simp_rw [h0, hi, map_sub, map_smul, Finset.sum_sub_distrib]
  rw [sub_add_sub_comm, ← hc]
  rfl

theorem angular_eq {f : UnitSphere → Spinor} {p : UnitSphere} {j : Jet}
    (h : represents f p j) : angular f p = j.angular (coords p) := by
  change clifford (coords p) (contraction f p) - (2 : ℂ) • f p = _
  rw [contraction_eq h, map_sub, clifford_involutive p, ← h.1]
  rfl

def radialField (f : UnitSphere → Spinor) (p : UnitSphere) : Spinor :=
  clifford (coords p) (f p)

theorem represents_radial {f : UnitSphere → Spinor} {p : UnitSphere} {j : Jet}
    (h : represents f p j) : represents (radialField f) p (j.radial (coords p)) := by
  refine ⟨by rw [Jet.radial,h.1]; rfl, fun v ↦ ?_⟩
  rw [direction_radial, h.1]
  let B := (clifford.restrictScalars₁₂ ℝ ℝ).toContinuousBilinearMap
  have ha := (B.hasFDerivAt.comp_hasDerivAt 0 (velocity p _ (orthogonal p v))).clm_apply (h.2 v)
  simp only [Function.comp_apply, curve, path_zero] at ha
  exact ha

/-- Antisymmetrize the tangential derivative with radial Clifford multiplication.
The zero-order correction follows from the product rule in dimension five. -/
theorem angular_commutator {f : UnitSphere → Spinor} {p : UnitSphere} {j : Jet}
    (h : represents f p j) :
    angular f p = (1/2 : ℂ) • (clifford (coords p) (contraction f p) -
      contraction (radialField f) p) := by
  rw [angular_eq h, contraction_eq h, contraction_eq (represents_radial h),
    Jet.angular, Jet.euler_radial, map_sub, map_add, clifford_involutive p,
    clifford_involutive p,
    eq_sub_of_add_eq (Jet.flat_radial (coords p) j)]
  module

/-- Finite sums of both mode families admit ambient jets at every point. -/
theorem tower_rep {f : UnitSphere → Spinor} (hf : f ∈ tower) (p : UnitSphere) :
    ∃ j, represents f p j := by
  refine Submodule.iSup_induction (fun i ↦ LinearMap.range (mode i))
    (motive := fun g ↦ ∃ j, represents g p j) hf ?_ ?_ ?_
  · rintro ⟨b,n⟩ _ ⟨u,rfl⟩
    cases b
    · exact ⟨_, sphere_rep n u p⟩
    · exact ⟨_, radial_rep n u p⟩
  · refine ⟨⟨0,0,fun _ ↦ 0⟩,rfl,fun v ↦ ?_⟩
    simpa [direction] using (hasDerivAt_const (0 : ℝ) (0 : Spinor))
  · rintro f g ⟨j,h⟩ ⟨k,h'⟩
    refine ⟨⟨j.value + k.value, j.dt + k.dt, fun i ↦ j.dx i + k.dx i⟩,
      congrArg₂ (· + ·) h.1 h'.1, fun v ↦ ?_⟩
    simp only [direction, smul_add, Finset.sum_add_distrib]
    rw [add_add_add_comm]
    exact (h.2 v).add (h'.2 v)

theorem tower_commutator {f : UnitSphere → Spinor} (hf : f ∈ tower) (p : UnitSphere) :
    angular f p = (1/2 : ℂ) • (clifford (coords p) (contraction f p) -
      contraction (radialField f) p) := by
  obtain ⟨_,h⟩ := tower_rep hf p
  exact angular_commutator h

private def Regular (f : UnitSphere → Spinor) : Prop :=
  ∀ p v, DifferentiableAt ℝ (fun t ↦ f (curve p v t)) 0

private theorem regular {f : UnitSphere → Spinor} (hf : f ∈ tower) : Regular f := by
  intro p v
  obtain ⟨_,h⟩ := tower_rep hf p
  exact (h.2 v).differentiableAt

private theorem angular_add {f g : UnitSphere → Spinor} (hf : f ∈ tower) (hg : g ∈ tower) :
    angular (f + g) = angular f + angular g := by
  have h (p : UnitSphere) (v : R5) : diff (f + g) p v = diff f p v + diff g p v :=
    ((regular hf p v).hasDerivAt.add (regular hg p v).hasDerivAt).deriv
  funext p
  simp only [angular, h, map_add, Finset.sum_add_distrib, Pi.add_apply, smul_add]
  abel

private theorem angular_smul {f : UnitSphere → Spinor} (hf : f ∈ tower) (c : ℂ) :
    angular (c • f) = c • angular f := by
  have h (p : UnitSphere) (v : R5) : diff (c • f) p v = c • diff f p v :=
    ((regular hf p v).hasDerivAt.const_smul c).deriv
  funext p
  simp only [angular, h, map_smul, ← Finset.smul_sum, Pi.smul_apply, ← smul_add, smul_sub,
    smul_comm (2 : ℂ) c]

theorem angular_mode (i : Bool × ℕ) (u : solutions diracMatrices i.2) :
    angular (mode i u) = frequency i • mode i u := by
  rcases i with ⟨b,n⟩
  funext p
  cases b
  · exact (angular_eq (sphere_rep n u p)).trans (angular_pair n u p).1
  · exact (angular_eq (radial_rep n u p)).trans (angular_pair n u p).2

theorem angular_mem {f : UnitSphere → Spinor} (hf : f ∈ tower) : angular f ∈ tower := by
  refine Submodule.iSup_induction (fun i ↦ LinearMap.range (mode i))
    (motive := fun v ↦ v ∈ tower ∧ angular v ∈ tower) hf ?_ ?_ ?_ |>.2
  · rintro i _ ⟨u,rfl⟩
    rw [angular_mode]
    exact ⟨(embed i u).property, tower.smul_mem _ (embed i u).property⟩
  · have h := angular_smul (tower.zero_mem) 0
    rw [zero_smul, zero_smul] at h
    exact ⟨tower.zero_mem, h.symm ▸ tower.zero_mem⟩
  · rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    rw [angular_add hf hg]
    exact ⟨tower.add_mem hf hg, tower.add_mem hf' hg'⟩

/-- A single operator on actual sphere functions, independent of polynomial presentation. -/
def operator : Module.End ℂ tower where
  toFun f := ⟨angular f.val, angular_mem f.property⟩
  map_add' f g := Subtype.ext (angular_add f.property g.property)
  map_smul' c f := Subtype.ext (angular_smul f.property c)

theorem implements : ImplementsAngular operator :=
  fun n u p ↦ ⟨angular_eq (sphere_rep n u p), angular_eq (radial_rep n u p)⟩

open scoped Topology
/-- The Abel limit on the restricted solution tower. This is an algebraic mode count.
No completeness of the spectrum in an analytic function space is asserted. -/
theorem abel_limit (l : PinPlusSpectralResponse.Lift) :
    Filter.Tendsto (fun r : ℝ ↦ ∑' n : ℕ, imbalance operator l n * r ^ (n + 2))
      (𝓝[<] 1) (𝓝 ((l.firstSign : ℝ) / 4)) :=
  tendsto_imbalance operator implements l

/-- No further eigenvalues occur in the algebraic span. -/
theorem no_extra {a : ℂ} (ha : a ∉ Set.range frequency) :
    Module.End.eigenspace operator a = ⊥ := by
  have hd := operator.eigenspaces_iSupIndep.disjoint_biSup ha
  have ht : (⨆ b ∈ Set.range frequency, Module.End.eigenspace operator b) = ⊤ := by
    apply top_unique
    rw [← embed_span]
    refine iSup_le fun i ↦ le_iSup₂_of_le (frequency i) (Set.mem_range_self i) ?_
    rintro _ ⟨u,rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (Subtype.ext (angular_mode i u))
  rw [ht] at hd
  simpa using hd

/-- Form the exponential directly from the operator's projected multiplicities,
using the unreduced convention of PinPlusSpectralResponse. -/
def phase (l : PinPlusSpectralResponse.Lift) : ℂ :=
  let eta := Filter.limUnder (𝓝[<] (1 : ℝ))
    (fun r ↦ ∑' n : ℕ, imbalance operator l n * r ^ (n + 2))
  Complex.exp (-(Real.pi : ℂ) * Complex.I * (eta : ℂ) / 2)

theorem phase_eq (l : PinPlusSpectralResponse.Lift) :
    phase l = PinPlusSpectralResponse.oneFieldPhase l := by
  unfold phase PinPlusSpectralResponse.oneFieldPhase
  rw [(abel_limit l).limUnder_eq, PinPlusSpectralResponse.abelEta_eq]

theorem phase_order (l : PinPlusSpectralResponse.Lift) : orderOf (phase l) = 16 := by
  rw [phase_eq, PinPlusSpectralResponse.oneFieldPhase_order]

open Module Module.End in
/-- Point spectrum on the finite-sum tower only. -/
theorem eigenvalue_iff (a : ℂ) : operator.HasEigenvalue a ↔ a ∈ Set.range frequency := by
  rw [hasEigenvalue_iff]
  constructor
  · exact fun h ↦ Classical.byContradiction fun hn ↦ h (no_extra hn)
  · rintro ⟨i, rfl⟩ hz
    have he := eigenspace_eq operator implements i
    rw [hz, Submodule.map_bot] at he
    have hinj : Function.Injective (mode i) := by
      rcases i with ⟨b,n⟩
      cases b
      · exact sphereRestriction_injective diracMatrices n
      · exact radialRestriction_injective diracMatrices n
    have h := LinearMap.finrank_range_of_inj hinj
    rw [← he, finrank_bot, finrank_solutions] at h
    exact (Nat.mul_pos (by decide : 0 < 4) (Nat.choose_pos (by omega : 3 ≤ i.2 + 3))).ne' h.symm

end
end SKEFTHawking.PinPlusAngularOperator
