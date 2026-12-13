import SKEFTHawking.PinPlusLowestModes

/-!
# Hypersurface Clifford contraction on the unit four-sphere

Compare Hijazi, Montiel and Zhang, arXiv:math/0012262, p. 3, (6)-(8).
They use the inward normal. Reversing it changes the signs of the
hypersurface symbol and the Dirac operator together. Here we use
outward unit normal p, shape operator -id and ambient Clifford
multiplication iΓ, where Γ denotes the positive-square matrices. For a tangent
vector v, the product (iΓ(v))(iΓ(p)) equals c(v) = Γ(p)Γ(v). Thus the
connection correction in this convention is +c(v)/2.
This is a coordinate calculation in the restricted ambient spinor model,
not a construction of the intrinsic spin bundle or the analytic domain.
-/
namespace SKEFTHawking.PinPlusSymbol
open PinPlusSpectralRealization PinPlusSpinorDerivatives PinPlusSpinorRestriction PinPlusSpinorTower PinPlusAngularOperator
noncomputable section

theorem symbol_square (p : UnitSphere) (w : R5) (v : Spinor) :
    symbol p w (symbol p w v) =
    (((dot p.val w : ℂ)^2 - (dot w w : ℂ))) • v := by
  have hanti := clifford_anticomm (complexify w) (coords p) (clifford (complexify w) v)
  have he : (complexify w).1 * (coords p).1 + ∑ i, (complexify w).2 i * (coords p).2 i =
      (dot p.val w : ℂ) := by simp [complexify,coords,dot,mul_comm]
  have hw : (complexify w).1 ^ 2 + ∑ i, (complexify w).2 i ^ 2 = (dot w w : ℂ) := by
    simp [complexify,dot,pow_two]
  rw [he] at hanti
  rw [symbol_eq, symbol_eq, map_sub, map_smul, eq_sub_of_add_eq hanti,
    clifford_square, hw, map_sub, map_sub, map_smul, map_smul, map_smul, clifford_involutive p]
  simp only [map_smul]
  module

def covariant (f : UnitSphere → Spinor) (p : UnitSphere) (w : R5) :=
  diff f p w + (1/2 : ℂ) • symbol p w (f p)

def contracted (f : UnitSphere → Spinor) (p : UnitSphere) :=
  symbol p (1,0) (covariant f p (1,0)) + ∑ i : Fin 4,
    symbol p (0,Pi.single i 1) (covariant f p (0,Pi.single i 1))

private theorem covariant_term (f : UnitSphere → Spinor) (p : UnitSphere) (w : R5) :
    symbol p w (covariant f p w) =
      clifford (coords p) (clifford (complexify w) (diff f p w)) -
      (dot p.val w : ℂ) • diff f p w +
      (1/2 : ℂ) • (((dot p.val w : ℂ)^2 - (dot w w : ℂ)) • f p) := by
  have he : symbol p w (covariant f p w) =
      symbol p w (diff f p w) + (1/2 : ℂ) • symbol p w (symbol p w (f p)) := by
    simp only [covariant, symbol, map_add, map_smul]
  rw [he, symbol_square, symbol_eq]

private theorem no_radial {f : UnitSphere → Spinor} {p : UnitSphere} {j : Jet}
    (h : represents f p j) :
    (coords p).1 • diff f p (1,0) +
      ∑ i, (coords p).2 i • diff f p (0,Pi.single i 1) = 0 := by
  have hproj (v : R5) : direction j (complexify (tangent p v)) =
      direction j (complexify v) - (dot p.val v : ℂ) • j.euler (coords p) := by
    simp only [direction, complexify, tangent, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul, sub_smul, Finset.sum_sub_distrib, Jet.euler, coords, smul_add,
      Finset.smul_sum, mul_smul]
    abel
  have h0 : diff f p (1,0) = j.dt - (coords p).1 • j.euler (coords p) := by
    rw [diff, (h.2 _).deriv,hproj]
    simp [direction, dot, complexify, coords]
  have hi (i : Fin 4) : diff f p (0, Pi.single i 1) =
      j.dx i - (coords p).2 i • j.euler (coords p) := by
    rw [diff, (h.2 _).deriv,hproj]
    simp [direction, dot, complexify, coords, Pi.single_apply, ite_smul]
  have hu : (coords p).1 ^ 2 + ∑ i, (coords p).2 i ^ 2 = 1 := by
    simpa [coords,dot,pow_two] using congrArg (fun a : ℝ ↦ (a : ℂ)) (dot_self p)
  simp_rw [h0,hi,smul_sub,smul_smul,← pow_two,Finset.sum_sub_distrib,← Finset.sum_smul]
  rw [sub_add_sub_comm, ← add_smul, hu, one_smul]
  exact sub_self _

theorem contracted_eq {f : UnitSphere → Spinor} {p : UnitSphere} {j : Jet}
    (h : represents f p j) : contracted f p = angular f p := by
  have hu : (coords p).1 ^ 2 + ∑ i, (coords p).2 i ^ 2 = 1 := by
    simpa [coords,dot,pow_two] using congrArg (fun a : ℝ ↦ (a : ℂ)) (dot_self p)
  have h0 : (dot p.val (1,0) : ℂ) = (coords p).1 := by simp [dot,coords]
  have hi (i : Fin 4) : (dot p.val (0,Pi.single i 1) : ℂ) = (coords p).2 i := by
    simp [dot,coords,Pi.single_apply]
  have he (i : Fin 4) : dot (0,Pi.single i 1) (0,Pi.single i 1) = 1 := by
    simp [dot,Pi.single_apply]
  have hn : dot (1,0) (1,0) = 1 := by simp [dot]
  have ht (i : Fin 4) : clifford (complexify (0,Pi.single i 1)) = tangentGenerator i := by
    have : complexify (0,Pi.single i 1) = (0,Pi.single i 1) := by
      ext <;> simp [complexify,Pi.single_apply,apply_ite Complex.ofReal]
    rw [this]; rfl
  have ht₀ : clifford (complexify (1,0)) = normalGenerator.toLinearMap := by
    rw [show complexify (1,0) = (1,0) by ext <;> simp [complexify]]; rfl
  unfold contracted
  simp_rw [covariant_term,h0,hi,he,hn,ht,ht₀,Complex.ofReal_one,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.smul_sum,← Finset.sum_smul]
  rw [add_add_add_comm, sub_add_sub_comm, no_radial h, sub_zero,
    ← map_sum, ← map_add, ← smul_add, ← add_smul]
  rw [Finset.sum_sub_distrib,sub_add_sub_comm, hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  unfold angular
  norm_num
  module

theorem contracted_on_tower (f : tower) (p : UnitSphere) :
    contracted f.val p = (operator f).val p := by
  obtain ⟨j,hj⟩ := tower_rep f.property p
  exact contracted_eq hj

/-- Differential of the symbol for a projected constant ambient vector y.
The argument w is tangent at p. -/
def symbolVariation (w y : R5) (v : Spinor) :=
  clifford (complexify w) (clifford (complexify y) v) - (dot w y : ℂ) • v

private theorem interchange (p : UnitSphere) (w : R5) (v : Spinor) :
    clifford (complexify w) (clifford (coords p) v) =
    (2 * (dot p.val w : ℂ)) • v - clifford (coords p) (clifford (complexify w) v) := by
  have he : (complexify w).1 * (coords p).1 + ∑ i, (complexify w).2 i * (coords p).2 i =
      (dot p.val w : ℂ) := by simp [complexify,coords,dot,mul_comm]
  rw [eq_sub_of_add_eq (clifford_anticomm (complexify w) (coords p) v),he]

theorem connection_symbol (p : UnitSphere) (w y : R5) (hw : dot p.val w = 0) (v : Spinor) :
    symbolVariation w y v +
      (1/2 : ℂ) • (symbol p w (symbol p y v) - symbol p y (symbol p w v)) =
        -(dot p.val y : ℂ) • symbol p w v := by
  have he : (complexify y).1 * (complexify w).1 +
        ∑ i, (complexify y).2 i * (complexify w).2 i = (dot w y : ℂ) := by
    simp [complexify,dot,mul_comm]
  simp only [symbol_eq, symbolVariation, map_sub, map_smul, interchange,
    clifford_involutive p _, hw, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
  rw [eq_sub_of_add_eq (clifford_anticomm (complexify y) (complexify w) v), he]
  rw [map_zero]
  module

theorem variation_deriv (p : UnitSphere) (w y : R5) (hw : dot p.val w = 0) (v : Spinor) :
    HasDerivAt (fun t ↦ symbol (path p w hw t) y v) (symbolVariation w y v) 0 := by
  let D : C5 →ₗ[ℝ] Spinor :=
    { toFun := fun z ↦ clifford z (clifford (complexify y) v) -
        (z.1 * (y.1 : ℂ) + ∑ i, z.2 i * (y.2 i : ℂ)) • v
      map_add' := by
        intro a b
        simp only [map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          add_mul, Finset.sum_add_distrib, add_smul]
        abel
      map_smul' := by
        intro a z
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          show clifford (a • z) = a • clifford z from (clifford.restrictScalars ℝ).map_smul a z,
          LinearMap.smul_apply, smul_sub, smul_mul_assoc,
          ← Finset.smul_sum, ← smul_add, smul_assoc] }
  have h := D.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (velocity p w hw)
  change HasDerivAt (fun t ↦ D (coords (path p w hw t))) (D (complexify w)) 0 at h
  simpa only [symbol_eq, D, LinearMap.coe_mk, AddHom.coe_mk, coords, complexify, symbolVariation,
    dot, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum] using h

private theorem path_velocity (p : UnitSphere) (w : R5) (hw : dot p.val w = 0) :
    HasDerivAt (fun t ↦ (path p w hw t).val) w 0 := by
  let R : C5 →ₗ[ℝ] R5 :=
    { toFun := fun z ↦ (z.1.re,fun i ↦ (z.2 i).re)
      map_add' := by intros; ext <;> simp
      map_smul' := by intros; ext <;> simp [Complex.real_smul] }
  have h := R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (velocity p w hw)
  change HasDerivAt (fun t ↦ R (coords (path p w hw t))) (R (complexify w)) 0 at h
  simpa [R, coords, complexify] using h

/-- Project the ordinary derivative of the projected constant tangent field. -/
theorem projected_velocity (p : UnitSphere) (w y : R5) (hw : dot p.val w = 0) :
    tangent p (deriv (fun t ↦ tangent (path p w hw t) y) 0) =
      -(dot p.val y) • w := by
  let ell : R5 →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ dot z y
      map_add' := by
        intro a b
        simp [dot,add_mul,Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro a b
        simp [dot,mul_add,mul_assoc,Finset.mul_sum] }
  have hv := path_velocity p w hw
  have hu : HasDerivAt (fun t ↦ dot (path p w hw t).val y) (dot w y) 0 :=
    ell.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hv
  have h := (hasDerivAt_const (0 : ℝ) y).sub (hu.smul hv)
  change HasDerivAt (fun t ↦ tangent (path p w hw t) y) _ _ at h
  rw [h.deriv, path_zero]
  have lin (a : ℝ) (x : R5) : dot p.val (a • x) = a * dot p.val x := by
    simp [dot, mul_add, Finset.mul_sum, mul_left_comm]
  have add (a b : R5) : dot p.val (a+b) = dot p.val a + dot p.val b := by
    simp [dot,mul_add,Finset.sum_add_distrib];ring
  have neg (a : R5) : dot p.val (-a) = -dot p.val a := by
    simpa using lin (-1) a
  rw [zero_sub,tangent,neg,add,lin,lin,hw,dot_self]
  module
/-- The projected connection on tangent fields agrees with the spin connection
on the projected generators, using the two derivatives along the same path. -/
theorem compatible_on_generators (p : UnitSphere) (w y : R5)
    (hw : dot p.val w = 0) (v : Spinor) :
    deriv (fun t ↦ symbol (path p w hw t) y v) 0 +
      (1/2 : ℂ) • (symbol p w (symbol p y v) - symbol p y (symbol p w v)) =
      symbol p (tangent p (deriv (fun t ↦ tangent (path p w hw t) y) 0)) v := by
  rw [(variation_deriv p w y hw v).deriv, connection_symbol p w y hw,
    projected_velocity p w y hw]
  have hs : complexify (-dot p.val y • w) = -(dot p.val y : ℂ) • complexify w := by
    ext <;> simp [complexify]
  have ho : dot p.val (-dot p.val y • w) = 0 := by
    calc
      _ = -dot p.val y * dot p.val w := by simp [dot, mul_add, Finset.mul_sum, mul_left_comm]
      _ = 0 := by rw [hw, mul_zero]
  rw [symbol_eq, symbol_eq, hw, ho, hs, map_smul, LinearMap.smul_apply, map_smul]
  simp

def pairing (u v : Spinor) : ℂ := ∑ i, star (u i) * v i

private theorem ambient_hermitian (x : R5) (u v : Spinor) :
    pairing (clifford (complexify x) u) v = pairing u (clifford (complexify x) v) := by
  let t : ℂ := x.1
  let a : ℂ := (x.2 3 : ℂ) - Complex.I * x.2 2
  let b : ℂ := -(x.2 1 : ℂ) - Complex.I * x.2 0
  let c : ℂ := (x.2 1 : ℂ) - Complex.I * x.2 0
  let d : ℂ := (x.2 3 : ℂ) + Complex.I * x.2 2
  have act (s : Spinor) : clifford (complexify x) s =
      ![t * s 0 + a * s 2 + b * s 3, t * s 1 + c * s 2 + d * s 3,
        d * s 0 - b * s 1 - t * s 2, a * s 1 - c * s 0 - t * s 3] := rfl
  rw [act,act]
  simp [pairing,Fin.sum_univ_four, Matrix.cons_val,t,a,b,c,d]
  ring

theorem symbol_skew (p : UnitSphere) (w : R5) (u v : Spinor) :
    pairing (symbol p w u) v + pairing u (symbol p w v) = 0 := by
  have a := interchange p (tangent p w) v
  rw [orthogonal] at a
  have h : coords p = complexify p.val := rfl
  unfold symbol
  rw [h, ambient_hermitian, ambient_hermitian, ← h, a]
  simp [pairing]

theorem covariant_metric (f g : UnitSphere → Spinor) (p : UnitSphere) (w : R5) :
    pairing (covariant f p w) (g p) + pairing (f p) (covariant g p w) =
    pairing (diff f p w) (g p) + pairing (f p) (diff g p w) := by
  have h := symbol_skew p w (f p) (g p)
  simp only [covariant, pairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    star_add, star_mul, add_mul, mul_add, Finset.sum_add_distrib] at h ⊢
  simp only [star_div₀, star_one, star_ofNat, mul_comm _ ((1:ℂ) / 2), mul_left_comm _ ((1:ℂ) / 2),
    mul_assoc, ← Finset.mul_sum]
  linear_combination (1/2 : ℂ) * h

/-- Compatibility with the standard Hermitian form, along the actual projected curves. -/
theorem metric_rule (f g : tower) (p : UnitSphere) (w : R5) :
    HasDerivAt (fun t ↦ pairing (f.val (curve p w t)) (g.val (curve p w t)))
      (pairing (covariant f.val p w) (g.val p) + pairing (f.val p) (covariant g.val p w)) 0 := by
  rw [covariant_metric]
  have h (u : tower) (i : Fin 4) :
      HasDerivAt (fun t ↦ u.val (curve p w t) i) (diff u.val p w i) 0 := by
    obtain ⟨j,hj⟩ := tower_rep u.property p
    rw [diff, (hj.2 w).deriv]
    exact (hasDerivAt_pi.mp (hj.2 w)) i
  have h0 : curve p w 0 = p := path_zero _ _ _
  unfold pairing
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  simpa [h0] using! ((h f i).star.mul (h g i))

private theorem varying_spinor (p : UnitSphere) (w y : R5) (hw : dot p.val w = 0)
    (f : ℝ → Spinor) (u : Spinor) (hf : HasDerivAt f u 0) :
    HasDerivAt (fun t ↦ symbol (path p w hw t) y (f t))
      (symbol p y u + symbolVariation w y (f 0)) 0 := by
  let e (i : Fin 4) : Spinor := Pi.single i 1
  have decomp (v : Spinor) : ∑ i, v i • e i = v := by
    ext j
    simp [e, Finset.sum_apply, Pi.single_apply]
  have h (i : Fin 4) := (hasDerivAt_pi.mp hf i).smul (variation_deriv p w y hw (e i))
  have k := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ h i)
  change HasDerivAt (fun t ↦ ∑ i, (f t i) • symbol (path p w hw t) y (e i)) _ _ at k
  simp only [path_zero, Finset.sum_add_distrib, symbol, symbolVariation,
    ← map_smul, ← map_sum, smul_sub, Finset.sum_sub_distrib, smul_comm (f 0 _) (dot w y : ℂ), ← Finset.smul_sum,
    decomp] at k
  rw [add_comm]
  exact k

/-- The Clifford connection product rule on tower spinors and the projected
constant tangent fields, differentiated along the same sphere curves. -/
theorem clifford_product (f : tower) (p : UnitSphere) (w y : R5) :
    covariant (fun q ↦ symbol q y (f.val q)) p w =
      symbol p (tangent p (deriv (fun t ↦ tangent (curve p w t) y) 0)) (f.val p) +
        symbol p y (covariant f.val p w) := by
  have hd : HasDerivAt (fun t ↦ f.val (curve p w t)) (diff f.val p w) 0 := by
    obtain ⟨j,hj⟩ := tower_rep f.property p
    rw [diff, (hj.2 w).deriv]
    exact hj.2 w
  have h0 : curve p w 0 = p := path_zero _ _ _
  have h := varying_spinor p (tangent p w) y (orthogonal p w) _ _ hd
  have he : symbol p (tangent p w) = symbol p w := by
    have ht : tangent p (tangent p w) = tangent p w := by
      rw [tangent, orthogonal, zero_smul, sub_zero]
    funext v
    rw [symbol, ht, symbol]
  have hc := compatible_on_generators p (tangent p w) y (orthogonal p w) (f.val p)
  rw [(variation_deriv p _ y (orthogonal p w) _).deriv, he] at hc
  rw [h0] at h
  unfold covariant
  rw [show diff (fun q ↦ symbol q y (f.val q)) p w = _ from h.deriv, curve, ← hc]
  simp only [symbol,map_add,map_smul]
  module

/-- The connection term in the restricted ambient trivialization. -/
def correction (p : UnitSphere) (w : R5) : Module.End ℂ Spinor :=
  (1/2 : ℂ) • (clifford (coords p) * clifford (complexify (tangent p w)))

theorem correction_apply (p : UnitSphere) (w : R5) (v : Spinor) :
    correction p w v = (1/2 : ℂ) • symbol p w v := rfl

theorem trace_correction (p : UnitSphere) (w : R5) :
    LinearMap.trace ℂ Spinor (correction p w) = 0 := by
  have h : clifford (complexify (tangent p w)) * clifford (coords p) =
      -(clifford (coords p) * clifford (complexify (tangent p w))) := by
    apply LinearMap.ext
    intro v
    rw [Module.End.mul_apply, LinearMap.neg_apply, Module.End.mul_apply,
      interchange, orthogonal, Complex.ofReal_zero, mul_zero, zero_smul, zero_sub]
  have h' := LinearMap.trace_mul_comm ℂ (clifford (coords p)) (clifford (complexify (tangent p w)))
  rw [h,map_neg] at h'
  rw [correction, map_smul, smul_eq_mul]
  linear_combination h' / 4

/-- Compatibility fixes the traceless connection coefficient in this gauge.
The trace condition excludes an added scalar one-form. -/
theorem unique_correction (p : UnitSphere) (w : R5) (hw : dot p.val w = 0)
    (A : Module.End ℂ Spinor) (ht : LinearMap.trace ℂ Spinor A = 0)
    (hc : ∀ y v, symbolVariation w y v + (A (symbol p y v) - symbol p y (A v)) =
      -(dot p.val y : ℂ) • symbol p w v) :
    A = correction p w := by
  have comm (y : R5) (v : Spinor) :
      (A - correction p w) (symbol (antipode p) (-y) v) =
        symbol p y ((A - correction p w) v) := by
    have he := add_left_cancel ((hc y v).trans (connection_symbol p w y hw v).symm)
    rw [deck_symbol, LinearMap.sub_apply, LinearMap.sub_apply, correction_apply,
      correction_apply]
    simp only [symbol, map_sub, map_smul] at he ⊢
    linear_combination (norm := module) he
  obtain ⟨c,hc'⟩ := fibre_scalar p _ comm
  have he : A - correction p w = c • (1 : Module.End ℂ Spinor) := LinearMap.ext hc'
  have hz := congrArg (LinearMap.trace ℂ Spinor) he
  rw [map_sub,ht,trace_correction,sub_zero,map_smul,LinearMap.trace_one] at hz
  have h0 : c = 0 := by simpa [Spinor,Module.finrank_pi] using hz.symm
  rw [h0,zero_smul] at he
  exact sub_eq_zero.mp he

/-- Uniqueness with the compatibility hypothesis stated using the derivatives
of the symbol and the projected constant tangent fields themselves. -/
theorem unique_from_derivatives (p : UnitSphere) (w : R5) (hw : dot p.val w = 0)
    (A : Module.End ℂ Spinor) (ht : LinearMap.trace ℂ Spinor A = 0)
    (hc : ∀ y v, deriv (fun t ↦ symbol (path p w hw t) y v) 0 +
      (A (symbol p y v) - symbol p y (A v)) =
      symbol p (tangent p (deriv (fun t ↦ tangent (path p w hw t) y) 0)) v) :
    A = correction p w := by
  apply unique_correction p w hw A ht
  intro y v
  have h := (hc y v).trans (compatible_on_generators p w y hw v).symm
  rw [add_left_cancel h, connection_symbol p w y hw]

private abbrev Five := Option (Fin 4)

private def axis : Five → R5
  | none => (1,0)
  | some i => (0,Pi.single i 1)

private def component (x : R5) : Five → ℝ
  | none => x.1
  | some i => x.2 i

private theorem reconstruction (x : R5) :
    ∑ i, component x i • axis i = x := by
  ext <;> simp [Fintype.sum_option, component, axis, Prod.fst_sum,
    Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

private theorem rotate_frame (b : Five → R5)
    (ho : ∀ i j, dot (b i) (b j) = if i = j then 1 else 0)
    (B : R5 →ₗ[ℝ] R5 →ₗ[ℝ] Spinor) :
    ∑ i, B (b i) (b i) = ∑ i, B (axis i) (axis i) := by
  let M : Matrix Five Five ℝ := Matrix.of fun i j ↦ component (b i) j
  have hm : M * M.transpose = 1 := by
    ext i j
    simpa [Matrix.mul_apply, M, Fintype.sum_option, component, Matrix.one_apply, dot] using ho i j
  have hn : M.transpose * M = 1 := mul_eq_one_comm.mp hm
  have inv (i : Five) : ∑ j, M j i • b j = axis i := by
    calc
      _ = ∑ j, M j i • ∑ k, M j k • axis k := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show (∑ k, M j k • axis k) = b j from reconstruction (b j)]
      _ = ∑ k, (M.transpose * M) i k • axis k := by
        simp_rw [Finset.smul_sum, smul_smul, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_smul]
        rw [Finset.sum_comm]
      _ = _ := by simp [hn, Matrix.one_apply, ite_smul]
  calc
    _ = ∑ j, ∑ i, B (axis i) (M j i • b j) := by
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => arg 1; arg 2; rw [← reconstruction (b j)]
      simp [M, LinearMap.sum_apply]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← map_sum,inv]

private def projectC (p : UnitSphere) : R5 →ₗ[ℝ] C5 where
  toFun x := complexify (tangent p x)
  map_add' x y := by
    have he : dot p.val (x+y) = dot p.val x + dot p.val y := by
      simp [dot,mul_add,Finset.sum_add_distrib]
      ring
    rw [tangent, he,add_smul,add_sub_add_comm]
    ext <;> simp [complexify,tangent]
  map_smul' a x := by
    have he : dot p.val (a • x) = a * dot p.val x := by
      simp [dot, mul_add, Finset.mul_sum, mul_left_comm]
    rw [tangent, he, ← smul_smul, ← smul_sub]
    ext <;> simp [complexify,tangent]

private def cAction (p : UnitSphere) : R5 →ₗ[ℝ] Spinor →ₗ[ℝ] Spinor where
  toFun x := ((clifford (coords p)) * clifford (projectC p x)).restrictScalars ℝ
  map_add' x y := by
    rw [map_add, map_add, mul_add]
    rfl
  map_smul' a x := by
    rw [map_smul, show clifford (a • projectC p x) = a • clifford (projectC p x)
      from (clifford.restrictScalars ℝ).map_smul a _, mul_smul_comm]
    rfl

private def jetMap (j : Jet) : C5 →ₗ[ℝ] Spinor where
  toFun := direction j
  map_add' x y := by simp [direction,add_smul,Finset.sum_add_distrib,add_add_add_comm]
  map_smul' a x := by simp only [direction,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
    RingHom.id_apply, smul_add,Finset.smul_sum,smul_assoc]

private def nablaMap (j : Jet) (p : UnitSphere) : R5 →ₗ[ℝ] Spinor :=
  (jetMap j).comp (projectC p) + (1/2 : ℂ) • (cAction p).flip j.value

private theorem nabla_apply {j : Jet} {f : UnitSphere → Spinor} {p : UnitSphere}
    (h : represents f p j) (x : R5) : nablaMap j p x = covariant f p x := by
  rw [covariant,diff,(h.2 x).deriv, ← h.1]
  rfl

/-- The contraction in any four orthonormal tangent directions at a single
point is the angular expression. No globally defined frame is required. -/
theorem orthonormal_contraction {j : Jet} {f : UnitSphere → Spinor} {p : UnitSphere}
    (h : represents f p j) (u : Fin 4 → R5)
    (ht : ∀ i, dot p.val (u i) = 0)
    (ho : ∀ i k, dot (u i) (u k) = if i = k then 1 else 0) :
    ∑ i, symbol p (u i) (covariant f p (u i)) = angular f p := by
  let b : Five → R5 := fun i ↦ Option.elim i p.val u
  have hb : ∀ i k, dot (b i) (b k) = if i = k then 1 else 0 := by
    have ht' (i : Fin 4) : dot (u i) p.val = 0 := by simpa [dot,mul_comm] using ht i
    rintro (_|i) (_|k) <;> simp [b,Option.elim,dot_self,ht,ht',ho]
  let B : R5 →ₗ[ℝ] R5 →ₗ[ℝ] Spinor :=
    { toFun := fun x ↦ (cAction p x).comp (nablaMap j p)
      map_add' := by intros;rw [map_add, LinearMap.add_comp]
      map_smul' := by intros;rw [map_smul, LinearMap.smul_comp];rfl }
  have hx (x : R5) : B x x = symbol p x (covariant f p x) := by
    rw [← nabla_apply h];rfl
  have hz (v : Spinor) : symbol p p.val v = 0 := by
    have he : complexify p.val = coords p := rfl
    rw [symbol_eq, he, clifford_involutive p,dot_self,Complex.ofReal_one,one_smul,sub_self]
  have hr := rotate_frame b hb B
  simp only [Fintype.sum_option, hx, b, Option.elim, hz, zero_add, axis] at hr
  exact hr.trans (contracted_eq h)

private theorem dot_sub_scaled (x y z : R5) (a : ℝ) :
    dot (x - a • y) z = dot x z - a * dot y z := by
  simp [dot,sub_mul,Finset.sum_sub_distrib, mul_add, Finset.mul_sum, mul_assoc]
  ring

private theorem dot_flip (x y : R5) : dot x y = dot y x := by simp [dot,mul_comm]

/-- A Householder reflection gives a frame at each individual point. The sign
choice avoids dividing by zero and makes no continuity assertion. -/
theorem frame_exists (p : UnitSphere) :
    ∃ u : Fin 4 → R5, (∀ i, dot p.val (u i) = 0) ∧
      ∀ i k, dot (u i) (u k) = if i = k then 1 else 0 := by
  obtain ⟨a,ha,hn⟩ : ∃ a : ℝ, a*a = 1 ∧ 1 - a*p.val.1 ≠ 0 := by
    by_cases h : p.val.1 = 1
    · exact ⟨-1, by norm_num, by norm_num [h]⟩
    · exact ⟨1, by norm_num, by simpa [sub_ne_zero] using Ne.symm h⟩
  let n := axis none
  let q := p.val - a • n
  let d := 1 - a*p.val.1
  have hd : d ≠ 0 := hn
  have hp : dot q p.val = d := by
    unfold q
    rw [dot_sub_scaled, dot_self]
    simp [d,dot,n,axis]
  have hq : dot q q = 2*d := by
    have hqn : dot q n = p.val.1 - a := by simp [q,n,dot,axis]
    conv_lhs => arg 1; unfold q
    rw [dot_sub_scaled, dot_flip p.val, hp, dot_flip n, hqn]
    unfold d
    linear_combination ha
  let b := fun i : Fin 4 ↦ axis (some i)
  have hb (i : Fin 4) (x : R5) : dot (b i) x = x.2 i := by
    simp [b,axis,dot,Pi.single_apply]
  have hbi (i : Fin 4) : dot (b i) q = p.val.2 i := by simp [hb,q,n,axis]
  refine ⟨fun i ↦ b i - (p.val.2 i/d) • q, ?_, ?_⟩
  · intro i
    rw [dot_flip,dot_sub_scaled,hp,hb,div_mul_cancel₀ _ hd,sub_self]
  · intro i k
    have hik : dot (b i) (b k) = if i = k then 1 else 0 := by
      simp [b,axis,dot,Pi.single_apply,eq_comm]
    rw [dot_sub_scaled, dot_flip (b i), dot_sub_scaled, dot_flip q (b k - _ • q),
      dot_sub_scaled (b k) q q, hq, dot_flip q (b i), hbi, hbi, dot_flip (b k) (b i), hik]
    field_simp
    ring

end
end SKEFTHawking.PinPlusSymbol
