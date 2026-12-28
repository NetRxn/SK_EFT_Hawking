/-
# A gapped path that carries the `p+ip` layer across any torus-bundle seam

Gluing a `p+ip` layer to itself by a twist `A ∈ SL(2,ℤ)` of the fibre torus needs a path of gapped
layers from `h(k)` to `h(A k)`. This module proves that the path exists for every `A` when the
chemical potential satisfies `−4 < μ < 0`, with one gap for all twists, and that it cannot exist for
the shear when `0 < μ < 4`. It formalizes Lemma 1 of the construction recorded in issue #573 and
its extension to every `A`, except for analyticity in `k`: layers here are continuous in `k`, and
paths are continuous in `t`.

The layer is the square-lattice Bogoliubov–de Gennes Hamiltonian `h(k) = [[ξ, Δ], [Δ̄, −ξ]]` with
`ξ = −2(cos k₁ + cos k₂) − μ` and `Δ = sin k₁ + i sin k₂`, stored as the pair `(ξ, Δ)`. Its two
energies are `±√(ξ² + |Δ|²)`.

* `bdg_mul_self`: `h² = ξ² + |Δ|²`. `bdg_particleHole`: the symmetry in terms of `(ξ, Δ)`.
* `Layers γ`: continuous pairs `(ξ, Δ)` on momentum space that are `2πℤ²`-periodic, particle-hole
  symmetric (`ξ` even, `Δ` odd), have `ξ² + |Δ|² ≥ γ`, and are inverted only at zero momentum:
  where `Δ` vanishes, `ξ < 0` exactly on `2πℤ²`.
* `shearLine_energySq_pos`: the straight line from `h` to `h ∘ [[1,1],[0,1]]` never closes the gap.
* `exists_uniform_gap`: for `−4 < μ < 0` there is one `γ > 0` such that for every `A ∈ SL(2,ℤ)`
  the layers `h` and `h ∘ A` are joined by a path in `Layers γ`. The path is built from the seam
  moves of `TorusBundlePump`, so the gap does not depend on `A`.
* `not_joined_shear`: for `0 < μ < 4` no path of gapped, periodic, particle-hole symmetric layers
  joins `h` to `h ∘ [[1,1],[0,1]]`. The shear exchanges a momentum where `ξ > 0` with one where
  `ξ < 0`, and `Δ` vanishes at both along any such path.

Scope. This is the existence of a continuous path. Analyticity in `k`, smoothness in `t`, the
unitary that follows the path, its locality, the pump, the phase it gives in each sector and the
code are not formalized; they are in the text on issue #573.

Kernel-pure (`{propext, Classical.choice, Quot.sound}`); no `sorry`, `native_decide`,
`maxHeartbeats` or axiom.
-/
import Mathlib
import SKEFTHawking.TorusBundlePump
set_option autoImplicit false
namespace SKEFTHawking.TorusBundlePump
open Matrix Real unitInterval

/-! ## §1. Layers and twists -/

/-- Momentum space of a layer, before dividing by `2πℤ²`. -/
abbrev Momentum := Fin 2 → ℝ

/-- The twist `A` as a map of momentum space. -/
def twist (A : SL2) : C(Momentum, Momentum) where
  toFun k := (A.1.map (Int.castRingHom ℝ)) *ᵥ k
  continuous_toFun := by fun_prop

/-- The reciprocal lattice vector `2πn`. -/
noncomputable def recip (n : Fin 2 → ℤ) : Momentum := fun i => 2 * π * n i

/-- The `p+ip` layer: the pair `(ξ, Δ)` of `h(k) = [[ξ, Δ], [Δ̄, −ξ]]`. -/
noncomputable def layer (μ : ℝ) : C(Momentum, ℝ × ℂ) where
  toFun k := (-2 * (cos (k 0) + cos (k 1)) - μ, ⟨sin (k 0), sin (k 1)⟩)
  continuous_toFun := by
    refine Continuous.prodMk (by fun_prop) ?_
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk (by fun_prop) (by fun_prop) :
        Continuous fun k : Momentum => (sin (k 0), sin (k 1)))

/-- The square of the positive energy, `ξ² + |Δ|²`. -/
noncomputable def energySq (p : ℝ × ℂ) : ℝ := p.1 ^ 2 + Complex.normSq p.2

theorem continuous_energySq : Continuous energySq := by
  unfold energySq
  exact (continuous_fst.pow 2).add (Complex.continuous_normSq.comp continuous_snd)

/-- The Bogoliubov–de Gennes matrix of a pair `(ξ, Δ)`. -/
def bdg (p : ℝ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![(p.1 : ℂ), p.2; star p.2, -(p.1 : ℂ)]

/-- `h² = (ξ² + |Δ|²)·1`. Since `h` is traceless, its two energies are `±√(energySq p)`. -/
theorem bdg_mul_self (p : ℝ × ℂ) : bdg p * bdg p = (energySq p : ℂ) • 1 := by
  have h : p.2 * (starRingEnd ℂ) p.2 = Complex.normSq p.2 := Complex.mul_conj _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bdg, energySq, Matrix.mul_apply, Fin.sum_univ_two, mul_comm ((starRingEnd ℂ) p.2), h] <;>
    ring

/-- Particle-hole symmetry `σₓ h(−k)* σₓ = −h(k)` says that `ξ` is even and `Δ` is odd. Here `p` is
the pair at `k` and `q` the pair at `−k`. -/
theorem bdg_particleHole (p q : ℝ × ℂ) :
    !![0, 1; 1, 0] * (bdg q).map star * !![0, 1; 1, 0] = -bdg p ↔ q.1 = p.1 ∧ q.2 = -p.2 := by
  rw [← Matrix.ext_iff]
  simp only [bdg, Fin.forall_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  rintro h1 h2
  simp [h1, h2]

/-- Periodic, particle-hole symmetric layers whose squared energy is at least `γ`. -/
def SymmetricLayers (γ : ℝ) : Set C(Momentum, ℝ × ℂ) :=
  {f | (∀ k n, f (k + recip n) = f k) ∧
    (∀ k, (f (-k)).1 = (f k).1 ∧ (f (-k)).2 = -(f k).2) ∧ ∀ k, γ ≤ energySq (f k)}

/-- The layers of `SymmetricLayers γ` that are inverted exactly at zero momentum. -/
def Layers (γ : ℝ) : Set C(Momentum, ℝ × ℂ) :=
  {f | f ∈ SymmetricLayers γ ∧ ∀ k, (f k).2 = 0 → ((f k).1 < 0 ↔ ∃ n, k = recip n)}

theorem twist_apply (A : SL2) (k : Momentum) (i : Fin 2) :
    twist A k i = A.1 i 0 * k 0 + A.1 i 1 * k 1 := by
  change ((A.1.map (Int.castRingHom ℝ)) *ᵥ k) i = _
  rw [mulVec, dotProduct, Fin.sum_univ_two]
  rfl

theorem twist_mul (A B : SL2) : twist (A * B) = (twist A).comp (twist B) := by
  ext k i
  simp only [ContinuousMap.comp_apply, twist_apply]
  have h : (A * B).1 = A.1 * B.1 := rfl
  simp only [h, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  ring

theorem twist_one : twist 1 = ContinuousMap.id _ := by
  ext k i
  fin_cases i <;> simp [twist_apply]

theorem twist_neg (A : SL2) (k : Momentum) : twist A (-k) = -twist A k := by
  ext i; simp only [twist_apply, Pi.neg_apply]; ring

theorem twist_add_recip (A : SL2) (k : Momentum) (n : Fin 2 → ℤ) :
    twist A (k + recip n) = twist A k + recip (A.1 *ᵥ n) := by
  ext i
  simp only [twist_apply, Pi.add_apply, recip, mulVec, dotProduct, Fin.sum_univ_two, Int.cast_add,
    Int.cast_mul]
  ring

theorem twist_recip (A : SL2) (n : Fin 2 → ℤ) : twist A (recip n) = recip (A.1 *ᵥ n) := by
  ext i
  simp only [twist_apply, recip, mulVec, dotProduct, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  ring

theorem twist_inv_twist (A : SL2) (k : Momentum) : twist A⁻¹ (twist A k) = k := by
  rw [← ContinuousMap.comp_apply, ← twist_mul, inv_mul_cancel, twist_one, ContinuousMap.id_apply]

/-- Relabelling the momenta by a twist keeps a layer admissible, with the same gap. -/
theorem comp_twist_mem {γ : ℝ} {f : C(Momentum, ℝ × ℂ)} (hf : f ∈ Layers γ) (A : SL2) :
    f.comp (twist A) ∈ Layers γ := by
  obtain ⟨⟨hp, hs, hg⟩, hi⟩ := hf
  refine ⟨⟨fun k n => ?_, fun k => ?_, fun k => hg _⟩, fun k hk => (hi _ hk).trans ?_⟩
  · simp only [ContinuousMap.comp_apply, twist_add_recip, hp]
  · simp only [ContinuousMap.comp_apply, twist_neg]
    exact hs _
  · constructor
    · rintro ⟨n, hn⟩
      exact ⟨A⁻¹.1 *ᵥ n, by rw [← twist_recip, ← hn, twist_inv_twist]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, twist_recip A n⟩

theorem joinedIn_comp_twist {γ : ℝ} {f g : C(Momentum, ℝ × ℂ)} (h : JoinedIn (Layers γ) f g)
    (A : SL2) : JoinedIn (Layers γ) (f.comp (twist A)) (g.comp (twist A)) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.map (ContinuousMap.continuous_precomp (twist A)), fun t => comp_twist_mem (hp t) A⟩

/-! ## §2. The two elementary paths -/

@[simp] theorem layer_fst (μ : ℝ) (k : Momentum) :
    (layer μ k).1 = -2 * (cos (k 0) + cos (k 1)) - μ := rfl
@[simp] theorem layer_snd (μ : ℝ) (k : Momentum) :
    (layer μ k).2 = ⟨sin (k 0), sin (k 1)⟩ := rfl

theorem layer_periodic (μ : ℝ) (k : Momentum) (n : Fin 2 → ℤ) :
    layer μ (k + recip n) = layer μ k := by
  have hc : ∀ i, cos (k i + 2 * π * n i) = cos (k i) := fun i => by
    rw [mul_comm (2 * π)]; exact cos_add_int_mul_two_pi _ _
  have hs : ∀ i, sin (k i + 2 * π * n i) = sin (k i) := fun i => by
    rw [mul_comm (2 * π)]; exact sin_add_int_mul_two_pi _ _
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [recip, hc, hs]

theorem layer_neg (μ : ℝ) (k : Momentum) :
    (layer μ (-k)).1 = (layer μ k).1 ∧ (layer μ (-k)).2 = -(layer μ k).2 := by
  refine ⟨by simp, Complex.ext ?_ ?_⟩ <;> simp

theorem twist_shear (k : Momentum) : twist Move.shear.mat k = ![k 0 + k 1, k 1] := by
  ext i
  rw [twist_apply]
  fin_cases i <;> simp [Move.mat]

theorem twist_quarter (k : Momentum) : twist Move.quarter.mat k = ![-k 1, k 0] := by
  ext i
  rw [twist_apply]
  fin_cases i <;> simp [Move.mat]

/-- The straight line from the layer to the sheared layer. -/
noncomputable def shearLine (μ t : ℝ) : C(Momentum, ℝ × ℂ) :=
  (1 - t) • layer μ + t • (layer μ).comp (twist Move.shear.mat)

theorem shearLine_fst (μ t : ℝ) (k : Momentum) : (shearLine μ t k).1 =
    -2 * ((1 - t) * cos (k 0) + t * cos (k 0 + k 1) + cos (k 1)) - μ := by
  simp [shearLine, twist_shear]
  ring

theorem shearLine_snd (μ t : ℝ) (k : Momentum) : (shearLine μ t k).2 =
    ⟨(1 - t) * sin (k 0) + t * sin (k 0 + k 1), sin (k 1)⟩ := by
  refine Complex.ext ?_ ?_
  · simp [shearLine, twist_shear]
  · simp [shearLine, twist_shear]
    ring

theorem cos_recip (n : Fin 2 → ℤ) (i : Fin 2) : cos (recip n i) = 1 :=
  (cos_eq_one_iff _).2 ⟨n i, by rw [recip]; ring⟩

/-- Where the pairing vanishes on the shear line, either the momentum is `0` modulo `2πℤ²` and
`ξ = −4 − μ`, or it is not and `ξ ≥ −μ`. -/
theorem shearLine_of_snd_eq_zero {μ t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {k : Momentum}
    (hk : (shearLine μ t k).2 = 0) :
    ((∃ n, k = recip n) ∧ (shearLine μ t k).1 = -4 - μ) ∨
      ((¬ ∃ n, k = recip n) ∧ -μ ≤ (shearLine μ t k).1) := by
  rw [shearLine_snd, Complex.ext_iff] at hk
  obtain ⟨hre, him⟩ := hk
  replace him : sin (k 1) = 0 := him
  replace hre : (1 - t) * sin (k 0) + t * sin (k 0 + k 1) = 0 := hre
  rw [shearLine_fst]
  rw [sin_add, him] at hre
  rw [cos_add, him]
  rcases sin_eq_zero_iff_cos_eq.1 him with h1 | h1
  · rw [h1] at hre ⊢
    have h0 : sin (k 0) = 0 := by linarith
    rcases sin_eq_zero_iff_cos_eq.1 h0 with h2 | h2
    · obtain ⟨a, ha⟩ := (cos_eq_one_iff _).1 h2
      obtain ⟨b, hb⟩ := (cos_eq_one_iff _).1 h1
      refine Or.inl ⟨⟨![a, b], ?_⟩, by rw [h2]; ring⟩
      ext i
      fin_cases i
      · simp [recip, ← ha]; ring
      · simp [recip, ← hb]; ring
    · refine Or.inr ⟨?_, by rw [h2]; linarith⟩
      rintro ⟨n, rfl⟩
      rw [cos_recip] at h2
      norm_num at h2
  · refine Or.inr ⟨?_, ?_⟩
    · rintro ⟨n, rfl⟩
      rw [cos_recip] at h1
      norm_num at h1
    · rw [h1]
      have hc := cos_le_one (k 0)
      have hc' := neg_one_le_cos (k 0)
      nlinarith [mul_nonneg ht.1 (sub_nonneg.2 hc'), mul_nonneg (sub_nonneg.2 ht.2)
        (sub_nonneg.2 hc)]

/-- **The shear line never closes the gap**, for `−4 < μ < 0`. -/
theorem shearLine_energySq_pos {μ t : ℝ} (h4 : -4 < μ) (h0 : μ < 0) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (k : Momentum) : 0 < energySq (shearLine μ t k) := by
  by_cases hk : (shearLine μ t k).2 = 0
  · have hx : (shearLine μ t k).1 ≠ 0 := by
      rcases shearLine_of_snd_eq_zero ht hk with ⟨-, h⟩ | ⟨-, h⟩
      · rw [h]; linarith
      · linarith
    exact add_pos_of_pos_of_nonneg (by positivity) (Complex.normSq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (Complex.normSq_pos.2 hk)

theorem shearLine_symmetric (μ t : ℝ) :
    (∀ k n, shearLine μ t (k + recip n) = shearLine μ t k) ∧
      ∀ k, (shearLine μ t (-k)).1 = (shearLine μ t k).1 ∧
        (shearLine μ t (-k)).2 = -(shearLine μ t k).2 := by
  refine ⟨fun k n => ?_, fun k => ⟨?_, ?_⟩⟩
  · simp only [shearLine, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.comp_apply, twist_add_recip, layer_periodic]
  · simp only [shearLine, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.comp_apply, twist_neg, Prod.fst_add, Prod.smul_fst, (layer_neg μ _).1]
  · simp only [shearLine, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.comp_apply, twist_neg, Prod.snd_add, Prod.smul_snd, (layer_neg μ _).2,
      smul_neg, neg_add]

theorem shearLine_continuous (μ : ℝ) : Continuous fun p : ℝ × Momentum => shearLine μ p.1 p.2 := by
  simp only [shearLine, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.comp_apply]
  fun_prop

/-- The box `[0, 2π]²`. -/
private noncomputable def box : Set Momentum := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) (2 * π)

private theorem isCompact_box : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc

/-- Every momentum has a representative in the box. -/
private theorem exists_mem_box (k : Momentum) : ∃ q ∈ box, ∃ n, k = q + recip n := by
  refine ⟨fun i => 2 * π * Int.fract (k i / (2 * π)), fun i _ => ⟨?_, ?_⟩,
    fun i => ⌊k i / (2 * π)⌋, ?_⟩
  · have := Int.fract_nonneg (k i / (2 * π)); positivity
  · have := (Int.fract_lt_one (k i / (2 * π))).le
    exact mul_le_of_le_one_right (by positivity) this
  · ext i
    simp only [Pi.add_apply, recip, ← mul_add, Int.fract_add_floor]
    field_simp

/-- One positive bound for the squared energy on the whole shear line. -/
theorem exists_shear_gap {μ : ℝ} (h4 : -4 < μ) (h0 : μ < 0) :
    ∃ γ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, γ ≤ energySq (shearLine μ t k) := by
  have hne : (Set.Icc (0 : ℝ) 1 ×ˢ box).Nonempty := by
    obtain ⟨q, hq, -⟩ := exists_mem_box 0
    exact ⟨(0, q), Set.mk_mem_prod (Set.left_mem_Icc.2 zero_le_one) hq⟩
  obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod isCompact_box).exists_isMinOn hne
    (continuous_energySq.comp (shearLine_continuous μ)).continuousOn
  refine ⟨energySq (shearLine μ p.1 p.2), shearLine_energySq_pos h4 h0 hp.1 p.2, fun t ht k => ?_⟩
  obtain ⟨q, hq, n, rfl⟩ := exists_mem_box k
  rw [(shearLine_symmetric μ t).1]
  exact isMinOn_iff.1 hmin (t, q) (Set.mk_mem_prod ht hq)

theorem shearLine_mem {μ γ t : ℝ} (h4 : -4 < μ) (h0 : μ < 0)
    (hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, γ ≤ energySq (shearLine μ t k))
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : shearLine μ t ∈ Layers γ := by
  refine ⟨⟨(shearLine_symmetric μ t).1, (shearLine_symmetric μ t).2, hγ t ht⟩, fun k hk => ?_⟩
  rcases shearLine_of_snd_eq_zero ht hk with ⟨h, hx⟩ | ⟨h, hx⟩
  · exact iff_of_true (by rw [hx]; linarith) h
  · exact iff_of_false (by linarith) h

theorem shearLine_zero (μ : ℝ) : shearLine μ 0 = layer μ :=
  ContinuousMap.ext fun k => by simp [shearLine]

theorem shearLine_one (μ : ℝ) :
    shearLine μ 1 = (layer μ).comp (twist Move.shear.mat) :=
  ContinuousMap.ext fun k => by simp [shearLine]

/-- The quarter turn of the layer, done by rotating the phase of the pairing. -/
noncomputable def quarterArc (μ t : ℝ) : C(Momentum, ℝ × ℂ) where
  toFun k := ((layer μ k).1, Complex.exp ((π / 2 * t : ℝ) * Complex.I) * (layer μ k).2)
  continuous_toFun := by fun_prop

theorem quarterArc_zero (μ : ℝ) : quarterArc μ 0 = layer μ := by
  ext k <;> simp [quarterArc]

theorem quarterArc_one (μ : ℝ) :
    quarterArc μ 1 = (layer μ).comp (twist Move.quarter.mat) := by
  have he : Complex.exp ((π / 2 * 1 : ℝ) * Complex.I) = Complex.I := by
    rw [mul_one]; push_cast; exact Complex.exp_pi_div_two_mul_I
  refine ContinuousMap.ext fun k => Prod.ext ?_ ?_
  · simp [quarterArc, twist_quarter, add_comm]
  · change Complex.exp ((π / 2 * 1 : ℝ) * Complex.I) * (layer μ k).2 = _
    rw [he]
    refine Complex.ext ?_ ?_ <;> simp [twist_quarter]

theorem quarterArc_energySq (μ t : ℝ) (k : Momentum) :
    energySq (quarterArc μ t k) = energySq (layer μ k) := by
  change (layer μ k).1 ^ 2 + Complex.normSq (_ * _) = _
  rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I]
  simp [energySq]

theorem quarterArc_mem {μ γ : ℝ} (h : layer μ ∈ Layers γ) (t : ℝ) : quarterArc μ t ∈ Layers γ := by
  obtain ⟨⟨hp, hs, hg⟩, hi⟩ := h
  refine ⟨⟨fun k n => ?_, fun k => ⟨(hs k).1, ?_⟩, fun k => ?_⟩, fun k hk => hi k ?_⟩
  · change ((layer μ (k + recip n)).1, _ * (layer μ (k + recip n)).2) = _
    rw [hp]; rfl
  · change _ * (layer μ (-k)).2 = -(_ * (layer μ k).2)
    rw [(hs k).2, mul_neg]
  · rw [quarterArc_energySq]; exact hg k
  · exact (mul_eq_zero.1 hk).resolve_left (Complex.exp_ne_zero _)

/-! ## §3. Every twist -/

/-- The path of one seam move, with the gap of the shear line. -/
theorem joined_move {μ γ : ℝ} (h4 : -4 < μ) (h0 : μ < 0)
    (hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, γ ≤ energySq (shearLine μ t k)) (m : Move) :
    JoinedIn (Layers γ) (layer μ) ((layer μ).comp (twist m.mat)) := by
  have hshear : JoinedIn (Layers γ) (layer μ) ((layer μ).comp (twist Move.shear.mat)) := by
    refine JoinedIn.ofLine (f := shearLine μ) ?_ (shearLine_zero μ) (shearLine_one μ) ?_
    · exact (ContinuousMap.continuous_of_continuous_uncurry _
        (shearLine_continuous μ)).continuousOn
    · rintro _ ⟨t, ht, rfl⟩
      exact shearLine_mem h4 h0 hγ ht
  have hmem : layer μ ∈ Layers γ := hshear.source_mem
  have hquarter : JoinedIn (Layers γ) (layer μ) ((layer μ).comp (twist Move.quarter.mat)) := by
    refine JoinedIn.ofLine (f := quarterArc μ) ?_ (quarterArc_zero μ) (quarterArc_one μ) ?_
    · refine (ContinuousMap.continuous_of_continuous_uncurry _ ?_).continuousOn
      change Continuous fun p : ℝ × Momentum =>
        ((layer μ p.2).1, Complex.exp ((π / 2 * p.1 : ℝ) * Complex.I) * (layer μ p.2).2)
      fun_prop
    · rintro _ ⟨t, -, rfl⟩
      exact quarterArc_mem hmem t
  have hinv : ∀ {A B : SL2}, A * B = 1 → JoinedIn (Layers γ) (layer μ) ((layer μ).comp (twist A)) →
      JoinedIn (Layers γ) (layer μ) ((layer μ).comp (twist B)) := fun {A B} hAB h => by
    have h' := (joinedIn_comp_twist h B).symm
    rwa [ContinuousMap.comp_assoc, ← twist_mul, hAB, twist_one, ContinuousMap.comp_id] at h'
  cases m with
  | shear => exact hshear
  | shearInv => exact hinv (by decide) hshear
  | quarter => exact hquarter
  | quarterInv => exact hinv (by decide) hquarter

theorem joined_word {μ γ : ℝ} (h4 : -4 < μ) (h0 : μ < 0)
    (hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, γ ≤ energySq (shearLine μ t k)) (w : List Move) :
    JoinedIn (Layers γ) (layer μ) ((layer μ).comp (twist (wordMat w))) := by
  induction w with
  | nil =>
    rw [wordMat, twist_one, ContinuousMap.comp_id]
    exact JoinedIn.refl (joined_move h4 h0 hγ .shear).source_mem
  | cons m w ih =>
    rw [wordMat, twist_mul, ← ContinuousMap.comp_assoc]
    exact ih.trans (joinedIn_comp_twist (joined_move h4 h0 hγ m) (wordMat w))

/-- **One gap for every twist.** For `−4 < μ < 0` there is a `γ > 0` such that for every
`A ∈ SL(2,ℤ)` the layers `h` and `h ∘ A` are joined by a path of periodic, particle-hole symmetric
layers that are inverted only at zero momentum and have `ξ² + |Δ|² ≥ γ`. -/
theorem exists_uniform_gap {μ : ℝ} (h4 : -4 < μ) (h0 : μ < 0) :
    ∃ γ > 0, ∀ A : SL2, JoinedIn (Layers γ) (layer μ) ((layer μ).comp (twist A)) := by
  obtain ⟨γ, hpos, hγ⟩ := exists_shear_gap h4 h0
  refine ⟨γ, hpos, fun A => ?_⟩
  obtain ⟨w, rfl⟩ := exists_word A
  exact joined_word h4 h0 hγ w

/-! ## §4. The obstruction for positive chemical potential -/

/-- **No path for `0 < μ < 4`.** The layer and its shear are not joined by any path of gapped,
periodic, particle-hole symmetric layers, however small the gap. `SymmetricLayers` is used because
for `μ > 0` the layer is not in any `Layers γ`, so the statement there would hold trivially. -/
theorem not_joined_shear {μ γ : ℝ} (h0 : 0 < μ) (h4 : μ < 4) (hγ : 0 < γ) :
    ¬ JoinedIn (SymmetricLayers γ) (layer μ) ((layer μ).comp (twist Move.shear.mat)) := by
  rintro ⟨p, hp⟩
  set q : Momentum := ![0, π] with hq
  have hneg : -q + recip ![0, 1] = q := by
    ext i; fin_cases i
    · simp [hq, recip]
    · simp [hq, recip]; ring
  have hD : ∀ t, (p t q).2 = 0 := fun t => by
    obtain ⟨hper, hsym, -⟩ := hp t
    have h := (hsym q).2
    rw [← hper (-q) ![0, 1], hneg] at h
    exact self_eq_neg.1 h
  have hx : ∀ t, (p t q).1 ≠ 0 := fun t h => by
    have := (hp t).2.2 q
    rw [energySq, h, hD t] at this
    simp at this
    linarith
  have hcont : Continuous fun t : I => (p t q).1 :=
    continuous_fst.comp ((continuous_eval_const q).comp p.continuous)
  have h_0 : (p 0 q).1 < 0 := by
    rw [p.source]; simp [hq]; linarith
  have h_1 : 0 < (p 1 q).1 := by
    rw [p.target, ContinuousMap.comp_apply, twist_shear]; simp [hq]; linarith
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨0, h_0.le⟩ ⟨1, h_1.le⟩
  exact hx t ht

end SKEFTHawking.TorusBundlePump
