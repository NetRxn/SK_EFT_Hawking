import SKEFTHawking.PinPlusAngularOperator

/-!
# The complex-linear commutant of the sphere symbol

In ambient spinor coordinates, `A p` maps the fibre at `-p` to the fibre at `p`.
The antipodal differential carries the tangential projection of `-w` at `-p`
to that of `w` at `p`. Symbol compatibility makes each complex-linear map scalar.
Constancy needs a separate argument.
On the finite-sum polynomial tower, commutation with the angular operator supplies
that argument through its constant eigenspinors of frequency `-2`.

At degree zero the negative branch is even and the positive branch is odd.
Hence the fibre sign `+1` selects frequency `-2`, and `-1` selects `+2`.
The spectral label records the sign of this frequency. Both fibre signs occur
algebraically. The intrinsic Dirac comparison, analytic completion and choice
of a physical lift remain open.
-/
namespace SKEFTHawking.PinPlusSymbol
open PinPlusSpinorRestriction PinPlusSpinorTower PinPlusAngularOperator
noncomputable section
open Complex

def C (i : Fin 4) : Module.End ℂ Spinor :=
  normalGenerator.toLinearMap.comp (tangentGenerator i)

private theorem formula (i : Fin 4) (v : Spinor) :
    C i v =
      let x : Fin 4 → ℂ := Pi.single i 1
      let a := x 3 - I * x 2
      let b := -x 1 - I * x 0
      let c := x 1 - I * x 0
      let d := x 3 + I * x 2
      ![a * v 2 + b * v 3, c * v 2 + d * v 3,
        b * v 1 - d * v 0, c * v 0 - a * v 1] := by
  let act (t a b c d : ℂ) (u : Spinor) : Spinor :=
    ![t * u 0 + a * u 2 + b * u 3, t * u 1 + c * u 2 + d * u 3,
      d * u 0 - b * u 1 - t * u 2, a * u 1 - c * u 0 - t * u 3]
  have h (z : C5) (u : Spinor) : clifford z u = act z.1
      (z.2 3 - I * z.2 2) (-z.2 1 - I * z.2 0)
      (z.2 1 - I * z.2 0) (z.2 3 + I * z.2 2) u := rfl
  change clifford (1,0) (clifford (0, Pi.single i 1) v) = _
  rw [h,h]
  funext j
  fin_cases j <;> simp [act, Matrix.cons_val]

def e (i : Fin 4) : Spinor := Pi.single i 1

theorem commutant (A : Module.End ℂ Spinor) (hc : ∀ i v, A (C i v) = C i (A v)) :
    ∃ a : ℂ, ∀ v, A v = a • v := by
  have hz : C 2 (e 0) = I • C 3 (e 0) ∧ C 0 (e 0) = -I • C 1 (e 0) ∧
      e 2 = -C 3 (e 0) ∧ e 3 = C 1 (e 0) ∧ e 1 = C 3 (e 3) := by
    refine ⟨?_,?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
      simp [formula,e, Matrix.cons_val]
  obtain ⟨h,k,h₂,h₃,h₁⟩ := hz
  have a := congrArg A h
  have b := congrArg A k
  rw [hc,map_smul,hc] at a b
  have t₁ := congrFun a 3
  have t₂ := congrFun a 0
  have t₃ := congrFun b 0
  simp [formula,Matrix.cons_val] at t₁ t₂ t₃
  have zero (x : ℂ) (hx : I * x = -(I * x)) : x = 0 := by
    have he : 2 * (I * x) = 0 := by linear_combination hx
    simpa [I_ne_zero] using he
  let c := A (e 0) 0
  have he₀ : A (e 0) = c • e 0 := by
    funext i
    have p := zero _ t₁
    have q := zero _ t₂.symm
    have r := zero _ t₃.symm
    fin_cases i <;> simp [c, e] at p q r ⊢ <;> assumption
  have he₃ : A (e 3) = c • e 3 := by rw [h₃, hc, he₀, map_smul]
  have he (i : Fin 4) : A (e i) = c • e i := by
    fin_cases i
    · exact he₀
    · change A (e 1) = c • e 1
      rw [h₁,hc,he₃,map_smul]
    · change A (e 2) = c • e 2
      rw [h₂,map_neg,hc,he₀,map_smul,smul_neg]
    · exact he₃
  refine ⟨c, fun v ↦ ?_⟩
  have hv : v = ∑ i, v i • e i := by
    funext i
    simp [Finset.sum_apply, e, Pi.single_apply]
  rw [hv,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,he,smul_comm]

/-- Multiply the projected tangent action on the left by the radial action.
The ambient Clifford convention has positive square. -/
def symbol (p : UnitSphere) (w : R5) (v : Spinor) :=
  clifford (coords p) (clifford (complexify (tangent p w)) v)

theorem symbol_eq (p : UnitSphere) (w : R5) (v : Spinor) :
    symbol p w v = clifford (coords p) (clifford (complexify w) v) -
      (dot p.val w : ℂ) • v := by
  have h : complexify (tangent p w) = complexify w - (dot p.val w : ℂ) • coords p := by
    ext <;> simp [complexify,tangent,coords]
  rw [symbol,h,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    map_sub,map_smul,clifford_involutive p]

theorem deck_symbol (p : UnitSphere) (w : R5) (v : Spinor) :
    symbol (antipode p) (-w) v = symbol p w v := by
  have h : coords (antipode p) = -coords p := by ext <;> simp [coords,antipode]
  have k : complexify (-w) = -complexify w := by ext <;> simp [complexify]
  rw [symbol_eq, symbol_eq, h, k]
  simp [antipode, dot]

/-- An intertwiner between the symbols related by the antipodal differential
must act as a scalar in every fibre, including away from the poles. -/
theorem fibre_scalar (p : UnitSphere) (A : Module.End ℂ Spinor)
    (h : ∀ w v, A (symbol (antipode p) (-w) v) = symbol p w (A v)) :
    ∃ a : ℂ, ∀ v, A v = a • v := by
  have hh (w : R5) (v : Spinor) :
      A (clifford (coords p) (clifford (complexify w) v)) =
        clifford (coords p) (clifford (complexify w) (A v)) := by
    have hw := h w v
    rwa [deck_symbol, symbol_eq, symbol_eq, map_sub, map_smul, sub_left_inj] at hw
  have h' (w : R5) (v : Spinor) :
      A (clifford (complexify w) (clifford (coords p) v)) =
        clifford (complexify w) (clifford (coords p) (A v)) := by
    rw [eq_sub_of_add_eq (clifford_anticomm (complexify w) (coords p) v),
      eq_sub_of_add_eq (clifford_anticomm (complexify w) (coords p) (A v)),map_sub,map_smul,hh]
  apply commutant
  intro i v
  have hs := h' (1,0) (clifford (coords p) (clifford (complexify (0,Pi.single i 1)) v))
  rw [hh, clifford_involutive p, clifford_involutive p] at hs
  have hm : complexify (0,Pi.single i 1) = (0,Pi.single i 1) := by
    ext <;> simp [complexify,Pi.single_apply]
    split <;> simp
  have hn : complexify (1,0) = (1,0) := by ext <;> simp [complexify]
  rw [hm,hn] at hs
  exact hs

/-- A nonzero linear map intertwining the base and pointwise actions propagates
the scalar. The same matrix acts from `-p₀` to `-p` and from `p₀` to `p`.
This algebraic hypothesis requires no path or connection. The two successive
fibre maps return to the starting fibre by `hd`. -/
theorem lift_sign (A : UnitSphere → Module.End ℂ Spinor)
    (h : ∀ p w v, A p (symbol (antipode p) (-w) v) = symbol p w (A p v))
    (p₀ : UnitSphere)
    (ht : ∀ p, ∃ T : Module.End ℂ Spinor, T ≠ 0 ∧ ∀ v, A p (T v) = T (A p₀ v))
    (hd : ∀ p v, A (antipode p) (A p v) = v) :
    ∃ l : PinPlusSpectralResponse.Lift, ∀ p v, A p v = -(l.firstSign : ℂ) • v := by
  obtain ⟨c,hc⟩ := fibre_scalar p₀ (A p₀) (h p₀)
  have hall (p : UnitSphere) (v : Spinor) : A p v = c • v := by
    obtain ⟨d,hb⟩ := fibre_scalar p (A p) (h p)
    obtain ⟨T,hn,ht⟩ := ht p
    obtain ⟨u,hu⟩ : ∃ u, T u ≠ 0 := by
      by_contra! hm
      exact hn (LinearMap.ext hm)
    have hg := ht u
    rw [hb,hc,map_smul] at hg
    have he : d = c := (smul_left_injective ℂ hu) hg
    rw [hb,he]
  have hs := hd p₀ (e 0)
  rw [hall, hall, smul_smul] at hs
  have hsq : c ^ 2 = 1 := by simpa [pow_two,e] using congrFun hs 0
  rcases sq_eq_one_iff.mp hsq with rfl|rfl
  · exact ⟨.negative,fun p v ↦ by simpa [PinPlusSpectralResponse.Lift.firstSign] using hall p v⟩
  · exact ⟨.positive,fun p v ↦ by simpa [PinPlusSpectralResponse.Lift.firstSign] using hall p v⟩

open PinPlusSpectralRealization Module.End

private theorem ground_constant (u : solutions diracMatrices 0) (p q : UnitSphere) :
    mode (false,0) u p = mode (false,0) u q := by
  have hs (s : Sym (Fin 4) 0) : (s : Multiset (Fin 4)) = 0 :=
    Multiset.card_eq_zero.mp s.property
  simp [mode, sphereRestriction, PinPlusSpinorTower.eval, hs]

theorem ground_rigid (f : tower) (hf : operator f = frequency (false,0) • f)
    (p q : UnitSphere) : f.val p = f.val q := by
  have hx : f.val ∈ LinearMap.range (mode (false,0)) := by
    rw [← eigenspace_eq operator implements]
    exact ⟨f, mem_eigenspace_iff.mpr hf, rfl⟩
  obtain ⟨u,hu⟩ := hx
  rw [← hu]
  exact ground_constant u p q

/-- The endomorphism `U` assumes that the deck action preserves the finite-sum
tower. Commutation keeps the image of a nonzero constant mode in the `-2`
eigenspace, so the fibre scalar is independent of the point. -/
theorem lift_of_operator (A : UnitSphere → Module.End ℂ Spinor)
    (h : ∀ p w v, A p (symbol (antipode p) (-w) v) = symbol p w (A p v))
    (hd : ∀ p v, A (antipode p) (A p v) = v)
    (U : Module.End ℂ tower) (hu : ∀ (f : tower) p, (U f).val p = A p (f.val (antipode p)))
    (hc : Commute operator U) :
    ∃ l : PinPlusSpectralResponse.Lift, ∀ p v, A p v = -(l.firstSign : ℂ) • v := by
  let p₀ : UnitSphere := ⟨(1,0),by simp⟩
  have hp : 0 < Module.finrank ℂ (solutions diracMatrices 0) := by
    rw [finrank_solutions]
    decide
  letI := Module.nontrivial_of_finrank_pos hp
  obtain ⟨u,hn⟩ := exists_ne (0 : solutions diracMatrices 0)
  let f := embed (false,0) u
  have he : operator f = frequency (false,0) • f :=
    Subtype.ext (angular_mode (false,0) u)
  have hne : f.val p₀ ≠ 0 := by
    intro hz
    apply hn
    apply sphereRestriction_injective diracMatrices 0
    rw [map_zero]
    funext q
    exact (ground_rigid f he q p₀).trans hz
  have hg : operator (U f) = frequency (false,0) • U f := by
    rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply, he, map_smul]
  apply lift_sign A h p₀ _ hd
  intro p
  have heq := ground_rigid (U f) hg p p₀
  rw [hu,hu,ground_rigid f he (antipode p) p₀,ground_rigid f he (antipode p₀) p₀] at heq
  obtain ⟨d,hb⟩ := fibre_scalar p (A p) (h p)
  obtain ⟨c,hc⟩ := fibre_scalar p₀ (A p₀) (h p₀)
  rw [hb,hc] at heq
  have hh := smul_left_injective ℂ hne heq
  exact ⟨1,one_ne_zero,fun v ↦ by simp [hb,hc,hh]⟩

/-- Equivariant fields on the sphere, with no choice of sign in the definition.
Here A p acts from the fibre at −p to the fibre at p. -/
def invariantFields (A : UnitSphere → Module.End ℂ Spinor) :
    Submodule ℂ (UnitSphere → Spinor) where
  carrier := {f | ∀ p, A p (f (antipode p)) = f p}
  zero_mem' := by intro p; simp
  add_mem' := by
    intro f g hf hg p
    rw [Pi.add_apply,map_add,hf,hg,Pi.add_apply]
  smul_mem' := by
    intro c f hf p
    rw [Pi.smul_apply,map_smul,hf,Pi.smul_apply]

/-- Positive minus negative multiplicity at absolute frequency `n + 2`.
Intersect after embedding both eigenspaces into the ambient space of fields. -/
def signedCount (A : UnitSphere → Module.End ℂ Spinor) (n : ℕ) : ℝ :=
  let dim := fun b ↦ (Module.finrank ℂ
    (((eigenspace operator (frequency (b,n))).map tower.subtype) ⊓
       invariantFields A : Submodule ℂ (UnitSphere → Spinor)) : ℝ)
  dim true - dim false

open scoped Topology

/-- The response computed directly from the invariant fields of a lift on the
algebraic tower. No analytic completion or physical lift is asserted. -/
def response (A : UnitSphere → Module.End ℂ Spinor) : ℂ :=
  let eta := Filter.limUnder (𝓝[<] (1 : ℝ))
    (fun r ↦ ∑' n : ℕ, signedCount A n * r ^ (n + 2))
  Complex.exp (-(Real.pi : ℂ) * Complex.I * (eta : ℂ) / 2)

/-- On the algebraic tower, either admissible sign gives an Abel phase of order
sixteen. The invariant fields reduce to the corresponding antipodal parity sector. -/
theorem order_of_lift (A : UnitSphere → Module.End ℂ Spinor)
    (h : ∀ p w v, A p (symbol (antipode p) (-w) v) = symbol p w (A p v))
    (hd : ∀ p v, A (antipode p) (A p v) = v)
    (U : Module.End ℂ tower) (hu : ∀ (f : tower) p, (U f).val p = A p (f.val (antipode p)))
    (hc : Commute operator U) : orderOf (response A) = 16 := by
  obtain ⟨l,hl⟩ := lift_of_operator A h hd U hu hc
  have eq : invariantFields A = eigenspace (LinearMap.funLeft ℂ Spinor antipode)
      (-(l.firstSign : ℂ)) := by
    ext f
    rw [mem_eigenspace_iff, funext_iff]
    change (∀ p, A p (f (antipode p)) = f p) ↔ ∀ p, f (antipode p) = -(l.firstSign : ℂ) • f p
    apply forall_congr'
    intro p
    rw [hl]
    cases l <;> simp [PinPlusSpectralResponse.Lift.firstSign, neg_eq_iff_eq_neg]
  have he : signedCount A = imbalance operator l := by
    funext n
    unfold signedCount
    rw [eq]
    rfl
  unfold response
  rw [he]
  exact phase_order l

private def pull : Module.End ℂ (UnitSphere → Spinor) :=
  LinearMap.funLeft ℂ Spinor antipode

private theorem pull_mode (i : Bool × ℕ) (u : solutions diracMatrices i.2) :
    ∃ c : ℂ, pull (mode i u) = c • mode i u := by
  rcases i with ⟨b,n⟩
  cases b
  · exact ⟨(-1 : ℂ)^n,funext (sphereRestriction_antipode diracMatrices n u)⟩
  · exact ⟨(-1 : ℂ)^(n+1),funext (radialRestriction_antipode diracMatrices n u)⟩

theorem pull_mem {f : UnitSphere → Spinor} (hf : f ∈ tower) : pull f ∈ tower := by
  refine Submodule.iSup_induction (fun i ↦ LinearMap.range (mode i))
    (motive := fun g ↦ pull g ∈ tower) hf ?_ ?_ ?_
  · rintro i _ ⟨u,rfl⟩
    obtain ⟨c,hc⟩ := pull_mode i u
    rw [hc]
    exact tower.smul_mem c (embed i u).property
  · simp
  · intro f g hf hg
    rw [map_add]
    exact tower.add_mem hf hg

def deckOp : Module.End ℂ tower := pull.restrict (fun _ ↦ pull_mem)

theorem deck_commute : Commute operator deckOp := by
  apply LinearMap.ext
  intro f
  have hm : f ∈ ⨆ i, LinearMap.range (embed i) := by rw [embed_span]; trivial
  refine Submodule.iSup_induction (fun i ↦ LinearMap.range (embed i))
    (motive := fun g ↦ (operator * deckOp) g = (deckOp * operator) g) hm ?_ ?_ ?_
  · rintro i _ ⟨u,rfl⟩
    obtain ⟨c,hc⟩ := pull_mode i u
    have h₁ : deckOp (embed i u) = c • embed i u := Subtype.ext hc
    have h₂ : operator (embed i u) = frequency i • embed i u := Subtype.ext (angular_mode i u)
    rw [Module.End.mul_apply,Module.End.mul_apply,h₁,h₂,map_smul,map_smul,h₁,h₂,smul_comm]
  · simp
  · intros f g h k
    rw [map_add,map_add,h,k]

/-- Both constant choices meet the algebraic hypotheses. -/
theorem both_signs (l : PinPlusSpectralResponse.Lift) :
    let c := -(l.firstSign : ℂ)
    let A := fun _ : UnitSphere ↦ c • (1 : Module.End ℂ Spinor)
    (∀ p w v, A p (symbol (antipode p) (-w) v) = symbol p w (A p v)) ∧
    (∀ p v, A (antipode p) (A p v) = v) ∧
    (∀ (f : tower) p, ((c • deckOp) f).val p = A p (f.val (antipode p))) ∧
    Commute operator (c • deckOp) := by
  refine ⟨?_,?_,fun _ _ ↦ rfl,deck_commute.smul_right _⟩
  · intro p w v
    rw [deck_symbol]
    simp [symbol]
  · intro p v
    cases l <;> simp [PinPlusSpectralResponse.Lift.firstSign]

end
end SKEFTHawking.PinPlusSymbol
