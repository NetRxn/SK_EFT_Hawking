import Mathlib
import SKEFTHawking.SPTClassification

/-!
# The gapped-interface statement for lattice models

`SPTClassification.TPFConjecture` quantifies over structures whose locality, symmetry and
ground-state fields are arbitrary propositions, so it holds without any construction
(`tpfConjecture_holds`). This module states the interface step of arXiv:2601.04304, Sec. 4,
step (ii), for actual lattice models.

* `LatticeSystem G D`: the algebra of local observables on `ℤ^D`, with fermion parity and a
  on-site symmetry `G`.
* `LatticeModel G D`: a system with a finite-range, bounded, even, symmetric interaction.
* `LatticeModel.UniquelyGapped`: there is exactly one infinite-volume ground state, and local
  excitations above it cost at least a fixed energy.
* `Interface M N`: a model that is `M` on the far left and `N` on the far right.
* `InterfaceStatement SamePhase`: a free-fermion model and a commuting-projector model in the same
  phase have a uniquely gapped interface.

* `TrivializationStatement AnomalyFree`: a model has a gapped interface with a product model exactly
  when it is anomaly-free.

`SamePhase` is a parameter. The source expects it to be equality of the topological response, which
is not defined here. `InterfaceStatement` does not mention anomaly cancellation, because the source uses
that only in step (iii), for the opposite boundary.

Results: `not_uniquelyGapped_of_projective` (two conserved local unitaries that commute only up to
a phase exclude a unique gapped ground state) and
`hasGappedInterface_self` (a uniquely gapped model has a gapped interface with itself).
-/

noncomputable section

namespace SKEFTHawking.GappedInterfaceStatement

open scoped ComplexOrder

/-! ## The existing statement holds without a construction -/

/-- `TPFConjecture` is provable, because every property in its conclusion is a free proposition. -/
theorem tpfConjecture_holds : TPFConjecture := fun _ _ =>
  ⟨⟨⟨True, True, True⟩, ⟨True, True, True⟩, True, True⟩, ⟨1, one_pos, True, True⟩,
    trivial, trivial, trivial, trivial⟩

/-! ## Lattice models -/

/-- Sites of the `D`-dimensional lattice. -/
abbrev Site (D : ℕ) := Fin D → ℤ

/-- The local observables of a lattice system on `ℤ^D` with symmetry `G`. -/
structure LatticeSystem (G : Type) [Group G] (D : ℕ) where
  /-- Local observables. -/
  Obs : Type
  [ring : NormedRing Obs]
  [starRing : StarRing Obs]
  [cstar : CStarRing Obs]
  [algebra : NormedAlgebra ℂ Obs]
  [starModule : StarModule ℂ Obs]
  /-- Observables supported in a finite region. -/
  loc : Finset (Site D) → StarSubalgebra ℂ Obs
  loc_mono : Monotone loc
  loc_empty : loc ∅ = ⊥
  exists_loc : ∀ a, ∃ X, a ∈ loc X
  /-- Fermion parity. -/
  parity : Obs ≃⋆ₐ[ℂ] Obs
  parity_invol : ∀ a, parity (parity a) = a
  parity_loc : ∀ X, ∀ a ∈ loc X, parity a ∈ loc X
  /-- The symmetry operator of a finite region. The symmetry is on-site: the operator of a region is
      the product of the operators of its parts, and each part represents `G` without phases. -/
  sym : G → Finset (Site D) → Obs
  sym_loc : ∀ g X, sym g X ∈ loc X
  sym_unitary : ∀ g X, star (sym g X) * sym g X = 1 ∧ sym g X * star (sym g X) = 1
  sym_even : ∀ g X, parity (sym g X) = sym g X
  sym_mul : ∀ g h X, sym (g * h) X = sym g X * sym h X
  sym_union : ∀ g X Y, Disjoint X Y → sym g (X ∪ Y) = sym g X * sym g Y
  /-- An even observable commutes with every observable in a disjoint region. -/
  even_commute : ∀ X Y, Disjoint X Y → ∀ a ∈ loc X, ∀ b ∈ loc Y, parity a = a → a * b = b * a

attribute [instance] LatticeSystem.ring LatticeSystem.starRing LatticeSystem.cstar
  LatticeSystem.algebra LatticeSystem.starModule

/-- A lattice system with a finite-range symmetric interaction. -/
structure LatticeModel (G : Type) [Group G] (D : ℕ) extends LatticeSystem G D where
  /-- The Hamiltonian term of each region. -/
  term : Finset (Site D) → Obs
  term_loc : ∀ X, term X ∈ loc X
  term_selfAdjoint : ∀ X, star (term X) = term X
  term_even : ∀ X, parity (term X) = term X
  term_symmetric : ∀ g X, sym g X * term X = term X * sym g X
  /-- The interaction has a finite range. -/
  finite_range : ∃ R : ℤ, ∀ X, term X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, ∀ i, |x i - y i| ≤ R
  bounded : ∃ J : ℝ, ∀ X, ‖term X‖ ≤ J

variable {G : Type} [Group G] {D : ℕ}

namespace LatticeModel

variable (M : LatticeModel G D)

/-- The commutator `[H, a]`. Only finitely many terms contribute (`finite_commutator`). -/
def commutator (a : M.Obs) : M.Obs := ∑ᶠ X, (M.term X * a - a * M.term X)

/-- Only finitely many Hamiltonian terms fail to commute with a local observable. -/
theorem finite_commutator (a : M.Obs) :
    (Function.support fun X => M.term X * a - a * M.term X).Finite := by
  classical
  obtain ⟨Y, hY⟩ := M.exists_loc a
  obtain ⟨R, hR⟩ := M.finite_range
  let B : Finset (Site D) := Y.biUnion fun y =>
    Fintype.piFinset fun i => Finset.Icc (y i - R) (y i + R)
  refine (B.powerset.finite_toSet).subset fun X hX => ?_
  have hne : M.term X ≠ 0 := by
    intro h; simp [h] at hX
  have hmeet : ¬ Disjoint X Y := by
    intro h
    exact hX (sub_eq_zero.mpr (M.even_commute X Y h _ (M.term_loc X) a hY (M.term_even X)))
  obtain ⟨y, hyX, hyY⟩ := Finset.not_disjoint_iff.mp hmeet
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
  intro x hx
  refine Finset.mem_biUnion.mpr ⟨y, hyY, Fintype.mem_piFinset.mpr fun i => ?_⟩
  have := abs_le.mp (hR X hne x hx y hyX i)
  exact Finset.mem_Icc.mpr ⟨by linarith [this.1], by linarith [this.2]⟩

/-- A state: a normalized positive functional on the local observables. -/
structure State where
  toFun : M.Obs →ₗ[ℂ] ℂ
  map_one : toFun 1 = 1
  nonneg : ∀ a, 0 ≤ toFun (star a * a)

variable {M}

/-- No local change lowers the energy of a ground state. -/
def State.IsGround (ω : M.State) : Prop :=
  ∀ a, 0 ≤ ω.toFun (star a * M.commutator a)

/-- Local excitations orthogonal to the state cost energy at least `γ`. -/
def State.HasGap (ω : M.State) (γ : ℝ) : Prop :=
  ∀ a, ω.toFun a = 0 → (γ : ℂ) * ω.toFun (star a * a) ≤ ω.toFun (star a * M.commutator a)

variable (M)

/-- There is exactly one ground state, and it has a positive gap. -/
def UniquelyGapped : Prop :=
  ∃ ω : M.State, ω.IsGround ∧ (∃ γ : ℝ, 0 < γ ∧ ω.HasGap γ) ∧
    ∀ ω' : M.State, ω'.IsGround → ω'.toFun = ω.toFun

/-- The terms are commuting projections. -/
def IsCommutingProjector : Prop :=
  (∀ X, M.term X * M.term X = M.term X) ∧
    ∀ X Y, M.term X * M.term Y = M.term Y * M.term X

/-- The observables are generated by fermion modes on the sites, and every term is quadratic in
    them. -/
def IsFreeFermion : Prop :=
  ∃ (n : ℕ) (c : Site D → Fin n → M.Obs),
    (∀ x i, M.parity (c x i) = -c x i) ∧
    (∀ x i y j, c x i * c y j + c y j * c x i = 0) ∧
    (∀ x i y j, c x i * star (c y j) + star (c y j) * c x i = if x = y ∧ i = j then 1 else 0) ∧
    (∀ X, M.loc X = StarAlgebra.adjoin ℂ {a | ∃ x ∈ X, ∃ i, a = c x i}) ∧
    ∀ X, M.term X ∈ Submodule.span ℂ
      ({1} ∪ {a | ∃ x i y j, a = star (c x i) * c y j ∨ a = c x i * c y j ∨
        a = star (c x i) * star (c y j)})

/-! ## Conserved unitaries and the unique ground state -/

variable {M}

theorem commutator_eq_zero {a : M.Obs} (h : ∀ X, M.term X * a = a * M.term X) :
    M.commutator a = 0 := by
  simp [commutator, h]

/-- A real line in the closed half-line of nonnegative numbers has zero slope. -/
private theorem slope_eq_zero {c w : ℂ} (h : ∀ s : ℝ, 0 ≤ c + s * w) : w = 0 := by
  have hc := (Complex.nonneg_iff.mp (by simpa using h 0)).2
  have him : w.im = 0 := by
    have := (Complex.nonneg_iff.mp (h 1)).2
    simp at this; linarith
  have hre : w.re = 0 := by
    by_contra hne
    have := (Complex.nonneg_iff.mp (h (-(c.re + 1) / w.re))).1
    simp only [Complex.add_re, Complex.re_ofReal_mul] at this
    rw [div_mul_cancel₀ _ hne] at this
    linarith
  exact Complex.ext hre him

/-- An observable of zero norm in a state has zero expectation after any other observable. -/
theorem State.map_mul_eq_zero (ω : M.State) {d : M.Obs} (hd : ω.toFun (star d * d) = 0)
    (b : M.Obs) : ω.toFun (b * d) = 0 := by
  have key : ∀ t : ℂ, 0 ≤ ω.toFun (b * star b) +
      (t * ω.toFun (b * d) + star t * ω.toFun (star d * star b)) := fun t => by
    have h := ω.nonneg (star b + t • d)
    have e : star (star b + t • d) * (star b + t • d) =
        b * star b + (t • (b * d) + star t • (star d * star b)) + (star t * t) • (star d * d) := by
      simp only [star_add, star_star, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        smul_add, mul_smul, smul_comm (star t) t]
      abel
    rw [e] at h
    simpa [hd] using h
  have h1 : ω.toFun (b * d) + ω.toFun (star d * star b) = 0 :=
    slope_eq_zero fun s => by simpa [mul_add] using key s
  have h2 : Complex.I * (ω.toFun (b * d) - ω.toFun (star d * star b)) = 0 :=
    slope_eq_zero fun s => by
      have := key (s * Complex.I)
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I] at this
      convert this using 2
      ring
  have h3 : ω.toFun (b * d) - ω.toFun (star d * star b) = 0 :=
    (mul_eq_zero.mp h2).resolve_left Complex.I_ne_zero
  linear_combination (h1 + h3) / 2

/-- In a gapped state, a conserved local unitary acts as a number. -/
theorem State.HasGap.mul_conserved {ω : M.State} {γ : ℝ} (hγ : 0 < γ) (h : ω.HasGap γ)
    {u : M.Obs} (hc : ∀ X, M.term X * u = u * M.term X) (b : M.Obs) :
    ω.toFun (b * u) = ω.toFun b * ω.toFun u := by
  set z := ω.toFun u with hz
  have h0 : ω.toFun (u - z • 1) = 0 := by
    rw [map_sub, map_smul, ω.map_one]; simp [hz]
  have hcomm : M.commutator (u - z • 1) = 0 := by
    refine commutator_eq_zero fun X => ?_
    rw [mul_sub, sub_mul, hc X, mul_smul_one, smul_one_mul]
  have h1 := h _ h0
  rw [hcomm, mul_zero, map_zero] at h1
  have h2 : ω.toFun (star (u - z • 1) * (u - z • 1)) = 0 := by
    refine le_antisymm ?_ (ω.nonneg _)
    have hγ' : (0 : ℂ) < (γ : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv]; exact_mod_cast inv_pos.mpr hγ
    have h2 := mul_le_mul_of_nonneg_left h1 hγ'.le
    rwa [mul_zero, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hγ.ne'), one_mul] at h2
  have h3 := ω.map_mul_eq_zero h2 b
  rw [mul_sub, mul_smul_one, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h3
  rw [h3, mul_comm]

/-- **Two conserved local unitaries that commute only up to a phase `c ≠ 1` exclude a gapped
    state.** This is how a projective symmetry action at an interface prevents a trivial gap. -/
theorem State.not_hasGap_of_projective (ω : M.State) {u v : M.Obs} {c : ℂ} (hc : c ≠ 1)
    (hu : star u * u = 1) (hv : star v * v = 1) (huv : u * v = c • (v * u))
    (hcu : ∀ X, M.term X * u = u * M.term X) (hcv : ∀ X, M.term X * v = v * M.term X)
    {γ : ℝ} (hγ : 0 < γ) : ¬ ω.HasGap γ := by
  intro h
  have eu := h.mul_conserved hγ hcu
  have ev := h.mul_conserved hγ hcv
  have nu : ω.toFun u ≠ 0 := by
    intro h0; have := eu (star u); rw [hu, ω.map_one, h0, mul_zero] at this; exact one_ne_zero this
  have nv : ω.toFun v ≠ 0 := by
    intro h0; have := ev (star v); rw [hv, ω.map_one, h0, mul_zero] at this; exact one_ne_zero this
  have h1 := ev u
  rw [huv, map_smul, eu v, smul_eq_mul] at h1
  exact hc (mul_right_cancel₀ (mul_ne_zero nv nu) (by linear_combination h1))

theorem not_uniquelyGapped_of_projective {u v : M.Obs} {c : ℂ} (hc : c ≠ 1)
    (hu : star u * u = 1) (hv : star v * v = 1) (huv : u * v = c • (v * u))
    (hcu : ∀ X, M.term X * u = u * M.term X) (hcv : ∀ X, M.term X * v = v * M.term X) :
    ¬ M.UniquelyGapped := by
  rintro ⟨ω, -, ⟨γ, hγ, h⟩, -⟩
  exact ω.not_hasGap_of_projective hc hu hv huv hcu hcv hγ h

end LatticeModel

/-! ## Interfaces -/

/-- Two models have the same observables, symmetry and interaction on the regions inside `P`. -/
structure AgreesOn (M N : LatticeModel G D) (P : Site D → Prop) where
  iso : ∀ X : Finset (Site D), (∀ x ∈ X, P x) → M.loc X ≃⋆ₐ[ℂ] N.loc X
  iso_mono : ∀ X Y hX hY (h : X ⊆ Y) (a : M.loc X),
    (iso Y hY ⟨a, M.loc_mono h a.2⟩ : N.Obs) = iso X hX a
  iso_parity : ∀ X hX (a : M.loc X),
    (iso X hX ⟨M.parity a, M.parity_loc X a a.2⟩ : N.Obs) = N.parity (iso X hX a)
  iso_sym : ∀ X hX g, (iso X hX ⟨M.sym g X, M.sym_loc g X⟩ : N.Obs) = N.sym g X
  iso_term : ∀ X hX, (iso X hX ⟨M.term X, M.term_loc X⟩ : N.Obs) = N.term X

/-- A model agrees with itself on every region. -/
def AgreesOn.refl (M : LatticeModel G D) (P : Site D → Prop) : AgreesOn M M P where
  iso X _ := StarAlgEquiv.refl ℂ (M.loc X)
  iso_mono _ _ _ _ _ _ := rfl
  iso_parity _ _ _ := rfl
  iso_sym _ _ _ := rfl
  iso_term _ _ := rfl

/-- A model on `ℤ^(D+1)` that is `M` to the left of a strip and `N` to the right of it. The strip
    can contain any observables and any symmetric finite-range interaction. -/
structure Interface (M N : LatticeModel G (D + 1)) where
  model : LatticeModel G (D + 1)
  width : ℤ
  left : AgreesOn M model fun x => x 0 ≤ -width
  right : AgreesOn N model fun x => width ≤ x 0

/-- Some interface between the two models has a unique gapped ground state. -/
def HasGappedInterface (M N : LatticeModel G (D + 1)) : Prop :=
  ∃ I : Interface M N, I.model.UniquelyGapped

/-- **The interface statement.** A free-fermion model and a commuting-projector model in the same
    phase have a gapped symmetric interface with a unique ground state. -/
def InterfaceStatement (SamePhase : LatticeModel G (D + 1) → LatticeModel G (D + 1) → Prop) :
    Prop :=
  ∀ M N : LatticeModel G (D + 1), M.IsFreeFermion → N.IsCommutingProjector →
    M.UniquelyGapped → N.UniquelyGapped → SamePhase M N → HasGappedInterface M N

/-- The terms of a product model act on single sites, so its ground state is a product state. -/
def LatticeModel.IsProduct (M : LatticeModel G D) : Prop := ∀ X, M.term X ≠ 0 → X.card ≤ 1

/-- **The trivialization statement.** A uniquely gapped model has a gapped interface with some
    product model exactly when it is anomaly-free. This is the form that the papers state for the
    `4+1`-dimensional slab. `AnomalyFree` is a parameter for the same reason as `SamePhase`. -/
def TrivializationStatement (AnomalyFree : LatticeModel G (D + 1) → Prop) : Prop :=
  ∀ M : LatticeModel G (D + 1), M.UniquelyGapped →
    ((∃ P : LatticeModel G (D + 1), P.IsProduct ∧ P.UniquelyGapped ∧ HasGappedInterface M P) ↔
      AnomalyFree M)

/-- A uniquely gapped model has a gapped interface with itself. -/
theorem hasGappedInterface_self {M : LatticeModel G (D + 1)} (h : M.UniquelyGapped) :
    HasGappedInterface M M :=
  ⟨⟨M, 0, .refl M _, .refl M _⟩, h⟩
end SKEFTHawking.GappedInterfaceStatement
