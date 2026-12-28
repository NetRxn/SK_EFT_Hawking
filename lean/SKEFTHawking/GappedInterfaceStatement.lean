import Mathlib
import SKEFTHawking.SPTClassification

/-!
# The gapped-interface statement for lattice models

`SPTClassification.TPFConjecture` quantifies over structures whose locality, symmetry and
ground-state fields are arbitrary propositions, so it holds without any construction
(`tpfConjecture_holds`). This module states the interface step of arXiv:2601.04304, Sec. 4,
step (ii), for lattice models.

## Definitions

* `LatticeSystem G D`: the local observables on `ℤ^D`, with fermion parity and an on-site symmetry
  `G`. The observables of a finite region are all bounded operators on a separable Hilbert space,
  so infinite-dimensional sites such as rotors are included.
* `LatticeModel G D`: a system with a finite-range, bounded, even, symmetric interaction.
* `LatticeModel.State`: a state that is normal on every finite region. Without normality a rotor
  site has further ground states at infinite angular momentum.
* `LatticeModel.UniquelyGapped`: there is exactly one infinite-volume ground state, and local
  excitations above it cost at least a fixed energy.
* `Interface M N`: a model that is `M` on the far left and `N` on the far right.
* `SamePhase`: the two models are connected by a gapped symmetric path after each is stacked with a
  product model.
* `InterfaceStatement R`: a free-fermion model and a commuting-projector model that are related by
  `R` have a uniquely gapped interface.
* `TrivializationStatement R`: a model has a gapped interface with a product model exactly when it
  satisfies `R`.

## Which relation

The content of both statements depends on `R`. For some choices they hold by definition, for example
when `R` says that a gapped interface exists. The source's relation is "representatives of the same
SPT phase", and `SamePhase` is the definition of it here, which does not mention interfaces. The
closed form is `FreeCommutingInterface`. The source argues from equal topological responses that its
two models are in the same phase. That response is not defined here. `InterfaceStatement` does not
mention anomaly cancellation, because the source uses that only in step (iii), for the opposite
boundary. The case of the source is `FreeCommutingInterface (Circle × Circle) 3`.

Paths and interfaces have exactly finite range, where the usual notion of a phase allows quasi-local
tails. This makes both the hypothesis and the conclusion of `FreeCommutingInterface` stricter, so it is
neither weaker nor stronger than the claim of the source in an obvious way. The dimension of a site
has no uniform bound, so the strip of an interface can have sites of growing dimension.

## Results

* `not_uniquelyGapped_of_projective`: two conserved local unitaries that commute only up to a phase
  exclude a unique gapped ground state. They have finite support, so this applies to interfaces
  between chains and to other point-like defects, not to the edge of a higher-dimensional model.
* `siteModel_uniquelyGapped`: a commuting-projector model with one occupied site, whose Hilbert space
  is any nonzero separable one, satisfies the definition. The symmetry acts trivially on it.
* `hasGappedInterface_self`, `samePhase_refl`: a uniquely gapped model has a gapped interface with
  itself and is in the same phase as itself.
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

/-- A functional is normal on the algebra `A` if it is additive on every family of orthogonal
    projections in `A` that exhausts `A`. -/
def IsNormalOn {O : Type} [NormedRing O] [StarRing O] [NormedAlgebra ℂ O] [StarModule ℂ O]
    (A : StarSubalgebra ℂ O) (f : O →ₗ[ℂ] ℂ) : Prop :=
  ∀ (ι : Type) (p : ι → O), (∀ i, p i ∈ A) → (∀ i, IsStarProjection (p i)) →
    (Pairwise fun i j => p i * p j = 0) → (∀ a ∈ A, (∀ i, p i * a = 0) → a = 0) →
    HasSum (fun i => f (p i)) (f 1)

/-- The local observables of a lattice system on `ℤ^D` with symmetry `G`. -/
structure LatticeSystem (G : Type) [Group G] [TopologicalSpace G] (D : ℕ) where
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
  /-- The observables of a region are all bounded operators on a separable Hilbert space. A site with
      a single Majorana mode is excluded. Majorana modes must be grouped in pairs. -/
  loc_type_one : ∀ X, ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : TopologicalSpace.SeparableSpace H),
    Nonempty (loc X ≃⋆ₐ[ℂ] (H →L[ℂ] H))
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
  /-- The representation of the symmetry on a region is continuous. -/
  sym_continuous : ∀ X (f : Obs →ₗ[ℂ] ℂ), (∀ a, 0 ≤ f (star a * a)) → IsNormalOn (loc X) f →
    Continuous fun g => f (sym g X)
  /-- An even observable commutes with every observable in a disjoint region. -/
  even_commute : ∀ X Y, Disjoint X Y → ∀ a ∈ loc X, ∀ b ∈ loc Y, parity a = a → a * b = b * a
  /-- Odd observables in disjoint regions anticommute. -/
  odd_anticommute : ∀ X Y, Disjoint X Y → ∀ a ∈ loc X, ∀ b ∈ loc Y, parity a = -a →
    parity b = -b → a * b = -(b * a)
  /-- A region has no observables beyond those of its parts: an even observable of `X ∪ Y` that
      commutes with all of `X` belongs to `Y`. -/
  even_commutant : ∀ X Y, Disjoint X Y → ∀ a ∈ loc (X ∪ Y), parity a = a →
    (∀ b ∈ loc X, a * b = b * a) → a ∈ loc Y

attribute [instance] LatticeSystem.ring LatticeSystem.starRing LatticeSystem.cstar
  LatticeSystem.algebra LatticeSystem.starModule

variable {G : Type} [Group G] [TopologicalSpace G] {D : ℕ}

/-- A finite-range symmetric interaction. -/
structure Interaction (S : LatticeSystem G D) where
  /-- The Hamiltonian term of each region. -/
  term : Finset (Site D) → S.Obs
  term_loc : ∀ X, term X ∈ S.loc X
  /-- The interaction contains no constant. Two models that differ by a constant have the same
      dynamics, but they would disagree on the empty region. -/
  term_empty : term ∅ = 0
  term_selfAdjoint : ∀ X, star (term X) = term X
  term_even : ∀ X, S.parity (term X) = term X
  term_symmetric : ∀ g X, S.sym g X * term X = term X * S.sym g X
  /-- The interaction has a finite range. -/
  finite_range : ∃ R : ℤ, ∀ X, term X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, ∀ i, |x i - y i| ≤ R
  bounded : ∃ J : ℝ, ∀ X, ‖term X‖ ≤ J

/-- A lattice system with an interaction. -/
structure LatticeModel (G : Type) [Group G] [TopologicalSpace G] (D : ℕ) extends
  LatticeSystem G D, Interaction toLatticeSystem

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

/-- A state: a normalized positive functional on the local observables that is normal on every
    finite region. -/
structure State where
  toFun : M.Obs →ₗ[ℂ] ℂ
  map_one : toFun 1 = 1
  nonneg : ∀ a, 0 ≤ toFun (star a * a)
  normal : ∀ X, IsNormalOn (M.loc X) toFun

variable {M}

/-- No local change lowers the energy of a ground state. -/
def State.IsGround (ω : M.State) : Prop :=
  ∀ a, 0 ≤ ω.toFun (star a * M.commutator a)

/-- Local excitations orthogonal to the state cost energy at least `γ`. -/
def State.HasGap (ω : M.State) (γ : ℝ) : Prop :=
  ∀ a, ω.toFun a = 0 → (γ : ℂ) * ω.toFun (star a * a) ≤ ω.toFun (star a * M.commutator a)

variable (M)

/-- There is exactly one ground state, and it has the gap `γ`. -/
def UniquelyGappedBy (γ : ℝ) : Prop :=
  ∃ ω : M.State, ω.IsGround ∧ ω.HasGap γ ∧ ∀ ω' : M.State, ω'.IsGround → ω'.toFun = ω.toFun

/-- There is exactly one ground state, and it has a positive gap. -/
def UniquelyGapped : Prop := ∃ γ : ℝ, 0 < γ ∧ M.UniquelyGappedBy γ

/-- The terms are commuting projections. -/
def IsCommutingProjector : Prop :=
  (∀ X, M.term X * M.term X = M.term X) ∧
    ∀ X Y, M.term X * M.term Y = M.term Y * M.term X

/-- The observables are generated by fermion modes on the sites, every term is quadratic in them, and
    the symmetry acts linearly on them. -/
def IsFreeFermion : Prop :=
  ∃ (n : ℕ) (c : Site D → Fin n → M.Obs),
    (∀ x i, M.parity (c x i) = -c x i) ∧
    (∀ x i y j, c x i * c y j + c y j * c x i = 0) ∧
    (∀ x i y j, c x i * star (c y j) + star (c y j) * c x i = if x = y ∧ i = j then 1 else 0) ∧
    (∀ X, M.loc X = StarAlgebra.adjoin ℂ {a | ∃ x ∈ X, ∃ i, a = c x i}) ∧
    (∀ g x i, M.sym g {x} * c x i * star (M.sym g {x}) ∈ Submodule.span ℂ
      ({a | ∃ j, a = c x j ∨ a = star (c x j)})) ∧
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

/-- The same on the left, for the adjoint. -/
theorem State.map_star_mul_eq_zero (ω : M.State) {d : M.Obs} (hd : ω.toFun (star d * d) = 0)
    (b : M.Obs) : ω.toFun (star d * b) = 0 := by
  have h := ω.map_mul_eq_zero hd (star b)
  have key : ∀ t : ℂ, 0 ≤ ω.toFun (star b * b) +
      (t * ω.toFun (star b * d) + star t * ω.toFun (star d * b)) := fun t => by
    have h := ω.nonneg (b + t • d)
    have e : star (b + t • d) * (b + t • d) =
        star b * b + (t • (star b * d) + star t • (star d * b)) + (star t * t) • (star d * d) := by
      simp only [star_add, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        smul_add, mul_smul, smul_comm (star t) t]
      abel
    rw [e] at h
    simpa [hd] using h
  exact slope_eq_zero fun s => by simpa [h] using key s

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
    state.** This is how a projective symmetry action at the interface of two chains prevents a
    trivial gap. -/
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

/-- The same obstruction for a model. The unitaries have finite support, so the theorem does not
    apply to a symmetry action along an extended edge. -/
theorem not_uniquelyGapped_of_projective {u v : M.Obs} {c : ℂ} (hc : c ≠ 1)
    (hu : star u * u = 1) (hv : star v * v = 1) (huv : u * v = c • (v * u))
    (hcu : ∀ X, M.term X * u = u * M.term X) (hcv : ∀ X, M.term X * v = v * M.term X) :
    ¬ M.UniquelyGapped := by
  rintro ⟨γ, hγ, ω, -, h, -⟩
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

/-! ## Phases -/

/-- The terms of a product model act on single sites. -/
def LatticeModel.IsProduct (M : LatticeModel G D) : Prop := ∀ X, M.term X ≠ 0 → X.card ≤ 1

/-- `P` consists of `M` and `A` on the same lattice without a coupling between them. -/
structure IsStack (M A P : LatticeModel G D) where
  left : M.Obs →⋆ₐ[ℂ] P.Obs
  right : A.Obs →⋆ₐ[ℂ] P.Obs
  left_injective : Function.Injective left
  right_injective : Function.Injective right
  left_loc : ∀ X, ∀ a ∈ M.loc X, left a ∈ P.loc X
  right_loc : ∀ X, ∀ a ∈ A.loc X, right a ∈ P.loc X
  left_parity : ∀ a, P.parity (left a) = left (M.parity a)
  right_parity : ∀ a, P.parity (right a) = right (A.parity a)
  even_left_commute : ∀ a b, M.parity a = a → left a * right b = right b * left a
  even_right_commute : ∀ a b, A.parity b = b → left a * right b = right b * left a
  odd_anticommute : ∀ a b, M.parity a = -a → A.parity b = -b → left a * right b = -(right b * left a)
  /-- `P` has no observables beyond those of `M` and `A`. -/
  even_commutant : ∀ X, ∀ a ∈ P.loc X, P.parity a = a →
    (∀ b ∈ M.loc X, a * left b = left b * a) → ∃ c ∈ A.loc X, right c = a
  sym_eq : ∀ g X, P.sym g X = left (M.sym g X) * right (A.sym g X)
  term_eq : ∀ X, P.term X = left (M.term X) + right (A.term X)

/-- A continuous path of symmetric interactions with a uniform range and a uniform gap. Continuity is
    uniform over the regions. Otherwise a path could shift layers to infinity in a finite time and
    connect a stack of layers to a product model. -/
structure GappedPath (P Q : LatticeModel G D) where
  system : LatticeSystem G D
  path : unitInterval → Interaction system
  continuous : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ s t, dist s t < δ →
    ∀ X, ‖(path s).term X - (path t).term X‖ < ε
  finite_range : ∃ R : ℤ, ∀ t X, (path t).term X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, ∀ i, |x i - y i| ≤ R
  bounded : ∃ J : ℝ, ∀ t X, ‖(path t).term X‖ ≤ J
  gapped : ∃ γ : ℝ, 0 < γ ∧ ∀ t, LatticeModel.UniquelyGappedBy ⟨system, path t⟩ γ
  start : AgreesOn P ⟨system, path 0⟩ fun _ => True
  finish : AgreesOn Q ⟨system, path 1⟩ fun _ => True

/-- The models are connected by a gapped symmetric path after each is stacked with a uniquely gapped
    product model. All interactions on the path have a finite range. -/
def SamePhase (M N : LatticeModel G D) : Prop :=
  ∃ A B P Q : LatticeModel G D, (A.IsProduct ∧ A.UniquelyGapped) ∧ (B.IsProduct ∧ B.UniquelyGapped) ∧
    Nonempty (IsStack M A P) ∧ Nonempty (IsStack N B Q) ∧ Nonempty (GappedPath P Q)

/-! ## The statements -/

/-- **The interface statement.** A free-fermion model and a commuting-projector model that are
    related by `R` have a gapped symmetric interface with a unique ground state. -/
def InterfaceStatement (R : LatticeModel G (D + 1) → LatticeModel G (D + 1) → Prop) : Prop :=
  ∀ M N : LatticeModel G (D + 1), M.IsFreeFermion → N.IsCommutingProjector →
    M.UniquelyGapped → N.UniquelyGapped → R M N → HasGappedInterface M N

/-- **The general form of step (ii) of the source**, for the definitions in this file. To apply it to a
    given pair, one must also show that the two models satisfy its hypotheses, including `SamePhase`.
    The source expects that for its pair and does not prove it. Nothing here proves or refutes this
    statement. -/
def FreeCommutingInterface (G : Type) [Group G] [TopologicalSpace G] (D : ℕ) : Prop :=
  InterfaceStatement (G := G) (D := D) SamePhase

/-- **The trivialization statement.** A uniquely gapped model has a gapped interface with some
    product model exactly when it satisfies `R`. The papers state this form, with "the bulk anomaly
    cancels" for `R`. Here `M` is any uniquely gapped model, so `R` must include gravitational
    anomalies. -/
def TrivializationStatement (R : LatticeModel G (D + 1) → Prop) : Prop :=
  ∀ M : LatticeModel G (D + 1), M.UniquelyGapped →
    ((∃ P : LatticeModel G (D + 1), P.IsProduct ∧ P.UniquelyGapped ∧ HasGappedInterface M P) ↔ R M)

/-- A uniquely gapped model has a gapped interface with itself. -/
theorem hasGappedInterface_self {M : LatticeModel G (D + 1)} (h : M.UniquelyGapped) :
    HasGappedInterface M M :=
  ⟨⟨M, 0, .refl M _, .refl M _⟩, h⟩

/-! ## Models that satisfy the definitions -/

section siteModel

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open InnerProductSpace
open scoped InnerProductSpace

private theorem ofId_bijective : Function.Bijective (StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)) := by
  refine ⟨(algebraMap ℂ (ℂ →L[ℂ] ℂ)).injective, fun a => ⟨a 1, ?_⟩⟩
  ext
  show algebraMap ℂ (ℂ →L[ℂ] ℂ) (a 1) 1 = a 1
  simp [Algebra.algebraMap_eq_smul_one]

private theorem bot_type_one {O : Type} [NormedRing O] [StarRing O] [NormedAlgebra ℂ O]
    [StarModule ℂ O] [Nontrivial O] : Nonempty ((⊥ : StarSubalgebra ℂ O) ≃⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ)) := by
  have h1 : Function.Bijective (StarAlgHom.ofId ℂ (⊥ : StarSubalgebra ℂ O)) := by
    refine ⟨(algebraMap ℂ (⊥ : StarSubalgebra ℂ O)).injective, ?_⟩
    rintro ⟨a, ha⟩
    obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.mp ha
    exact ⟨c, rfl⟩
  exact ⟨(StarAlgEquiv.ofBijective _ h1).symm.trans (StarAlgEquiv.ofBijective _ ofId_bijective)⟩

private theorem top_type_one {O : Type} [NormedRing O] [StarRing O] [NormedAlgebra ℂ O]
    [StarModule ℂ O] : Nonempty ((⊤ : StarSubalgebra ℂ O) ≃⋆ₐ[ℂ] O) :=
  ⟨StarAlgEquiv.ofBijective (⊤ : StarSubalgebra ℂ O).subtype
    ⟨Subtype.val_injective, fun a => ⟨⟨a, trivial⟩, rfl⟩⟩⟩

private theorem type_one_of_eq [TopologicalSpace.SeparableSpace H] [Nontrivial H]
    {A : StarSubalgebra ℂ (H →L[ℂ] H)} (h : A = ⊤ ∨ A = ⊥) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K), Nonempty (A ≃⋆ₐ[ℂ] (K →L[ℂ] K)) := by
  rcases h with rfl | rfl
  · exact ⟨H, _, _, inferInstance, inferInstance, top_type_one⟩
  · exact ⟨ℂ, _, _, inferInstance, inferInstance, bot_type_one⟩

private theorem mem_bot_of_commute {a : H →L[ℂ] H} (h : ∀ b, a * b = b * a) :
    a ∈ (⊥ : StarSubalgebra ℂ (H →L[ℂ] H)) := by
  have h1 : a ∈ Subalgebra.center ℂ (H →L[ℂ] H) :=
    Subalgebra.mem_center_iff.2 fun b => (h b).symm
  rw [Algebra.IsCentral.center_eq_bot] at h1
  exact h1

/-- One site with the Hilbert space `H` and the Hamiltonian `1 − |v⟩⟨v|`. For an infinite-dimensional
    `H` this is a rotor site. -/
def siteModel [TopologicalSpace.SeparableSpace H] [Nontrivial H] (v : H) : LatticeModel G D := by
  classical
  exact
  { Obs := H →L[ℂ] H
    loc := fun X => if (0 : Site D) ∈ X then ⊤ else ⊥
    loc_mono := by
      intro X Y h
      by_cases hx : (0 : Site D) ∈ X
      · simp [hx, h hx]
      · simp [hx]
    loc_empty := by simp
    exists_loc := fun a => ⟨{0}, by simp⟩
    loc_type_one := by
      intro X
      by_cases hx : (0 : Site D) ∈ X
      · exact type_one_of_eq (Or.inl (ite_eq_left hx))
      · exact type_one_of_eq (Or.inr (ite_eq_right hx))
    parity := StarAlgEquiv.refl ℂ _
    parity_invol := fun _ => rfl
    parity_loc := fun _ _ h => h
    sym := fun _ _ => 1
    sym_loc := fun _ _ => one_mem _
    sym_unitary := by simp
    sym_even := by simp
    sym_mul := by simp
    sym_union := by simp
    sym_continuous := fun _ _ _ _ => continuous_const
    even_commute := by
      intro X Y hd a ha b hb _
      by_cases hx : (0 : Site D) ∈ X
      · have hy : (0 : Site D) ∉ Y := Finset.disjoint_left.mp hd hx
        simp only [hy, ite_false] at hb
        obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.mp hb
        exact (Algebra.commutes c a).symm
      · simp only [hx, ite_false] at ha
        obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.mp ha
        exact Algebra.commutes c b
    odd_anticommute := by
      intro X Y _ a _ b _ ha _
      have h0 : a = 0 := by
        have h2 : (2 : ℂ) • a = 0 := by
          rw [two_smul]; nth_rw 1 [show a = -a from ha]; simp
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      simp [h0]
    even_commutant := by
      intro X Y hd a ha _ hc
      by_cases hy : (0 : Site D) ∈ Y
      · simp [hy]
      · by_cases hx : (0 : Site D) ∈ X
        · simp only [hx, ite_true] at hc
          simp only [hy, ite_false]
          exact mem_bot_of_commute fun b => hc b trivial
        · simpa [hx, hy] using ha
    term := fun X => if X = {0} then 1 - rankOne ℂ v v else 0
    term_loc := by
      intro X; by_cases h : X = {0}
      · simp [h]
      · simp only [h, ite_false]; exact zero_mem _
    term_empty := by simp [(Finset.singleton_ne_empty (0 : Site D)).symm]
    term_selfAdjoint := by
      intro X; split_ifs
      · simp [ContinuousLinearMap.star_eq_adjoint]
      · simp
    term_even := fun _ => rfl
    term_symmetric := by simp
    finite_range := ⟨0, by
      intro X h x hx y hy i
      have : X = {0} := by by_contra hh; simp [hh] at h
      subst this
      simp only [Finset.mem_singleton] at hx hy
      simp [hx, hy]⟩
    bounded := ⟨‖(1 - rankOne ℂ v v : H →L[ℂ] H)‖, by intro X; split_ifs <;> simp⟩ }

/-- Orthogonal projections that annihilate no common vector resolve the identity. -/
private theorem hasSum_projections {ι : Type} {p : ι → H →L[ℂ] H}
    (hp : ∀ i, IsStarProjection (p i)) (ho : Pairwise fun i j => p i * p j = 0)
    (ht : ∀ x, (∀ i, p i x = 0) → x = 0) (x : H) : HasSum (fun i => p i x) x := by
  classical
  have idem : ∀ i y, p i (p i y) = p i y := fun i y =>
    DFunLike.congr_fun (hp i).isIdempotentElem y
  have orth : ∀ {i j}, i ≠ j → ∀ y, p i (p j y) = 0 := fun h y => DFunLike.congr_fun (ho h) y
  have symm : ∀ i y z, ⟪p i y, z⟫_ℂ = ⟪y, p i z⟫_ℂ := fun i y z => by
    have h := (hp i).isSelfAdjoint
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at h
    conv_lhs => rw [← h]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  let F : ι → Submodule ℂ H := fun i => LinearMap.ker ((1 - p i : H →L[ℂ] H) : H →ₗ[ℂ] H)
  have memF : ∀ {i y}, y ∈ F i ↔ p i y = y := fun {i y} => by
    show y - p i y = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
  have : ∀ i, CompleteSpace (F i) := fun i =>
    (ContinuousLinearMap.isClosed_ker (1 - p i)).completeSpace_coe
  have hF : IsHilbertSum ℂ (fun i => F i) fun i => (F i).subtypeₗᵢ := by
    refine IsHilbertSum.mkInternal (F := F) (fun i j hij y z => ?_) ?_
    · show ⟪(y : H), (z : H)⟫_ℂ = 0
      rw [← memF.1 y.2, symm, ← memF.1 z.2, orth hij, inner_zero_right]
    · rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro y hy
      refine ht y fun i => ?_
      have h1 : p i y ∈ ⨆ i, F i := Submodule.mem_iSup_of_mem i (memF.2 (idem i y))
      have h2 := (Submodule.mem_orthogonal _ _).1 hy _ h1
      rw [symm, ← idem, ← symm] at h2
      exact inner_self_eq_zero.1 h2
  have hs := hF.hasSum_linearIsometryEquiv_symm (hF.linearIsometryEquiv x)
  rw [LinearIsometryEquiv.symm_apply_apply] at hs
  have e : ∀ j, p j x = (hF.linearIsometryEquiv x j : H) := fun j => by
    refine ((p j).hasSum hs).unique ?_
    convert hasSum_ite_eq j (hF.linearIsometryEquiv x j : H) using 2 with i
    show p j (hF.linearIsometryEquiv x i : H) = _
    split_ifs with h
    · subst h; exact memF.1 (hF.linearIsometryEquiv x i).2
    · rw [← memF.1 (hF.linearIsometryEquiv x i).2, orth (Ne.symm h)]
  exact hs.congr_fun e

private theorem rank_star (x y : H) : star (rankOne ℂ x y) = rankOne ℂ y x := by
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]

variable [TopologicalSpace.SeparableSpace H] [Nontrivial H] (v : H)

local notation "𝓜" => (siteModel v : LatticeModel G D)

private theorem siteModel_commutator (a : H →L[ℂ] H) : (𝓜).commutator a =
    (a * rankOne ℂ v v - rankOne ℂ v v * a : H →L[ℂ] H) := by
  classical
  unfold LatticeModel.commutator
  rw [finsum_eq_single _ ({0} : Finset (Site D))]
  · show ((if ({0} : Finset (Site D)) = {0} then (1 - rankOne ℂ v v : H →L[ℂ] H) else 0) * a
      - a * (if ({0} : Finset (Site D)) = {0} then (1 - rankOne ℂ v v : H →L[ℂ] H) else 0)) = _
    simp only [ite_true]; noncomm_ring
  · intro X hX
    show ((if X = {0} then (1 - rankOne ℂ v v : H →L[ℂ] H) else 0) * a
      - a * (if X = {0} then (1 - rankOne ℂ v v : H →L[ℂ] H) else 0)) = _
    simp only [hX, ite_false, zero_mul, mul_zero, sub_zero]; rfl

/-- The vector state of `v`. -/
private def siteState (hv : ‖v‖ = 1) : (𝓜).State where
  toFun := ((innerSL ℂ v : H →L[ℂ] ℂ) : H →ₗ[ℂ] ℂ) ∘ₗ
    ((ContinuousLinearMap.apply ℂ H v : (H →L[ℂ] H) →L[ℂ] H) : (H →L[ℂ] H) →ₗ[ℂ] H)
  map_one := by
    show ⟪v, v⟫_ℂ = 1
    simp [inner_self_eq_norm_sq_to_K, hv]
  nonneg := fun (a : H →L[ℂ] H) => by
    show 0 ≤ ⟪v, (star a * a : H →L[ℂ] H) v⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    exact Complex.zero_le_real.mpr (sq_nonneg ‖a v‖) |>.trans_eq (by push_cast; rfl)
  normal := by
    intro X ι p hpX hp ho ht
    have ht' : ∀ x : H, (∀ i, (show H →L[ℂ] H from p i) x = 0) → x = 0 := by
      intro x hx
      by_cases h0 : (0 : Site D) ∈ X
      · have h1 := ht (rankOne ℂ x x) (by
          show _ ∈ (if (0 : Site D) ∈ X then ⊤ else ⊥ : StarSubalgebra ℂ (H →L[ℂ] H))
          simp [h0]) fun i => by
            refine ContinuousLinearMap.ext fun y => ?_
            show (show H →L[ℂ] H from p i) (⟪x, y⟫_ℂ • x) = 0
            rw [map_smul, hx, smul_zero]
        exact (rankOne_eq_zero.1 h1).elim id id
      · have hs : ∀ i, ∃ c : ℂ, (algebraMap ℂ (H →L[ℂ] H) c) = p i := fun i => by
          have h := hpX i
          change _ ∈ (if (0 : Site D) ∈ X then ⊤ else ⊥ : StarSubalgebra ℂ (H →L[ℂ] H)) at h
          rw [ite_eq_right h0] at h
          exact StarSubalgebra.mem_bot.1 h
        by_contra hx0
        have hz : ∀ i, p i = 0 := fun i => by
          obtain ⟨c, hc⟩ := hs i
          have h := hx i
          rw [show (show H →L[ℂ] H from p i) = algebraMap ℂ (H →L[ℂ] H) c from hc.symm] at h
          have hc0 : c = 0 := by
            have : c • x = 0 := by simpa [Algebra.algebraMap_eq_smul_one] using h
            exact (smul_eq_zero.1 this).resolve_right hx0
          rw [← hc, hc0, map_zero]; rfl
        have h1 := ht 1 (one_mem _) fun i => by rw [hz i, zero_mul]
        exact one_ne_zero (α := H →L[ℂ] H) h1
    exact (innerSL ℂ v : H →L[ℂ] ℂ).hasSum (hasSum_projections hp ho ht' v)

private theorem siteState_energy (hv : ‖v‖ = 1) (a : H →L[ℂ] H) :
    (siteState v hv : (𝓜).State).toFun (star (show (𝓜).Obs from a) * (𝓜).commutator a) =
      ((‖a v‖ ^ 2 - ‖⟪v, a v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [siteModel_commutator]
  show ⟪v, (star a * (a * rankOne ℂ v v - rankOne ℂ v v * a) : H →L[ℂ] H) v⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right]
  have : (a * rankOne ℂ v v - rankOne ℂ v v * a : H →L[ℂ] H) v = a v - ⟪v, a v⟫_ℂ • v := by
    simp [inner_self_eq_norm_sq_to_K, hv]
  rw [this, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
    ← inner_conj_symm (a v) v, RCLike.mul_conj]
  push_cast; rfl

/-- **The site model on any nonzero separable Hilbert space has a unique gapped ground state.** The
    gap is `1`. -/
theorem siteModel_uniquelyGapped (hv : ‖v‖ = 1) : (𝓜).UniquelyGapped := by
  classical
  refine ⟨1, one_pos, siteState v hv, fun a => ?_, fun a ha => ?_, fun ω hω => ?_⟩
  · refine le_of_le_of_eq ?_ (siteState_energy (G := G) (D := D) v hv a).symm
    have := norm_inner_le_norm (𝕜 := ℂ) v ((show H →L[ℂ] H from a) v)
    rw [hv, one_mul] at this
    exact_mod_cast sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) this 2)
  · refine le_of_le_of_eq ?_ (siteState_energy (G := G) (D := D) v hv a).symm
    have ha' : ⟪v, (show H →L[ℂ] H from a) v⟫_ℂ = 0 := ha
    rw [ha', norm_zero, Complex.ofReal_one, one_mul]
    show ⟪v, (star (show H →L[ℂ] H from a) * (show H →L[ℂ] H from a) : H →L[ℂ] H) v⟫_ℂ ≤ _
    rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    refine le_of_eq ?_
    push_cast; simp
  · -- a unit vector orthogonal to `v` has weight zero
    let f : (H →L[ℂ] H) →ₗ[ℂ] ℂ := ω.toFun
    have f1 : f 1 = 1 := ω.map_one
    have fpos : ∀ a : H →L[ℂ] H, 0 ≤ f (star a * a) := ω.nonneg
    have w0 : ∀ x : H, ⟪v, x⟫_ℂ = 0 → f (rankOne ℂ x x) = 0 := fun x hx => by
      have hx' : ⟪x, v⟫_ℂ = 0 := by rw [← inner_conj_symm, hx, map_zero]
      have h := hω (rankOne ℂ v x : H →L[ℂ] H)
      rw [siteModel_commutator] at h
      change 0 ≤ f (star (rankOne ℂ v x) * (rankOne ℂ v x * rankOne ℂ v v -
        rankOne ℂ v v * rankOne ℂ v x)) at h
      have e : (star (rankOne ℂ v x) * (rankOne ℂ v x * rankOne ℂ v v -
          rankOne ℂ v v * rankOne ℂ v x) : H →L[ℂ] H) = -rankOne ℂ x x := by
        rw [rank_star]; ext y
        simp [hx', inner_self_eq_norm_sq_to_K, hv, inner_smul_right]
      rw [e, map_neg] at h
      have h2 := fpos (rankOne ℂ v x)
      have e2 : (star (rankOne ℂ v x) * rankOne ℂ v x : H →L[ℂ] H) = rankOne ℂ x x := by
        rw [rank_star]; ext y
        simp [inner_self_eq_norm_sq_to_K, hv]
      rw [e2] at h2
      exact le_antisymm (neg_nonneg.1 h) h2
    -- normality moves the full weight to `v`
    have hP : f (rankOne ℂ v v) = 1 := by
      have ho : Orthonormal ℂ ((↑) : ({v} : Set H) → H) := by
        refine ⟨fun x => ?_, fun x y h => absurd (Subsingleton.elim x y) h⟩
        rw [show (x : H) = v from x.2]; exact hv
      obtain ⟨w, b, hw, hb⟩ := ho.exists_hilbertBasis_extension
      have hon : Orthonormal ℂ ((↑) : w → H) := hb ▸ b.orthonormal
      have hs := ω.normal {0} w (fun i => (rankOne ℂ (i : H) (i : H) : H →L[ℂ] H))
        (fun i => by
          show _ ∈ (if (0 : Site D) ∈ ({0} : Finset (Site D)) then ⊤ else ⊥ :
            StarSubalgebra ℂ (H →L[ℂ] H))
          simp)
        (fun i => isStarProjection_rankOne_self (hon.1 i))
        (fun i j hij => by
          show (rankOne ℂ (i : H) (i : H) * rankOne ℂ (j : H) (j : H) : H →L[ℂ] H) = 0
          ext y; simp [hon.2 hij])
        (fun a _ ha => by
          show (show H →L[ℂ] H from a) = 0
          ext y
          apply b.repr.injective
          ext i
          rw [b.repr_apply_apply, hb]
          have h1 := DFunLike.congr_fun (show (rankOne ℂ (i : H) (i : H) *
            (show H →L[ℂ] H from a) : H →L[ℂ] H) = 0 from ha i) y
          have h2 : ⟪(i : H), (show H →L[ℂ] H from a) y⟫_ℂ • (i : H) = 0 := h1
          have h3 := (smul_eq_zero.1 h2).resolve_right fun h0 => by
            have := hon.1 i; rw [h0, norm_zero] at this; exact zero_ne_one this
          simpa using h3)
      have hv' : v ∈ w := hw rfl
      have h1 := hs.unique (hasSum_single (⟨v, hv'⟩ : w) fun i hi =>
        w0 i (hon.2 (Ne.symm hi)))
      exact h1.symm.trans f1
    have hQ : f (star (1 - rankOne ℂ v v) * (1 - rankOne ℂ v v)) = 0 := by
      have e : (star (1 - rankOne ℂ v v) * (1 - rankOne ℂ v v) : H →L[ℂ] H) =
          1 - rankOne ℂ v v := by
        rw [star_sub, star_one, rank_star]; ext y
        simp [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
      rw [e, map_sub, f1, hP, sub_self]
    have right : ∀ a : H →L[ℂ] H, f a = f (a * rankOne ℂ v v) := fun a => by
      have h := ω.map_mul_eq_zero (d := (1 - rankOne ℂ v v : H →L[ℂ] H)) hQ a
      change f (a * (1 - rankOne ℂ v v)) = 0 at h
      rw [mul_sub, mul_one, map_sub, sub_eq_zero] at h
      exact h
    -- the off-diagonal part vanishes by the same argument on the left
    have left : ∀ x : H, ⟪v, x⟫_ℂ = 0 → f (rankOne ℂ x v) = 0 := fun x hx => by
      have hx0 := w0 x hx
      have h := ω.map_star_mul_eq_zero (d := (rankOne ℂ v x : H →L[ℂ] H)) (by
        have e2 : (star (rankOne ℂ v x) * rankOne ℂ v x : H →L[ℂ] H) = rankOne ℂ x x := by
          rw [rank_star]; ext y
          simp [inner_self_eq_norm_sq_to_K, hv]
        show f (star (rankOne ℂ v x) * rankOne ℂ v x) = 0
        rw [e2, hx0]) 1
      change f (star (rankOne ℂ v x) * 1) = 0 at h
      rwa [mul_one, rank_star] at h
    refine LinearMap.ext fun a => ?_
    show f (show H →L[ℂ] H from a) = ⟪v, (show H →L[ℂ] H from a) v⟫_ℂ
    rw [right]
    have e : ∀ b : H →L[ℂ] H, b * rankOne ℂ v v =
        ⟪v, b v⟫_ℂ • rankOne ℂ v v + rankOne ℂ (b v - ⟪v, b v⟫_ℂ • v) v := fun b => by
      ext y
      simp
    rw [e, map_add, map_smul, hP, left _ (by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]; simp)]
    simp

/-- The terms of the site model are commuting projections. -/
theorem siteModel_isCommutingProjector (hv : ‖v‖ = 1) : (𝓜).IsCommutingProjector := by
  classical
  have hp : (rankOne ℂ v v : H →L[ℂ] H) * rankOne ℂ v v = rankOne ℂ v v :=
    isIdempotentElem_rankOne_self hv
  constructor
  · intro X
    show ((if X = {0} then (1 - rankOne ℂ v v : H →L[ℂ] H) else 0) *
      (if X = {0} then (1 - rankOne ℂ v v : H →L[ℂ] H) else 0)) =
        (if X = {0} then (1 - rankOne ℂ v v : H →L[ℂ] H) else 0)
    split_ifs
    · rw [mul_sub, sub_mul, sub_mul, hp]; simp
    · simp
  · intro X Y
    show ((if X = {0} then (1 - rankOne ℂ v v : H →L[ℂ] H) else 0) *
      (if Y = {0} then (1 - rankOne ℂ v v : H →L[ℂ] H) else 0)) =
      ((if Y = {0} then (1 - rankOne ℂ v v : H →L[ℂ] H) else 0) *
        (if X = {0} then (1 - rankOne ℂ v v : H →L[ℂ] H) else 0))
    split_ifs <;> simp

/-- The site model is a product model. -/
theorem siteModel_isProduct : (𝓜).IsProduct := by
  classical
  intro X h
  have : X = {0} := by
    by_contra hh
    exact h (show (if X = {0} then (1 - rankOne ℂ v v : H →L[ℂ] H) else 0) = 0 by simp [hh])
  simp [this]

end siteModel

/-- A uniquely gapped model is in the same phase as itself. -/
theorem samePhase_refl {M : LatticeModel G D} (h : M.UniquelyGapped) : SamePhase M M := by
  classical
  obtain ⟨ω⟩ : Nonempty M.State := h.elim fun _ h => h.2.elim fun ω _ => ⟨ω⟩
  have : Nontrivial M.Obs := ⟨⟨1, 0, fun h0 => one_ne_zero (α := ℂ) (by
    rw [← ω.map_one, h0, map_zero])⟩⟩
  let A : LatticeModel G D := siteModel (1 : ℂ)
  have hA : A.IsProduct ∧ A.UniquelyGapped :=
    ⟨siteModel_isProduct 1, siteModel_uniquelyGapped 1 (by simp)⟩
  let e : (ℂ →L[ℂ] ℂ) ≃⋆ₐ[ℂ] ℂ := (StarAlgEquiv.ofBijective _ ofId_bijective).symm
  let r : A.Obs →⋆ₐ[ℂ] M.Obs := (StarAlgHom.ofId ℂ M.Obs).comp (StarAlgHom.ofClass e)
  have hr : ∀ a, ∃ c : ℂ, r a = algebraMap ℂ M.Obs c := fun a => ⟨e a, rfl⟩
  have hc : ∀ a b, a * r b = r b * a := fun a b => by
    obtain ⟨c, hc⟩ := hr b; rw [hc]; exact (Algebra.commutes c a).symm
  have hT : ∀ X, A.term X = 0 := fun X => by
    show (if X = {0} then (1 - InnerProductSpace.rankOne ℂ 1 1 : ℂ →L[ℂ] ℂ) else 0) = 0
    split_ifs
    · ext; simp
    · rfl
  let S : IsStack M A M :=
    { left := StarAlgHom.id ℂ M.Obs
      right := r
      left_injective := fun _ _ h => h
      right_injective := ((algebraMap ℂ M.Obs).injective).comp e.injective
      left_loc := fun _ _ h => h
      right_loc := fun X a _ => by obtain ⟨c, hc⟩ := hr a; rw [hc]; exact algebraMap_mem _ c
      left_parity := fun _ => rfl
      right_parity := fun a => by
        show M.parity (r a) = r a
        obtain ⟨c, hc⟩ := hr a; rw [hc]; exact AlgHomClass.commutes M.parity c
      even_left_commute := fun a b _ => hc a b
      even_right_commute := fun a b _ => hc a b
      odd_anticommute := fun a b _ hb => by
        have h0 : r b = -r b := by rw [← map_neg]; exact congrArg r hb
        have h2 : r b = 0 := by
          have h2 : (2 : ℂ) • r b = 0 := by rw [two_smul]; nth_rw 1 [h0]; simp
          exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
        rw [h2]; simp
      even_commutant := fun X a ha hp hb => by
        have h1 := M.even_commutant X ∅ (by simp) a (by simpa using ha) hp hb
        rw [M.loc_empty] at h1
        obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 h1
        refine ⟨algebraMap ℂ (ℂ →L[ℂ] ℂ) c, algebraMap_mem (A.loc X) c, ?_⟩
        rw [← hc]; exact AlgHomClass.commutes r c
      sym_eq := fun g X => by
        show M.sym g X = M.sym g X * r 1
        rw [map_one, mul_one]
      term_eq := fun X => by
        show M.term X = M.term X + r (A.term X)
        rw [hT, map_zero, add_zero] }
  obtain ⟨γ, hγ, hM⟩ := h
  exact ⟨A, A, M, M, hA, hA, ⟨S⟩, ⟨S⟩, ⟨
    { system := M.toLatticeSystem
      path := fun _ => M.toInteraction
      continuous := fun ε hε => ⟨1, one_pos, fun _ _ _ _ => by simpa using hε⟩
      finite_range := M.finite_range.imp fun _ h _ => h
      bounded := M.bounded.imp fun _ h _ => h
      gapped := ⟨γ, hγ, fun _ => hM⟩
      start := .refl M _
      finish := .refl M _ }⟩⟩

end SKEFTHawking.GappedInterfaceStatement
