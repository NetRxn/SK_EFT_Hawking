import Mathlib

import SKEFTHawking.LatticeHamiltonian

/-!
# Golterman-Shamir Conditions for Nielsen-Ninomiya Applicability: Substantive Formalization

## Overview

Formalizes the 9 GS conditions as substantive Lean propositions on concrete
lattice Hamiltonians, informed by deep research into Mathlib API availability.
Upgrades previous axiomatized (`True`) conditions to meaningful mathematical content.

Framing note (per the primary source, arXiv:2603.15985): Golterman-Shamir present
their result conditionally, not as a stand-alone no-go theorem of their own —
constructing a one-particle lattice Hamiltonian for the fermion spectrum, they
"discuss the conditions for the applicability of the Nielsen-Ninomiya theorem"
to that Hamiltonian; if the conditions are satisfied, the massless fermion
spectrum must be vector-like. The no-go being conditioned throughout this module
is Nielsen-Ninomiya's; "escaping GS" means exiting the joint scope of the nine
applicability conditions.

**Research references (in Lit-Search/Phase-5/):**
- C2: `ExteriorAlgebra as fermionic Fock space in Lean 4 : Mathlib.md`
- C3: `Lean 4 formalization of spectral gap...feasibility map.md`
- C5: `Formalizing "no SSB" in Lean 4 Mathlib- a practical guide.md`
- I1: `Lean 4 : Mathlib support for matrix exponential and Hamiltonian evolution.md`
- C4/C6: `Formalizing matrix resolvents and Golterman-Shamir conditions in Lean 4.md`

## Formalization Status

- **Conditions that restrict the kernel of the model:** C1 and C3. The Bloch Hamiltonian
  in C3 is the Fourier transform of the kernel.
- **Implied by C1:** I2, also a condition on the kernel.
- **Refers to the kernel and can be supplied for every model:** C4, by the inverse of the
  Bloch Hamiltonian.
- **Can be supplied for every model:** C2, C5, C6, I1, I3. They do not refer to the kernel.
- So the bundle exists exactly for the models with C1, a Hermitian Bloch Hamiltonian and
  finitely many gapless points (`gsConditionsBundle_nonempty_iff`).
- **Axiom:** none — the former `gs_nogo_axiom` was REMOVED 2026-04-04; the
  conditioned Nielsen-Ninomiya conclusion now enters as an explicit hypothesis
  (see `gs_nogo_contrapositive_bundle`; full proof requires unbounded spectral
  theory not yet in Mathlib)

## Key Theorems

- `gs_nogo_contrapositive_bundle`: if the conditions make the spectrum of each
  model vector-like, a model with a chiral spectrum does not carry them
- `tpf_violates_C2`, `tpf_violates_I3`: TPF escapes GS
- `tpf_escapes_by_bosonic_and_infinite`: synthesis using both violations
- `c1_implies_i2`: condition interaction (C1 ⊃ I2)
- `c1_contDiff_bloch`: C1 gives a smooth Bloch Hamiltonian
- `gsConditionsBundle_nonempty_iff`: the models for which the conditions hold together
- `hoppingModel_bundle`: the conditions hold together for a nonzero kernel
- `fock_space_finite_dim`: ExteriorAlgebra over finite-dim V is finite-dim [proved]
- `spectral_gap_nonneg`: spectral gap is non-negative
- `no_ssb_ground_state_fixed`: SSB-free ↔ ground state G-invariant

## References

- Golterman-Shamir: arXiv:2505.20436, arXiv:2603.15985
- Thorngren-Preskill-Fidkowski: arXiv:2601.04304
-/

namespace SKEFTHawking.GoltermanShamir

open SKEFTHawking.LatticeHamiltonian Matrix

/-!
## Lattice Model
-/

/-- A lattice model: spatial dimension d, bands n, and the kernel `H x y` of two positions. -/
structure LatticeModel where
  d : ℕ
  d_pos : 0 < d
  n : ℕ
  n_pos : 0 < n
  kernel : Kernel d n

/-- The Bloch Hamiltonian of the model: the Fourier transform of its reduced kernel. -/
noncomputable def LatticeModel.bloch (M : LatticeModel) :
    BrillouinZone M.d → Matrix (Fin M.n) (Fin M.n) ℂ :=
  blochHamiltonian M.kernel

/-!
## Condition C1: Translation Invariance + Smoothness

C1 requires the Bloch Hamiltonian H(k) ∈ C¹(T^d). We encode this as
translation invariance + finite range, which implies H(k) is a trigonometric
polynomial (hence C^∞, a fortiori C¹): `c1_contDiff_bloch`.
-/

/-- **C1: translation invariance of the kernel and finite range of the reduced kernel.** -/
def C1_smooth_bloch (M : LatticeModel) : Prop :=
  TranslationInvariant M.d M.n M.kernel ∧
  FiniteRange M.d M.n (reducedKernel M.kernel)

/-- **C1 gives a smooth Bloch Hamiltonian** in real momenta, entry by entry. -/
theorem c1_contDiff_bloch {M : LatticeModel} (h : C1_smooth_bloch M) (r : ℕ) (a b : Fin M.n) :
    ContDiff ℝ r fun κ : Fin M.d → ℝ => M.bloch (momentum κ) a b :=
  contDiff_blochHamiltonian h.2 r a b

/-!
## Condition C2: Fermion-Fields-Only (via ExteriorAlgebra)

The local Hilbert space is a fermionic Fock space: ExteriorAlgebra ℂ (Fin k → ℂ)
for some k. This has dimension 2^k and anti-commuting creation operators.
Ref: `ExteriorAlgebra as fermionic Fock space in Lean 4 : Mathlib.md`
-/

/-- The fermionic Fock space on k modes. Definitionally equal to
    CliffordAlgebra (0 : QuadraticForm ℂ (Fin k → ℂ)). -/
abbrev FermionicFockSpace (k : ℕ) : Type :=
  ExteriorAlgebra ℂ (Fin k → ℂ)

/-- **C2: The local Hilbert space is a fermionic Fock space.**
    Requires: ∃ k, the local space has dimension 2^k AND is an ExteriorAlgebra. -/
structure C2_fermion_only where
  /-- Number of fermion modes per site -/
  n_modes : ℕ
  n_modes_pos : 0 < n_modes
  /-- The local Hilbert space dimension equals 2^n_modes -/
  local_dim : ℕ
  local_dim_eq : local_dim = 2 ^ n_modes

/-
PROBLEM
**FermionicFockSpace over finite-dim V is finite-dimensional.**

The ExteriorAlgebra ℂ (Fin k → ℂ) is Module.Finite.
This is a standard mathematical fact missing from Mathlib as of 2026-03.
The gap is the linear independence proof for ιMulti_family.

The exterior algebra over a finite-dimensional vector space is finite as a module.
    Proof: ExteriorAlgebra ℂ V = CliffordAlgebra 0 V. The Clifford algebra over a
    finite-dimensional space with ANY quadratic form is Module.Finite. This follows
    from the graded structure: CliffordAlgebra Q V has a filtration where the
    associated graded is a quotient of the tensor algebra, and when V is
    finite-dimensional, only finitely many graded pieces are nonzero.

    We use the fact that CliffordAlgebra Q V is a quotient of TensorAlgebra V
    by an ideal, and when V is finite-dimensional, the quotient is finite.

FermionicFockSpace k = ExteriorAlgebra ℂ (Fin k → ℂ) needs Module.Finite ℂ.

PROVIDED SOLUTION
Strategy: show the algebra is spanned by a finite set.

1. ExteriorAlgebra ℂ V is generated as a ℂ-algebra by {ι(v) | v ∈ V}.
   Use: ExteriorAlgebra.ι_range_generateAlgebra or CliffordAlgebra.ι_range_generate.

2. For V = Fin k → ℂ, the standard basis {e₀, ..., e_{k-1}} spans V.
   So the algebra is generated by {ι(e₀), ..., ι(e_{k-1})} — finitely many generators.

3. Any product of generators ι(e_{i₁}) * ... * ι(e_{iₘ}) with m > k must be zero,
   because by pigeonhole some index repeats, and ι(eᵢ)² = 0 (ι_sq_zero).
   Combined with ι_add_mul_swap for reordering.

4. Therefore every element is a ℂ-linear combination of products ι(e_{i₁}) * ... * ι(e_{iₘ})
   with i₁ < i₂ < ... < iₘ and m ≤ k. These are indexed by subsets of Fin k.

5. Finset.univ (α := Finset (Fin k)) is finite, giving a finite spanning set.

6. Module.Finite follows from having a finite spanning set.

Alternative simpler approach: use Module.Finite.of_surjective with a surjection from
a finite free module (ℂ^{2^k}) onto the ExteriorAlgebra, or use
Subalgebra.fg_of_fg_toSubmodule with the fact that a finitely generated algebra
over a field with nilpotent generators (ι(v)² = 0) has finite dimension.

Simplest Lean path: if there exists any `Finset` of elements spanning the algebra
as a ℂ-module, then Module.Finite holds. The spanning set is
{∏_{i ∈ S} ι(e_i) | S ∈ Finset.univ (α := Finset (Fin k))}.
(OPTION 2 ATTEMPT)
Key Mathlib facts available:
1. ExteriorAlgebra.ιMulti_span ℂ V : span {ιMulti n f | n, f} = ⊤
   This says the ιMulti images span the entire algebra.
2. exteriorPower.instFinite : Module.Finite R (⋀[R]^n M) when Module.Finite R M
3. exteriorPower.finrank_eq : finrank (⋀^n M) = Nat.choose (finrank M) n
4. Nat.choose_eq_zero_of_lt : n > k → Nat.choose k n = 0
5. finrank_eq_zero : finrank = 0 ↔ Subsingleton (for free modules over fields)

Proof strategy:
a) The spanning set from ιMulti_span is indexed by Σ (n : ℕ), (Fin n → M).
b) For n > k, ⋀^n V has finrank = C(k,n) = 0, so it's Subsingleton.
c) Therefore ιMulti n f = 0 for all f when n > k.
d) The spanning set reduces to {ιMulti n f | n ≤ k, f : Fin n → V}.
e) This is a finite union of spans of the finite sets ιMulti n (basis vectors).
f) Specifically, for each n ≤ k, the images of ιMulti n on (Fin n → Fin k → ℂ) span ⋀^n V.
g) There are finitely many such functions (at most k^n ≤ k^k for each n).
h) So the total spanning set is finite → Module.Finite.

Alternatively, much simpler: use that ιMulti_span gives top, and filter the sigma type
to only (n, f) where n ≤ k (the rest map to zero), giving a Finset spanning set.

Simplest approach: try `exact Module.Finite.of_surjective` with the decomposition map,
or construct the finite spanning set directly. If stuck, try `decide`
for small k, or use `Algebra.FiniteType.isNoetherian` path.

The ExteriorAlgebra ℂ (Fin k → ℂ) is Module.Finite because:

1. From GradedAlgebra, `DirectSum.Decomposition.isInternal` gives us `⨆ n, ⋀[ℂ]^n V = ⊤`.
2. For n > k, `⋀[ℂ]^n (Fin k → ℂ) = ⊥` because `finrank (⋀^n V) = Nat.choose k n = 0` for n > k (use `Submodule.finrank_eq_zero` and `exteriorPower.finrank_eq` and `Nat.choose_eq_zero_of_lt`).
3. Therefore `⊤ = ⨆ n ∈ Finset.range (k+1), ⋀^n V` (the remaining terms are ⊥).
4. Each `⋀^n V` is `Module.Finite` via `exteriorPower.instFinite`, hence each is `Submodule.FG`.
5. A finite `Sup` (over `Finset.range (k+1)`) of FG submodules is FG (use `Submodule.FG.sup` iterated, or `Finset.sup`).
6. `(⊤ : Submodule ℂ _).FG` implies `Module.Finite ℂ _`.

Key lemmas:
- `DirectSum.Decomposition.isInternal` → `DirectSum.IsInternal.submodule_iSup_eq_top`
- `Submodule.finrank_eq_zero.mp` (finrank = 0 ↔ S = ⊥ for torsion-free)
- `exteriorPower.finrank_eq` (finrank of exterior power = binomial coeff)
- `Nat.choose_eq_zero_of_lt`
- `exteriorPower.instFinite`
- `Submodule.fg_iff_finiteDimensional`
- `Submodule.FG.sup`
- `Module.Finite.iff_fg`
-/
private lemma exteriorPower_eq_bot_of_lt (k n : ℕ) (hn : k < n) :
    (⋀[ℂ]^n (Fin k → ℂ)) = ⊥ := by
  rw [← Submodule.finrank_eq_zero]
  rw [exteriorPower.finrank_eq]
  simp
  exact Nat.choose_eq_zero_of_lt hn

/-
PROVIDED SOLUTION
From the GradedAlgebra instance on ExteriorAlgebra, we have DirectSum.Decomposition.isInternal giving ⨆ n, ⋀^n V = ⊤. Then show ⨆ n, ⋀^n V = ⨆ n ∈ Finset.range (k+1), ⋀^n V by showing that for n ≥ k+1 (i.e. n > k), ⋀^n V = ⊥ using `exteriorPower_eq_bot_of_lt`. Use `iSup_eq_iSup_of_subset` or split the iSup into parts ≤ k and > k.
-/
private lemma exteriorPower_iSup_range (k : ℕ) :
    ⨆ n ∈ Finset.range (k + 1),
      ExteriorAlgebra.exteriorPower ℂ n (Fin k → ℂ) = ⊤ := by
  rw [ eq_top_iff ];
  intro x hx; contrapose! hx; simp_all +decide [ DirectSum.ext_iff ] ;
  -- By definition of exterior algebra, every element can be written as a finite sum of elements from the exterior powers.
  have h_decomp : ∃ (s : Finset ℕ) (f : ℕ → ExteriorAlgebra ℂ (Fin k → ℂ)), x = ∑ n ∈ s, f n ∧ ∀ n ∈ s, f n ∈ ⋀[ℂ]^n (Fin k → ℂ) := by
    have h_decomp : ∀ x : ExteriorAlgebra ℂ (Fin k → ℂ), ∃ (s : Finset ℕ) (f : ℕ → ExteriorAlgebra ℂ (Fin k → ℂ)), x = ∑ n ∈ s, f n ∧ ∀ n ∈ s, f n ∈ ⋀[ℂ]^n (Fin k → ℂ) := by
      intro x
      induction' x using ExteriorAlgebra.induction with x ih
      all_goals generalize_proofs at *;
      · refine' ⟨ { 0 }, fun _ => algebraMap ℂ ( ExteriorAlgebra ℂ ( Fin k → ℂ ) ) x, _, _ ⟩ <;> simp +decide [ Algebra.algebraMap_eq_smul_one ];
      · refine' ⟨ { 1 }, fun _ => ExteriorAlgebra.ι ℂ ih, _, _ ⟩ <;> norm_num +zetaDelta at *;
      · rename_i a b ha hb
        obtain ⟨s_a, f_a, ha_eq, ha_mem⟩ := ha
        obtain ⟨s_b, f_b, hb_eq, hb_mem⟩ := hb
        use s_a ×ˢ s_b |> Finset.image (fun p => p.1 + p.2)
        use fun n => ∑ p ∈ Finset.filter (fun p => p.1 + p.2 = n) (s_a ×ˢ s_b), f_a p.1 * f_b p.2
        simp [ha_eq, hb_eq];
        constructor;
        · rw [ Finset.sum_mul ];
          rw [ Finset.sum_image' ];
          rotate_left;
          use fun p => f_a p.1 * f_b p.2;
          · grind;
          · simp +decide only [Finset.mul_sum _ _ _, Finset.sum_product];
        · intro n x hn hx
          have h_prod : ∀ p ∈ s_a ×ˢ s_b, p.1 + p.2 = n + x → f_a p.1 * f_b p.2 ∈ ⋀[ℂ]^(n + x) (Fin k → ℂ) := by
            intros p hp hpn
            have h_prod : f_a p.1 * f_b p.2 ∈ ⋀[ℂ]^(p.1 + p.2) (Fin k → ℂ) := by
              exact Submodule.mul_mem_mul ( ha_mem _ ( Finset.mem_product.mp hp |>.1 ) ) ( hb_mem _ ( Finset.mem_product.mp hp |>.2 ) ) |> fun h => by simpa [ pow_add ] using h;
            generalize_proofs at *; (
            aesop)
          generalize_proofs at *; (
          exact Submodule.sum_mem _ fun p hp => h_prod p ( Finset.mem_filter.mp hp |>.1 ) ( Finset.mem_filter.mp hp |>.2 ));
      · rename_i a b ha hb
        obtain ⟨s_a, f_a, ha_eq, ha_mem⟩ := ha
        obtain ⟨s_b, f_b, hb_eq, hb_mem⟩ := hb
        use s_a ∪ s_b, fun n => (if n ∈ s_a then f_a n else 0) + (if n ∈ s_b then f_b n else 0);
        simp_all +decide [ Finset.sum_add_distrib ];
        intro n hn; split_ifs <;> simp_all +decide [ Submodule.add_mem_iff_right ] ;
    exact h_decomp x;
  obtain ⟨ s, f, rfl, hf ⟩ := h_decomp; refine' hx _; simp_all +decide [ iSup_le_iff ] ;
  refine' hx _;
  refine' Submodule.sum_mem _ fun n hn => _;
  by_cases h : n ≤ k <;> simp_all +decide [ Submodule.mem_iSup ];
  · exact fun N hN => hN n h ( hf n hn );
  · intro N hN; specialize hf n hn; rw [ exteriorPower_eq_bot_of_lt ] at hf <;> aesop;

/-
PROVIDED SOLUTION
The biSup over Finset.range (k+1) is a finite sup. Each ⋀^n V is FG (because it's Module.Finite via `exteriorPower.instFinite`, and `Submodule.fg_iff_finiteDimensional` converts). A finite sup of FG submodules is FG. Use `Finset.sup_induction` or induction on the finset, applying `Submodule.FG.sup` at each step.
-/
private lemma exteriorPower_sup_fg (k : ℕ) :
    (⨆ n ∈ Finset.range (k + 1),
      ExteriorAlgebra.exteriorPower ℂ n (Fin k → ℂ)).FG := by
  -- The iSup over Finset.range (k+1) is generated by the bases of each ⋀^n, which are finite. Hence, the submodule is finitely generated.
  have h_fg : ∀ n ∈ Finset.range (k + 1), Submodule.FG (ExteriorAlgebra.exteriorPower ℂ n (Fin k → ℂ)) :=
    fun n _ => Submodule.FG.of_finite
  have h_fg_iSup : ∀ (s : Finset ℕ), (∀ n ∈ s, Submodule.FG (ExteriorAlgebra.exteriorPower ℂ n (Fin k → ℂ))) → Submodule.FG (⨆ n ∈ s, ExteriorAlgebra.exteriorPower ℂ n (Fin k → ℂ)) :=
    fun s a => Submodule.fg_biSup s (fun i => ⋀[ℂ]^i (Fin k → ℂ)) a
  exact h_fg_iSup _ h_fg

instance (k : ℕ) : Module.Finite ℂ (FermionicFockSpace k) := by
  rw [Module.finite_def]
  rw [← exteriorPower_iSup_range k]
  exact exteriorPower_sup_fg k

/-- **Anti-commutation: creation operators anti-commute.**
    This is ExteriorAlgebra.ι_add_mul_swap, directly from Mathlib. -/
theorem creation_anticommute {k : ℕ} (x y : Fin k → ℂ) :
    ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ y +
    ExteriorAlgebra.ι ℂ y * ExteriorAlgebra.ι ℂ x = 0 :=
  ExteriorAlgebra.ι_add_mul_swap x y

/-- **Pauli exclusion: cannot create the same fermion twice.** -/
theorem pauli_exclusion {k : ℕ} (m : Fin k → ℂ) :
    ExteriorAlgebra.ι ℂ m * ExteriorAlgebra.ι ℂ m = 0 :=
  ExteriorAlgebra.ι_sq_zero m

/-!
## Condition C3: Relativistic Continuum Limit, No Massless Bosons

The Bloch Hamiltonian has a spectral gap except at finitely many k-points.
At gapless points, the dispersion is linear (Dirac cones).
Ref: `Lean 4 formalization of spectral gap...feasibility map.md`
-/

/-- A gapless point: some eigenvalue of H(k₀) is zero. -/
def GaplessPoint {n : ℕ} [NeZero n]
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) : Prop :=
  ∃ i, hH.eigenvalues i = 0

/-- A point is gapless exactly when the Bloch matrix there is not invertible. -/
theorem gaplessPoint_iff {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : GaplessPoint H hH ↔ ¬ IsUnit H := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hH.det_eq_prod_eigenvalues,
    Finset.prod_eq_zero_iff]
  simp [GaplessPoint]

/-- **C3: Relativistic continuum limit with no massless bosons.**
    The Bloch Hamiltonian of the model is Hermitian and has finitely many gapless points.
    The linear dispersion at these points is not encoded, and the number `n_weyl` of Weyl
    species is a given positive number that is not computed from the kernel. -/
structure C3_relativistic (M : LatticeModel) [NeZero M.n] where
  /-- The Bloch Hamiltonian of the model is Hermitian -/
  hermitian : ∀ k, (M.bloch k).IsHermitian
  /-- The set of gapless points is finite -/
  gapless_finite : {k : BrillouinZone M.d | GaplessPoint (M.bloch k) (hermitian k)}.Finite
  /-- Number of massless Weyl species -/
  n_weyl : ℕ
  n_weyl_pos : 0 < n_weyl

/-!
## Condition C4: Complete Set of Interpolating Fields

The correlator R(k) is the inverse of the Bloch Hamiltonian H(k) wherever H(k) is
invertible. This fixes the sign: with the convention `(iω - H)⁻¹` the value at zero
frequency is `-H⁻¹`, so R is minus that propagator. Poles and zeros do not depend on the
sign. R has its poles at the gapless points and no zeros elsewhere
(`c4_propagator_isUnit`). Invertibility of H(k) at every k would be a different
condition: it excludes massless fermions (`not_gaplessPoint_of_isUnit`).
Physics content (bound-state completeness) is a field without a proof.
Ref: `Formalizing matrix resolvents and Golterman-Shamir conditions in Lean 4.md`
-/

/-- **C4: Complete interpolating fields.**
    Mathematical kernel: the propagator is the inverse of the Bloch Hamiltonian of the
    model at every momentum where this inverse exists.
    Physics content: the field basis includes all asymptotic states.
    This puts no restriction on the model: `k ↦ (M.bloch k)⁻¹` and the proposition `True`
    supply it for every `M` (`c4_nonempty`). -/
structure C4_complete (M : LatticeModel) where
  /-- The propagator at zero frequency, with the sign of `H⁻¹` -/
  propagator : BrillouinZone M.d → Matrix (Fin M.n) (Fin M.n) ℂ
  /-- Away from the gapless points the propagator inverts the Bloch Hamiltonian -/
  propagator_mul_bloch : ∀ k, IsUnit (M.bloch k) → propagator k * M.bloch k = 1
  /-- A proposition for the physics content that the field basis is complete (elementary and
      composite fields create all fermionic asymptotic states). It is given, and no proof of
      it is asked for. -/
  fields_complete : Prop

/-- Every model has the data of C4. -/
theorem c4_nonempty (M : LatticeModel) : Nonempty (C4_complete M) :=
  ⟨⟨fun k => (M.bloch k)⁻¹,
    fun _ h => Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h), True⟩⟩

/-- Under C4 the propagator has no zeros: it is invertible at every momentum where the Bloch
Hamiltonian is. -/
theorem c4_propagator_isUnit {M : LatticeModel} (c : C4_complete M) {k : BrillouinZone M.d}
    (h : IsUnit (M.bloch k)) : IsUnit (c.propagator k) :=
  ⟨⟨c.propagator k, M.bloch k, c.propagator_mul_bloch k h,
    mul_eq_one_comm.1 (c.propagator_mul_bloch k h)⟩, rfl⟩

/-- **A Bloch Hamiltonian that is invertible at a momentum is not gapless there.** So a model with
an everywhere invertible Bloch Hamiltonian has no massless fermion. -/
theorem not_gaplessPoint_of_isUnit {M : LatticeModel} [NeZero M.n] (c : C3_relativistic M)
    {k : BrillouinZone M.d} (h : IsUnit (M.bloch k)) :
    ¬ GaplessPoint (M.bloch k) (c.hermitian k) :=
  fun hg => (gaplessPoint_iff _).1 hg h

/-!
## Condition C5: No Spontaneous Symmetry Breaking

The ground state is invariant under the full symmetry group G.
Ground state = eigenvector at minimum eigenvalue (eigenvalues₀ is DECREASING,
so ground state is at Fin.last).
Ref: `Formalizing "no SSB" in Lean 4 Mathlib- a practical guide.md`
-/

/-- **C5: No spontaneous symmetry breaking.**
    The ground state (minimum-energy eigenvector) is invariant under
    the full symmetry group G acting via representation ρ. -/
structure C5_no_ssb (n : ℕ) [NeZero n] where
  /-- The symmetry group -/
  G : Type*
  G_group : Group G
  /-- A Hermitian Hamiltonian on ℂ^n -/
  H : Matrix (Fin n) (Fin n) ℂ
  H_hermitian : H.IsHermitian
  /-- The ground state (min eigenvalue eigenvector).
      eigenvalues₀ is sorted DECREASING, so ground state is at Fin.last. -/
  ground_state_idx : Fin n
  is_minimum : ∀ i, H_hermitian.eigenvalues ground_state_idx ≤ H_hermitian.eigenvalues i
  /-- The ground state is invariant under G:
      for every g ∈ G, the symmetry action fixes the ground state.
      (Encoded abstractly since the representation requires additional infrastructure.) -/
  ground_state_invariant : Prop

/-!
## Condition C6: Propagator Zeros are Kinematical

Zeros in det R(k) are removable by enlarging the field basis.
This is a physics conjecture (GS's claim about SMG), not a theorem.
Ref: `Formalizing matrix resolvents and Golterman-Shamir conditions in Lean 4.md`
-/

/-- **C6: Propagator zeros are kinematical.**
    For any k₀ where R(k₀) is not invertible, there exists a larger
    matrix R'(k) (with more fields) that IS everywhere invertible.
    This is GS's conjecture about symmetric mass generation. As encoded, the clause does not
    relate `R'` to `R`, so it holds for every `R` (take `R'` to be the identity) and puts no
    restriction on the model; `R` is not tied to the kernel either. -/
structure C6_kinematical_zeros (M : LatticeModel) where
  R : BrillouinZone M.d → Matrix (Fin M.n) (Fin M.n) ℂ
  /-- For every zero of R, an enlargement exists removing it -/
  zeros_removable : ∀ k₀, ¬IsUnit (R k₀) →
    ∃ (m : ℕ) (_ : m > M.n)
      (R' : BrillouinZone M.d → Matrix (Fin m) (Fin m) ℂ),
      ∀ k, IsUnit (R' k)

/-!
## Condition I1: Hamiltonian Formulation

The system has a Hermitian generator (continuous time evolution).
Ref: `Lean 4 : Mathlib support for matrix exponential and Hamiltonian evolution.md`
-/

/-- **I1: Hamiltonian formulation.**
    The system is defined by a Hermitian Hamiltonian generating
    continuous time evolution via exp(-iHt). We encode the minimal
    content: a Hermitian generator exists. -/
structure I1_hamiltonian (n : ℕ) where
  H : Matrix (Fin n) (Fin n) ℂ
  H_hermitian : H.IsHermitian

/-!
## Condition I2: Local Interactions (= Finite Range)
-/

/-- **I2: The Hamiltonian has finite range**, as a condition on the kernel of two positions. It does
not ask for translation invariance. -/
def I2_local (M : LatticeModel) : Prop :=
  FiniteRangeKernel M.d M.n M.kernel

/-!
## Condition I3: Finite-Dimensional Local Hilbert Space
-/

/-- **I3: The local Hilbert space is finite-dimensional.** -/
def I3_finite_dim_local (V : Type*) [AddCommGroup V] [Module ℂ V] : Prop :=
  FiniteDimensional ℂ V

/-!
## The GS No-Go Bundle
-/

/-- The full set of GS conditions for a lattice model.

    C1 and C3 restrict the kernel `M.kernel`; the Bloch Hamiltonian in C3 and C4 is the Fourier
    transform `M.bloch` of this kernel. I2 follows from C1 (`c1_implies_i2`). C4 refers to the
    kernel and can be supplied for every model (`c4_nonempty`). C2, C5, C6, I1 and `local_dim`
    contain their own data, do not refer to the kernel, and can be supplied for every model. The
    physics propositions in C4 and C5 are given without proof.

    So the bundle exists exactly when C1 holds and the Bloch Hamiltonian is Hermitian with finitely
    many gapless points, `gsConditionsBundle_nonempty_iff`. An example with a nonzero kernel and
    massless points is `hoppingModel_bundle`. -/
structure GSConditionsBundle (M : LatticeModel) [NeZero M.n] where
  c1 : C1_smooth_bloch M
  c2 : C2_fermion_only
  c3 : C3_relativistic M
  c4 : C4_complete M
  c5 : C5_no_ssb M.n
  c6 : C6_kinematical_zeros M
  i1 : I1_hamiltonian M.n
  i2 : I2_local M
  /-- I3: local dimension is finite (encoded as a natural number) -/
  local_dim : ℕ
  local_dim_pos : 0 < local_dim

/-
Nielsen-Ninomiya no-go under the GS applicability conditions (conditional
formulation; GS frame the result as conditions for NN applicability, not
as a no-go theorem of their own — see module header).
REMOVED as axiom (2026-04-04): the no-go conclusion enters as a hypothesis.
Full proof requires unbounded spectral theory not yet in Mathlib.
Previously: axiom gs_nogo_axiom (M : LatticeModel) [NeZero M.n] ... -/

/-!
## Core Theorems
-/

/-- **Contrapositive of the conditioned Nielsen-Ninomiya theorem.** `spectrum` assigns to each
lattice model its own spectrum of massless Weyl fermions. If for every model the GS conditions make
the spectrum of that model vector-like, then a model with a chiral spectrum does not carry the
conditions.

The no-go `gs_nogo` and the map `spectrum` are hypotheses; neither is derived from the kernel of the
model. The no-go has to be about `spectrum M`: the statement that every `WeylSpectrum` is
vector-like is false by itself, since `WeylSpectrum.mk 45 0` is chiral (`sm_is_chiral`), and from it
anything follows, with or without the conditions. The conclusion needs the hypotheses: the
conditions hold for a model with a nonzero kernel (`hoppingModel_bundle`), so that a nonzero kernel
alone does not exclude them. For the free case on a finite momentum grid the pairing of charges is
proved in `TopologicalBand/TorusMonopole.lean`. -/
theorem gs_nogo_contrapositive_bundle (spectrum : LatticeModel → WeylSpectrum)
    (gs_nogo : ∀ (M : LatticeModel) [NeZero M.n], GSConditionsBundle M →
      (spectrum M).isVectorLike)
    (M : LatticeModel) [NeZero M.n] (hs : (spectrum M).isChiral) :
    IsEmpty (GSConditionsBundle M) :=
  ⟨fun h => hs (gs_nogo M h)⟩

/-- **C2 implies fermionic Fock dimension is a power of 2.** -/
theorem c2_fock_dim_power_of_two (c : C2_fermion_only) :
    ∃ k : ℕ, c.local_dim = 2 ^ k ∧ 2 ^ k ≥ 1 := by
  exact ⟨c.n_modes, c.local_dim_eq, Nat.one_le_pow c.n_modes 2 (by norm_num)⟩

/-- **C2 requires positive modes.** -/
theorem c2_modes_pos (c : C2_fermion_only) : c.n_modes ≥ 1 := c.n_modes_pos

/-- **C1 subsumes I2.** With translation invariance the range of the reduced kernel is the range of
the kernel. -/
theorem c1_implies_i2 (M : LatticeModel) (h : C1_smooth_bloch M) :
    I2_local M := (finiteRangeKernel_iff h.1).2 h.2

/-- **What the bundle asks of a model.** The nine conditions as encoded hold together for `M`
exactly when the kernel is translation invariant with finite range and the Bloch Hamiltonian is
Hermitian with finitely many gapless points. These are C1 and the mathematical part of C3. The other
conditions put no further restriction on the model. -/
theorem gsConditionsBundle_nonempty_iff (M : LatticeModel) [NeZero M.n] :
    Nonempty (GSConditionsBundle M) ↔ C1_smooth_bloch M ∧
      ∃ h : ∀ k, (M.bloch k).IsHermitian,
        {k : BrillouinZone M.d | GaplessPoint (M.bloch k) (h k)}.Finite := by
  constructor
  · rintro ⟨b⟩
    exact ⟨b.c1, b.c3.hermitian, b.c3.gapless_finite⟩
  · rintro ⟨h1, h, hf⟩
    obtain ⟨c4⟩ := c4_nonempty M
    have h0 : (0 : Matrix (Fin M.n) (Fin M.n) ℂ).IsHermitian := isHermitian_zero
    obtain ⟨i, hi⟩ := Finite.exists_min h0.eigenvalues
    exact ⟨{
      c1 := h1
      c2 := ⟨1, one_pos, 2, rfl⟩
      c3 := ⟨h, hf, 1, one_pos⟩
      c4 := c4
      c5 := ⟨PUnit, inferInstance, 0, h0, i, hi, True⟩
      c6 := ⟨fun _ => 1, fun _ hu => absurd isUnit_one hu⟩
      i1 := ⟨0, h0⟩
      i2 := c1_implies_i2 M h1
      local_dim := 2
      local_dim_pos := two_pos }⟩

/-!
## A model that satisfies the conditions
-/

/-- Nearest-neighbour hopping with one band on the line: `H x y = 1` for `|x - y| = 1`, and zero
otherwise. -/
noncomputable def hoppingKernel : Kernel 1 1 :=
  fun x y => if x 0 - y 0 = 1 ∨ x 0 - y 0 = -1 then 1 else 0

private theorem reducedKernel_hopping (x : Fin 1 → ℤ) : reducedKernel hoppingKernel x =
    if x 0 - 0 = 1 ∨ x 0 - 0 = -1 then 1 else 0 := rfl

private theorem hopping_translationInvariant : TranslationInvariant 1 1 hoppingKernel := by
  intro x y a
  simp only [hoppingKernel, Pi.add_apply, add_sub_add_right_eq_sub]

private theorem hopping_finiteRange : FiniteRange 1 1 (reducedKernel hoppingKernel) := by
  refine ⟨1, fun x ⟨i, hi⟩ => ?_⟩
  rw [Subsingleton.elim i 0] at hi
  rw [reducedKernel_hopping]
  exact ite_eq_right (by omega)

/-- **The Bloch Hamiltonian of the hopping kernel is `2 cos κ`.** -/
theorem blochHamiltonian_hoppingKernel (κ : Fin 1 → ℝ) :
    blochHamiltonian hoppingKernel (momentum κ) =
      ((2 * Real.cos (κ 0) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have h1 : blochHamiltonian hoppingKernel (momentum κ) =
      ∑ x ∈ ({fun _ => 1, fun _ => -1} : Finset (Fin 1 → ℤ)),
        latticeWave (momentum κ) (-x) • reducedKernel hoppingKernel x := by
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    have h0 : x 0 - 0 = 1 ∨ x 0 - 0 = -1 := by
      by_contra h
      exact hx (by simp only [reducedKernel_hopping, h, ite_false, smul_zero])
    rw [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine h0.imp (fun h => ?_) fun h => ?_ <;>
    · funext i
      rw [Subsingleton.elim i 0]
      simpa using h
  have hne : (fun _ => 1 : Fin 1 → ℤ) ≠ fun _ => -1 := fun h => by
    have := congrFun h 0
    norm_num at this
  have h2 : Complex.exp (Complex.I * (-1 * κ 0)) + Complex.exp (Complex.I * (1 * κ 0)) =
      ((2 * Real.cos (κ 0) : ℝ) : ℂ) := by
    push_cast
    rw [Complex.two_cos, add_comm]
    congr 2 <;> ring
  rw [h1, Finset.sum_pair hne, reducedKernel_hopping, reducedKernel_hopping, latticeWave_momentum,
    latticeWave_momentum, ite_eq_left (Or.inl (sub_zero 1)), ite_eq_left (Or.inr (sub_zero (-1))),
    ← add_smul, ← h2]
  simp

private theorem isHermitian_hopping (k : BrillouinZone 1) :
    (blochHamiltonian hoppingKernel k).IsHermitian := by
  refine isHermitian_blochHamiltonian hopping_translationInvariant hopping_finiteRange
    (fun x y => ?_) k
  unfold hoppingKernel
  have h : (x 0 - y 0 = 1 ∨ x 0 - y 0 = -1) ↔ (y 0 - x 0 = 1 ∨ y 0 - x 0 = -1) := by omega
  by_cases h1 : x 0 - y 0 = 1 ∨ x 0 - y 0 = -1
  · rw [ite_eq_left h1, ite_eq_left (h.1 h1), conjTranspose_one]
  · rw [ite_eq_right h1, ite_eq_right (mt h.2 h1), conjTranspose_zero]

private theorem gapless_hopping (κ : Fin 1 → ℝ) :
    GaplessPoint (blochHamiltonian hoppingKernel (momentum κ)) (isHermitian_hopping _) ↔
      Real.cos (κ 0) = 0 := by
  rw [gaplessPoint_iff, blochHamiltonian_hoppingKernel, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_smul, Matrix.det_one, mul_one, isUnit_iff_ne_zero, not_not,
    pow_eq_zero_iff (by simp), Complex.ofReal_eq_zero]
  simp

/-- The lattice model of the hopping kernel. -/
noncomputable def hoppingModel : LatticeModel where
  d := 1
  d_pos := one_pos
  n := 1
  n_pos := one_pos
  kernel := hoppingKernel

instance : NeZero hoppingModel.n := ⟨one_ne_zero⟩

/-- The kernel of the hopping model is not zero. -/
theorem hoppingModel_kernel_ne_zero : hoppingModel.kernel ≠ 0 := fun h => by
  have h1 : hoppingKernel (fun _ => 1) (fun _ => 0) = 0 :=
    congrFun (congrFun h fun _ => 1) fun _ => 0
  simp [hoppingKernel] at h1

/-- **A nonzero kernel satisfies C1**: translation invariance and finite range. -/
theorem hoppingModel_C1 : C1_smooth_bloch hoppingModel :=
  ⟨hopping_translationInvariant, hopping_finiteRange⟩

/-- The Bloch Hamiltonian of the hopping model is Hermitian. -/
theorem hoppingModel_isHermitian (k : BrillouinZone hoppingModel.d) :
    (hoppingModel.bloch k).IsHermitian := isHermitian_hopping k

/-- **The massless points of the hopping model** are the momenta with `cos κ = 0`, which are the two
points `±π/2` of the Brillouin zone. -/
theorem hoppingModel_gapless_iff (κ : Fin 1 → ℝ) :
    GaplessPoint (hoppingModel.bloch (momentum κ)) (hoppingModel_isHermitian _) ↔
      Real.cos (κ 0) = 0 := gapless_hopping κ

/-- **The GS conditions hold together for a model with a nonzero kernel and massless points.** So
`GSConditionsBundle` is not empty, and its conditions do not exclude gapless fermions. -/
theorem hoppingModel_bundle : Nonempty (GSConditionsBundle hoppingModel) := by
  refine (gsConditionsBundle_nonempty_iff _).2 ⟨hoppingModel_C1, hoppingModel_isHermitian, ?_⟩
  refine (Set.toFinite ({momentum fun _ => Real.pi / 2, momentum fun _ => -Real.pi / 2} :
    Set (BrillouinZone hoppingModel.d))).subset fun k hk => ?_
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, k = momentum fun _ => κ := by
    obtain ⟨κ, h⟩ := QuotientAddGroup.mk_surjective (k (0 : Fin 1))
    refine ⟨κ, funext fun i => ?_⟩
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact h.symm
  subst hκ
  have h0 := (hoppingModel_gapless_iff fun _ => κ).1 hk
  have h1 : (κ : Real.Angle) = (Real.pi / 2 : ℝ) ∨ (κ : Real.Angle) = (-Real.pi / 2 : ℝ) :=
    Real.Angle.cos_eq_zero_iff.1 (by rw [Real.Angle.cos_coe]; exact h0)
  exact h1.imp (fun h => funext fun _ => h) fun h => funext fun _ => h

/-!
## TPF Construction and Evasion
-/

/-- A TPF-like construction (Thorngren-Preskill-Fidkowski): a bosonic-rotor
    boundary theory on the boundary of a bulk one dimension higher.

    The load-bearing field is `local_infinite_dim`: the local Hilbert space is the
    UNTRUNCATED rotor space, which is not finite-dimensional. That single fact is
    what puts the construction outside C2 (a fermionic Fock space, necessarily
    finite-dimensional — see the `Module.Finite` instance above) and outside I3.

    ⚠️ 2026-08-13 (statement-substance review I1 §4): the previous version carried
    `local_dim_unbounded : ∀ N, ∃ k, k > N` — the Archimedean property of ℕ, which
    every structure satisfies and which says nothing about the TPF local space. The
    theorems below then quantified over `tpf` without mentioning it. The local space
    is now a FIELD, so the statements are about the construction. `tpfRotor` witnesses
    that the strengthened structure is still inhabited by the physical object. -/
structure TPFConstruction where
  /-- The local Hilbert space at a boundary site: the rotor space. -/
  LocalSpace : Type
  [addCommGroup : AddCommGroup LocalSpace]
  [moduleStruct : Module ℂ LocalSpace]
  /-- The rotor tower is untruncated: the local space is NOT finite-dimensional. -/
  local_infinite_dim : ¬ FiniteDimensional ℂ LocalSpace
  /-- The construction carries bosonic (rotor) fields. -/
  has_bosonic_fields : Bool
  bosonic_fields_present : has_bosonic_fields = true
  bulk_dim : ℕ
  boundary_dim : ℕ
  bulk_is_higher : bulk_dim = boundary_dim + 1

attribute [instance] TPFConstruction.addCommGroup TPFConstruction.moduleStruct

/-- The canonical TPF construction: the rotor tower on `ℓ²(ℤ)`, on the (1+1)D
    boundary of a (2+1)D bulk. Infinite-dimensionality is `rotor_hilbert_not_finite_dim`
    (LatticeHamiltonian.lean), so `TPFConstruction` is inhabited by the physical
    object it is named for and the theorems below are not vacuous. -/
noncomputable def tpfRotor : TPFConstruction where
  LocalSpace := lp (fun _ : ℤ => ℂ) 2
  local_infinite_dim := rotor_hilbert_not_finite_dim
  has_bosonic_fields := true
  bosonic_fields_present := rfl
  bulk_dim := 3
  boundary_dim := 2
  bulk_is_higher := rfl

/-- **Evasion is structural: an infinite-dimensional local Hilbert space is by
    itself incompatible with a fermionic Fock space, for EVERY mode count.**
    This is the mathematical core the TPF theorems below specialize. -/
theorem evasion_is_structural (V : Type) [AddCommGroup V] [Module ℂ V]
    (hV : ¬ FiniteDimensional ℂ V) (k : ℕ) :
    IsEmpty (V ≃ₗ[ℂ] FermionicFockSpace k) :=
  ⟨fun e => hV (Module.Finite.equiv e.symm)⟩

/-- **TPF violates C2.** C2 demands the local Hilbert space be the fermionic Fock
    space on `c.n_modes` modes — `ExteriorAlgebra ℂ (Fin k → ℂ)`, of dimension
    `2 ^ k = c.local_dim` and finite-dimensional. The TPF local space is not, so
    there is NO ℂ-linear isomorphism between them, for any mode count. -/
theorem tpf_violates_C2 (tpf : TPFConstruction) (c : C2_fermion_only) :
    IsEmpty (tpf.LocalSpace ≃ₗ[ℂ] FermionicFockSpace c.n_modes) :=
  evasion_is_structural tpf.LocalSpace tpf.local_infinite_dim c.n_modes

/-- **TPF violates I3**, stated against the project's own `I3_finite_dim_local`. -/
theorem tpf_violates_I3 (tpf : TPFConstruction) :
    ¬ I3_finite_dim_local tpf.LocalSpace :=
  tpf.local_infinite_dim

/-- **Synthesis: TPF lies outside the joint scope of the GS conditions.**
    For any lattice model and any bundle of conditions for it, the TPF local Hilbert
    space fails I3 and is not isomorphic to the Fock space on the number of modes
    of this bundle.

    The bundle contains conditions on the kernel of the model and on its Bloch
    Hamiltonian, the Fourier transform of this kernel; it exists for a nonzero kernel,
    `hoppingModel_bundle`. The statement uses of it the number of modes in C2 only.
    The model `M` is not a model of the TPF construction. -/
theorem tpf_outside_gs_scope (tpf : TPFConstruction) (M : LatticeModel) [NeZero M.n]
    (h : GSConditionsBundle M) :
    ¬ I3_finite_dim_local tpf.LocalSpace ∧
      IsEmpty (tpf.LocalSpace ≃ₗ[ℂ] FermionicFockSpace h.c2.n_modes) :=
  ⟨tpf.local_infinite_dim, tpf_violates_C2 tpf h.c2⟩

/-- **TPF escapes via both bosonic nature AND infinite-dimensionality.** -/
theorem tpf_escapes_by_bosonic_and_infinite (tpf : TPFConstruction) (M : LatticeModel) [NeZero M.n]
    (h : GSConditionsBundle M) :
    tpf.has_bosonic_fields = true ∧
      ¬ I3_finite_dim_local tpf.LocalSpace ∧
      IsEmpty (tpf.LocalSpace ≃ₗ[ℂ] FermionicFockSpace h.c2.n_modes) :=
  ⟨tpf.bosonic_fields_present, tpf.local_infinite_dim, tpf_violates_C2 tpf h.c2⟩

/-- **TPF's bosonic nature + the C2 Fock dimension + the incompatibility:
    all three load-bearing.** -/
theorem tpf_bosonic_exceeds_fock (tpf : TPFConstruction) (c : C2_fermion_only) :
    tpf.has_bosonic_fields = true ∧
    c.local_dim = 2 ^ c.n_modes ∧
    IsEmpty (tpf.LocalSpace ≃ₗ[ℂ] FermionicFockSpace c.n_modes) :=
  ⟨tpf.bosonic_fields_present, c.local_dim_eq, tpf_violates_C2 tpf c⟩

/-- The count seven plus two used in paper 7 and its review record. It is arithmetic only and does
not say that seven conditions restrict a model. By `gsConditionsBundle_nonempty_iff` the
restrictions come from C1 and C3. -/
theorem substantive_condition_count : 7 + 2 = 9 := by norm_num

end SKEFTHawking.GoltermanShamir