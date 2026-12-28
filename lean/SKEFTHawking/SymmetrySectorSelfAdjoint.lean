import Physlib.QuantumMechanics.Operators.SpectralTheory.KatoRellich
import Mathlib

/-!
# Essential self-adjointness on spin copies and in a symmetry sector

Three operator-theoretic facts, stated for a general complex Hilbert space, that carry essential
self-adjointness from a spin-independent Hamiltonian to the physical electron space.

## Inputs (PhysLib)

* `LinearPMap.IsEssentiallySelfAdjoint.dense_range_sub_smul` and
  `LinearPMap.IsSymmetric.isEssentiallySelfAdjoint_of_defectNumber_eq_zero`: the dense-range
  characterisation of essential self-adjointness.

## Derived here

* `isEssentiallySelfAdjoint_copies`: `T ⊗ 1` on finitely many copies is essentially self-adjoint.
* `isEssentiallySelfAdjoint_restrictTo`: the part of `T` in a closed subspace is essentially
  self-adjoint when a bounded idempotent onto the subspace preserves the domain and commutes
  with `T`.
* `isEssentiallySelfAdjoint_domRestrict`: change of core under graph-norm approximation.
* `closure_copies`, `closure_restrictTo`, `closure_restrictTo_signSubspace`: the closure of the
  operator on copies, in a subspace or in a sector is the corresponding construction applied to
  the closure.
* `isEssentiallySelfAdjoint_restrictTo_signSubspace`: the same for the sector on which a finite
  group of bounded operators, each preserving the domain and commuting with `T`, acts by a
  sign character.
-/

namespace SKEFTHawking.DFT
open LinearPMap Complex

section Abstract
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Approximate solvability of `(T - z) x = w` for an essentially self-adjoint `T`, `z` non-real. -/
lemma exists_approx_of_isEssentiallySelfAdjoint {T : H →ₗ.[ℂ] H} (hT : T.IsEssentiallySelfAdjoint)
    {z : ℂ} (hz : z.im ≠ 0) (w : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : T.domain, ‖T x - z • (x : H) - w‖ < ε := by
  have hd := hT.dense_range_sub_smul hz
  obtain ⟨y, hy, hyw⟩ := Metric.mem_closure_iff.mp (hd w) ε hε
  obtain ⟨x, rfl⟩ := hy
  refine ⟨⟨x, x.2.1⟩, ?_⟩
  rw [dist_comm, dist_eq_norm] at hyw
  simpa [LinearPMap.sub_apply, LinearPMap.smul_apply] using hyw

/-- Converse form of the basic criterion, stated with approximate solvability. -/
lemma isEssentiallySelfAdjoint_of_approx {S : H →ₗ.[ℂ] H} (hS : S.IsSymmetric)
    (hd : S.HasDenseDomain)
    (h : ∀ z : ℂ, z = I ∨ z = -I → ∀ (w : H) (ε : ℝ), 0 < ε →
      ∃ x : S.domain, ‖S x - z • (x : H) - w‖ < ε) :
    S.IsEssentiallySelfAdjoint := by
  have key : ∀ z : ℂ, z = I ∨ z = -I → S.defectNumber z = 0 := by
    intro z hz
    rw [defectNumber_eq_zero_iff_dense]
    intro w
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨x, hx⟩ := h z hz w ε hε
    refine ⟨(S - z • 1) ⟨x, ⟨x.2, trivial⟩⟩, ⟨⟨x, ⟨x.2, trivial⟩⟩, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    simpa [LinearPMap.sub_apply, LinearPMap.smul_apply] using hx
  exact hS.isEssentiallySelfAdjoint_of_defectNumber_eq_zero hd (key I (Or.inl rfl))
    (key (-I) (Or.inr rfl))

/-! ### Reduction by a commuting idempotent -/

/-- The part of `T` in an invariant subspace `M`, as an operator on `M`. -/
def restrictTo (T : H →ₗ.[ℂ] H) (M : Submodule ℂ H)
    (hinv : ∀ x : T.domain, (x : H) ∈ M → T x ∈ M) : M →ₗ.[ℂ] M where
  domain := T.domain.comap M.subtype
  toFun := LinearMap.codRestrict M
    (T.toFun ∘ₗ (M.subtype.domRestrict (T.domain.comap M.subtype)).codRestrict T.domain
      (fun m => m.2))
    (fun m => hinv _ (m : M).2)

omit [CompleteSpace H] in
lemma restrictTo_apply_coe (T : H →ₗ.[ℂ] H) (M : Submodule ℂ H)
    (hinv : ∀ x : T.domain, (x : H) ∈ M → T x ∈ M) (m : (restrictTo T M hinv).domain) :
    ((restrictTo T M hinv m : M) : H) = T ⟨((m : M) : H), m.2⟩ := rfl

/-- **Reduction.** Let `T` be essentially self-adjoint and `P` a bounded operator with range in
the closed subspace `M`, equal to the identity on `M`, mapping the domain of `T` into itself and
commuting with `T` there. Then the part of `T` in `M` is essentially self-adjoint on
`dom T ∩ M`, as an operator on the Hilbert space `M`. -/
theorem isEssentiallySelfAdjoint_restrictTo {T : H →ₗ.[ℂ] H} (hT : T.IsEssentiallySelfAdjoint)
    (M : Submodule ℂ H) [CompleteSpace M] (P : H →L[ℂ] H)
    (hPM : ∀ x, P x ∈ M) (hPid : ∀ m ∈ M, P m = m)
    (hPdom : ∀ x ∈ T.domain, P x ∈ T.domain)
    (hPT : ∀ x : T.domain, T ⟨P x, hPdom x x.2⟩ = P (T x))
    (hinv : ∀ x : T.domain, (x : H) ∈ M → T x ∈ M) :
    (restrictTo T M hinv).IsEssentiallySelfAdjoint := by
  have hc : 0 < ‖P‖ + 1 := by positivity
  have hPle : ∀ v : H, ‖P v‖ ≤ (‖P‖ + 1) * ‖v‖ := fun v =>
    (P.le_opNorm v).trans (by gcongr; linarith)
  refine isEssentiallySelfAdjoint_of_approx ?_ ?_ ?_
  · intro x y
    have := hT.isSymmetric ⟨((x : M) : H), x.2⟩ ⟨((y : M) : H), y.2⟩
    simpa [Submodule.coe_inner, restrictTo_apply_coe] using this
  · intro m
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨x, hx, hxm⟩ := Metric.mem_closure_iff.mp (hT.hasDenseDomain (m : H))
      (ε / (‖P‖ + 1)) (by positivity)
    refine ⟨⟨P x, hPM x⟩, hPdom x hx, ?_⟩
    rw [dist_comm, dist_eq_norm] at hxm ⊢
    have h1 : ‖P (x - (m : H))‖ < ε :=
      (hPle _).trans_lt (by rwa [lt_div_iff₀' hc] at hxm)
    rw [← Submodule.norm_coe]
    simpa [_root_.map_sub, hPid _ m.2] using h1
  · intro z hz w ε hε
    have hzim : z.im ≠ 0 := by rcases hz with rfl | rfl <;> simp
    obtain ⟨x, hx⟩ := exists_approx_of_isEssentiallySelfAdjoint hT hzim (w : H) (show 0 < ε / (‖P‖ + 1) by positivity)
    refine ⟨⟨⟨P x, hPM x⟩, hPdom x x.2⟩, ?_⟩
    have h1 : ‖P (T x - z • (x : H) - (w : H))‖ < ε :=
      (hPle _).trans_lt (by rwa [lt_div_iff₀' hc] at hx)
    have h2 : T ⟨P x, hPdom x x.2⟩ - z • P (x : H) - (w : H)
        = P (T x - z • (x : H) - (w : H)) := by
      simp [_root_.map_sub, hPT x, hPid _ w.2]
    rw [← h2] at h1
    rw [← Submodule.norm_coe]
    simpa [restrictTo_apply_coe] using h1

/-- Exact solvability of `(S - z) x = w` for a self-adjoint `S` and non-real `z`. -/
lemma exists_solve_of_isSelfAdjoint {S : H →ₗ.[ℂ] H} (hS : IsSelfAdjoint S)
    {z : ℂ} (hz : z.im ≠ 0) (w : H) : ∃ x : S.domain, S x - z • (x : H) = w := by
  obtain ⟨x, hx⟩ := LinearPMap.IsSelfAdjoint.sub_smul_surjective hS hz w
  exact ⟨⟨x, x.2.1⟩, by simpa [LinearPMap.sub_apply, LinearPMap.smul_apply] using hx⟩

/-- A symmetric, densely defined operator with `(S ∓ i) x = w` solvable for every `w` is
self-adjoint. -/
lemma isSelfAdjoint_of_solve {S : H →ₗ.[ℂ] H} (hS : S.IsSymmetric) (hd : S.HasDenseDomain)
    (h : ∀ z : ℂ, z = I ∨ z = -I → ∀ w : H, ∃ x : S.domain, S x - z • (x : H) = w) :
    IsSelfAdjoint S := by
  refine hS.isSelfAdjoint_of_range_eq_top hd ?_ ?_
  · refine LinearMap.range_eq_top.mpr fun w => ?_
    obtain ⟨x, hx⟩ := h (-I) (Or.inr rfl) w
    refine ⟨⟨x, ⟨x.2, trivial⟩⟩, ?_⟩
    simpa [LinearPMap.add_apply, LinearPMap.smul_apply, sub_eq_add_neg] using hx
  · refine LinearMap.range_eq_top.mpr fun w => ?_
    obtain ⟨x, hx⟩ := h I (Or.inl rfl) w
    refine ⟨⟨x, ⟨x.2, trivial⟩⟩, ?_⟩
    simpa [LinearPMap.sub_apply, LinearPMap.smul_apply] using hx

/-- **Change of core.** If every vector of the domain of an essentially self-adjoint `T` is a
limit, in the graph norm, of vectors of a submodule `D`, then `T` restricted to `D` is
essentially self-adjoint. -/
theorem isEssentiallySelfAdjoint_domRestrict {T : H →ₗ.[ℂ] H} (hT : T.IsEssentiallySelfAdjoint)
    (D : Submodule ℂ H)
    (happrox : ∀ (x : T.domain) (ε : ℝ), 0 < ε →
      ∃ y : T.domain, (y : H) ∈ D ∧ ‖(y : H) - x‖ < ε ∧ ‖T y - T x‖ < ε) :
    (T.domRestrict D).IsEssentiallySelfAdjoint := by
  have happ : ∀ y : (T.domRestrict D).domain, T.domRestrict D y = T ⟨y, y.2.2⟩ := fun y =>
    LinearPMap.domRestrict_apply rfl
  refine isEssentiallySelfAdjoint_of_approx ?_ ?_ ?_
  · intro x y
    rw [happ, happ]
    exact hT.isSymmetric ⟨x, x.2.2⟩ ⟨y, y.2.2⟩
  · intro v
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨x, hx, hxv⟩ := Metric.mem_closure_iff.mp (hT.hasDenseDomain v) (ε / 2) (by positivity)
    obtain ⟨y, hyD, hyx, -⟩ := happrox ⟨x, hx⟩ (ε / 2) (by positivity)
    refine ⟨y, ⟨hyD, y.2⟩, ?_⟩
    rw [dist_eq_norm] at hxv ⊢
    calc ‖v - (y : H)‖ = ‖(v - x) - ((y : H) - x)‖ := by congr 1; abel
      _ ≤ ‖v - x‖ + ‖(y : H) - x‖ := norm_sub_le _ _
      _ < ε := by linarith
  · intro z hz w ε hε
    have hzim : z.im ≠ 0 := by rcases hz with rfl | rfl <;> simp
    have hz1 : ‖z‖ = 1 := by rcases hz with rfl | rfl <;> simp
    obtain ⟨x, hx⟩ := exists_approx_of_isEssentiallySelfAdjoint hT hzim w (show 0 < ε / 3 by positivity)
    obtain ⟨y, hyD, hyx, hTyx⟩ := happrox x (ε / 3) (by positivity)
    refine ⟨⟨y, ⟨hyD, y.2⟩⟩, ?_⟩
    rw [happ]
    have h3 : ‖z • ((y : H) - x)‖ < ε / 3 := by rw [norm_smul, hz1, one_mul]; exact hyx
    calc ‖T ⟨(y : H), y.2⟩ - z • (y : H) - w‖
        = ‖(T x - z • (x : H) - w) + (T y - T x) - z • ((y : H) - x)‖ := by
          congr 1; rw [smul_sub]; abel
      _ ≤ ‖T x - z • (x : H) - w‖ + ‖T y - T x‖ + ‖z • ((y : H) - x)‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ < ε := by linarith

omit [CompleteSpace H] in
/-- A bounded operator that preserves the domain of a closable `T` and commutes with `T` there
also preserves the domain of the closure and commutes with the closure. -/
lemma closure_commute {T : H →ₗ.[ℂ] H} (hT : T.IsClosable) (P : H →L[ℂ] H)
    (hPdom : ∀ x ∈ T.domain, P x ∈ T.domain)
    (hPT : ∀ x : T.domain, T ⟨P x, hPdom x x.2⟩ = P (T x)) (x : T.closure.domain) :
    ∃ h : P x ∈ T.closure.domain, T.closure ⟨P x, h⟩ = P (T.closure x) := by
  have hx : ((x : H), T.closure x) ∈ closure (T.graph : Set (H × H)) := by
    have : ((x : H), T.closure x) ∈ T.graph.topologicalClosure := by
      rw [hT.graph_closure_eq_closure_graph]; exact T.closure.mem_graph x
    exact this
  have hmaps : Set.MapsTo (fun q : H × H => (P q.1, P q.2)) (T.graph : Set (H × H))
      (T.graph : Set (H × H)) := by
    rintro ⟨a, b⟩ hab
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff T).mp hab
    simp only at hy1 hy2
    subst hy1 hy2
    exact (LinearPMap.mem_graph_iff T).mpr ⟨⟨P y, hPdom y y.2⟩, rfl, hPT y⟩
  have hcont : Continuous (fun q : H × H => (P q.1, P q.2)) := by fun_prop
  have h2 : (P (x : H), P (T.closure x)) ∈ (T.closure.graph : Set (H × H)) := by
    have := map_mem_closure hcont hx hmaps
    rw [← hT.graph_closure_eq_closure_graph]
    exact this
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff T.closure).mp h2
  simp only at hy1 hy2
  refine ⟨hy1 ▸ y.2, ?_⟩
  rw [← hy2]
  congr 1
  exact Subtype.ext hy1.symm

/-- The part of a self-adjoint `S` in a closed subspace `M` is self-adjoint, under the
hypotheses of `isEssentiallySelfAdjoint_restrictTo`. -/
theorem isSelfAdjoint_restrictTo {S : H →ₗ.[ℂ] H} (hS : IsSelfAdjoint S)
    (M : Submodule ℂ H) [CompleteSpace M] (P : H →L[ℂ] H)
    (hPM : ∀ x, P x ∈ M) (hPid : ∀ m ∈ M, P m = m)
    (hPdom : ∀ x ∈ S.domain, P x ∈ S.domain)
    (hPT : ∀ x : S.domain, S ⟨P x, hPdom x x.2⟩ = P (S x))
    (hinv : ∀ x : S.domain, (x : H) ∈ M → S x ∈ M) :
    IsSelfAdjoint (restrictTo S M hinv) := by
  have hess := isEssentiallySelfAdjoint_restrictTo
    (LinearPMap.IsSelfAdjoint.isEssentiallySelfAdjoint hS) M P hPM hPid hPdom hPT hinv
  refine isSelfAdjoint_of_solve hess.isSymmetric hess.hasDenseDomain ?_
  intro z hz w
  have hzim : z.im ≠ 0 := by rcases hz with rfl | rfl <;> simp
  obtain ⟨x, hx⟩ := exists_solve_of_isSelfAdjoint hS hzim (w : H)
  refine ⟨⟨⟨P x, hPM x⟩, hPdom x x.2⟩, Subtype.ext ?_⟩
  have h2 : S ⟨P x, hPdom x x.2⟩ - z • P (x : H) = (w : H) := by
    rw [hPT x, ← _root_.map_smul, ← _root_.map_sub, hx, hPid _ w.2]
  simpa [restrictTo_apply_coe] using h2

omit [CompleteSpace H] in
/-- Restriction to a subspace preserves extension. -/
lemma restrictTo_mono {T S : H →ₗ.[ℂ] H} (h : T ≤ S) (M : Submodule ℂ H)
    (hT : ∀ x : T.domain, (x : H) ∈ M → T x ∈ M) (hS : ∀ x : S.domain, (x : H) ∈ M → S x ∈ M) :
    restrictTo T M hT ≤ restrictTo S M hS :=
  ⟨fun _ hm => h.1 hm, fun _ _ hxy => Subtype.ext (h.2 (congrArg Subtype.val hxy))⟩

/-- **Closure of the reduced operator.** Under the hypotheses of
`isEssentiallySelfAdjoint_restrictTo`, the closure of the part of `T` in `M` is the part of
`T.closure` in `M`. In particular its domain is `dom T.closure ∩ M`. -/
theorem closure_restrictTo {T : H →ₗ.[ℂ] H} (hT : T.IsEssentiallySelfAdjoint)
    (M : Submodule ℂ H) [CompleteSpace M] (P : H →L[ℂ] H)
    (hPM : ∀ x, P x ∈ M) (hPid : ∀ m ∈ M, P m = m)
    (hPdom : ∀ x ∈ T.domain, P x ∈ T.domain)
    (hPT : ∀ x : T.domain, T ⟨P x, hPdom x x.2⟩ = P (T x))
    (hinv : ∀ x : T.domain, (x : H) ∈ M → T x ∈ M)
    (hinv' : ∀ x : T.closure.domain, (x : H) ∈ M → T.closure x ∈ M) :
    (restrictTo T M hinv).closure = restrictTo T.closure M hinv' := by
  have hc := closure_commute hT.isClosable P hPdom hPT
  refine ((isEssentiallySelfAdjoint_restrictTo hT M P hPM hPid hPdom hPT
    hinv).unique_self_adjoint_extension (restrictTo_mono T.le_closure M hinv hinv') ?_).symm
  exact isSelfAdjoint_restrictTo hT M P hPM hPid (fun x hx => (hc ⟨x, hx⟩).1)
    (fun x => (hc x).2) hinv'

end Abstract
/-! ### Finitely many copies (spin components) -/

section Copies
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type*) [Fintype ι]

/-- `T ⊗ 1` on `H ⊗ ℂ^ι`, realised as `T` acting on each component of `ι → H` with the `ℓ²`
norm. Its domain is the set of families all of whose components lie in the domain of `T`. -/
def copies (T : H →ₗ.[ℂ] H) : PiLp 2 (fun _ : ι => H) →ₗ.[ℂ] PiLp 2 (fun _ : ι => H) where
  domain :=
    { carrier := {Ψ | ∀ s, Ψ s ∈ T.domain}
      add_mem' := fun ha hb s => T.domain.add_mem (ha s) (hb s)
      zero_mem' := fun _ => T.domain.zero_mem
      smul_mem' := fun c _ ha s => T.domain.smul_mem c (ha s) }
  toFun :=
    { toFun := fun Ψ => WithLp.toLp 2 (fun s => T ⟨(Ψ : PiLp 2 (fun _ : ι => H)) s, Ψ.2 s⟩)
      map_add' := fun Ψ Φ => by
        ext s
        exact T.map_add ⟨_, Ψ.2 s⟩ ⟨_, Φ.2 s⟩
      map_smul' := fun c Ψ => by
        ext s
        exact T.map_smul c ⟨_, Ψ.2 s⟩ }

variable {ι}

omit [CompleteSpace H] [Fintype ι] in
lemma copies_apply (T : H →ₗ.[ℂ] H) (Ψ : (copies ι T).domain) (s : ι) :
    (copies ι T Ψ) s = T ⟨(Ψ : PiLp 2 (fun _ : ι => H)) s, Ψ.2 s⟩ := rfl

omit [CompleteSpace H] [InnerProductSpace ℂ H] in
lemma norm_lt_of_forall_apply (Ψ : PiLp 2 (fun _ : ι => H)) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s, ‖Ψ s‖ < δ / (Fintype.card ι + 1)) : ‖Ψ‖ < δ := by
  have hc : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  have hsq : ‖Ψ‖ ^ 2 ≤ Fintype.card ι * (δ / (Fintype.card ι + 1)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ s, ‖Ψ s‖ ^ 2 ≤ ∑ _s : ι, (δ / (Fintype.card ι + 1)) ^ 2 :=
          Finset.sum_le_sum fun s _ => pow_le_pow_left₀ (norm_nonneg _) (h s).le 2
      _ = Fintype.card ι * (δ / (Fintype.card ι + 1)) ^ 2 := by simp
  have h2 : (Fintype.card ι : ℝ) * (δ / (Fintype.card ι + 1)) ^ 2 < δ ^ 2 := by
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ Fintype.card ι := by positivity
    nlinarith [mul_pos (sq_pos_of_pos hδ) hc, mul_nonneg (sq_nonneg δ) (mul_nonneg this this),
      mul_nonneg (sq_nonneg δ) this]
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le (hsq.trans_lt h2)

/-- **Spin.** If `T` is essentially self-adjoint then so is `T ⊗ 1` on finitely many copies. -/
theorem isEssentiallySelfAdjoint_copies {T : H →ₗ.[ℂ] H} (hT : T.IsEssentiallySelfAdjoint) :
    (copies ι T).IsEssentiallySelfAdjoint := by
  have hc : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  refine isEssentiallySelfAdjoint_of_approx ?_ ?_ ?_
  · intro Ψ Φ
    simp only [PiLp.inner_apply, copies_apply]
    exact Finset.sum_congr rfl fun s _ => hT.isSymmetric ⟨_, Ψ.2 s⟩ ⟨_, Φ.2 s⟩
  · intro Ψ
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    have : ∀ s, ∃ x ∈ T.domain, ‖Ψ s - x‖ < ε / (Fintype.card ι + 1) := fun s => by
      obtain ⟨x, hx, hxm⟩ := Metric.mem_closure_iff.mp (hT.hasDenseDomain (Ψ s))
        (ε / (Fintype.card ι + 1)) (by positivity)
      exact ⟨x, hx, by rwa [dist_eq_norm] at hxm⟩
    choose x hx hxΨ using this
    refine ⟨WithLp.toLp 2 x, fun s => hx s, ?_⟩
    rw [dist_eq_norm]
    exact norm_lt_of_forall_apply _ hε fun s => by simpa using hxΨ s
  · intro z hz w ε hε
    have hzim : z.im ≠ 0 := by rcases hz with rfl | rfl <;> simp
    have : ∀ s, ∃ x : T.domain, ‖T x - z • (x : H) - w s‖ < ε / (Fintype.card ι + 1) :=
      fun s => exists_approx_of_isEssentiallySelfAdjoint hT hzim (w s) (by positivity)
    choose x hx using this
    refine ⟨⟨WithLp.toLp 2 fun s => (x s : H), fun s => (x s).2⟩, ?_⟩
    exact norm_lt_of_forall_apply _ hε fun s => by simpa [copies_apply] using hx s

/-- `S ⊗ 1` is self-adjoint when `S` is. -/
theorem isSelfAdjoint_copies {S : H →ₗ.[ℂ] H} (hS : IsSelfAdjoint S) :
    IsSelfAdjoint (copies ι S) := by
  have hess := isEssentiallySelfAdjoint_copies (ι := ι)
    (LinearPMap.IsSelfAdjoint.isEssentiallySelfAdjoint hS)
  refine isSelfAdjoint_of_solve hess.isSymmetric hess.hasDenseDomain ?_
  intro z hz w
  have hzim : z.im ≠ 0 := by rcases hz with rfl | rfl <;> simp
  choose x hx using fun s => exists_solve_of_isSelfAdjoint hS hzim (w s)
  refine ⟨⟨WithLp.toLp 2 fun s => (x s : H), fun s => (x s).2⟩, PiLp.ext fun s => ?_⟩
  simpa [copies_apply] using hx s

omit [CompleteSpace H] [Fintype ι] in
/-- Taking copies preserves extension. -/
lemma copies_mono {T S : H →ₗ.[ℂ] H} (h : T ≤ S) : copies ι T ≤ copies ι S :=
  ⟨fun _ hΨ s => h.1 (hΨ s), fun _ _ hxy => PiLp.ext fun s => h.2 (congrArg (fun Φ => Φ s) hxy)⟩

/-- **Closure with spin.** The closure of `T ⊗ 1` is `T.closure ⊗ 1`: its domain is the set of
families all of whose components lie in the domain of `T.closure`. -/
theorem closure_copies {T : H →ₗ.[ℂ] H} (hT : T.IsEssentiallySelfAdjoint) :
    (copies ι T).closure = copies ι T.closure :=
  ((isEssentiallySelfAdjoint_copies hT).unique_self_adjoint_extension
    (copies_mono T.le_closure) (isSelfAdjoint_copies hT)).symm

end Copies

/-! ### The subspace on which a finite group acts by a sign character -/

section Twisted
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {G : Type*} [Group G] [Fintype G]

/-- The vectors on which every `W g` acts as the sign `χ g`. For the symmetric group with
`χ = sign` this is the antisymmetric subspace. -/
def signSubspace (W : G →* (K →L[ℂ] K)) (χ : G →* ℤˣ) : Submodule ℂ K where
  carrier := {Ψ | ∀ g, W g Ψ = ((χ g : ℤ) : ℂ) • Ψ}
  add_mem' := fun ha hb g => by simp [ha g, hb g]
  zero_mem' := fun g => by simp
  smul_mem' := fun c _ ha g => by
    show W g (c • _) = _
    rw [_root_.map_smul, ha g, smul_comm]

omit [CompleteSpace K] [Fintype G] in
lemma isClosed_signSubspace (W : G →* (K →L[ℂ] K)) (χ : G →* ℤˣ) :
    IsClosed (signSubspace W χ : Set K) := by
  have : (signSubspace W χ : Set K) = ⋂ g, {Ψ | W g Ψ = ((χ g : ℤ) : ℂ) • Ψ} := by
    ext Ψ; simp [signSubspace]
  rw [this]
  exact isClosed_iInter fun g => isClosed_eq (W g).continuous (continuous_const_smul _)

instance (W : G →* (K →L[ℂ] K)) (χ : G →* ℤˣ) : CompleteSpace (signSubspace W χ) :=
  (isClosed_signSubspace W χ).completeSpace_coe

/-- The sign-weighted group average, the projection onto `signSubspace W χ`. -/
noncomputable def signProjector (W : G →* (K →L[ℂ] K)) (χ : G →* ℤˣ) : K →L[ℂ] K :=
  ((Fintype.card G : ℂ))⁻¹ • ∑ g, ((χ g : ℤ) : ℂ) • W g

omit [CompleteSpace K] in
lemma signProjector_apply (W : G →* (K →L[ℂ] K)) (χ : G →* ℤˣ) (Ψ : K) :
    signProjector W χ Ψ = ((Fintype.card G : ℂ))⁻¹ • ∑ g, ((χ g : ℤ) : ℂ) • W g Ψ := by
  simp [signProjector]

lemma sign_mul_self_cast (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp

omit [CompleteSpace K] in
lemma signProjector_mem (W : G →* (K →L[ℂ] K)) (χ : G →* ℤˣ) (Ψ : K) :
    signProjector W χ Ψ ∈ signSubspace W χ := by
  intro h
  rw [signProjector_apply, _root_.map_smul, _root_.map_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft h)]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hW : W (h * g) Ψ = W h (W g Ψ) := by rw [map_mul]; rfl
  rw [Equiv.coe_mulLeft, hW, map_mul, Units.val_mul, Int.cast_mul, smul_smul,
    ← mul_assoc, sign_mul_self_cast, one_mul, _root_.map_smul]

omit [CompleteSpace K] in
lemma signProjector_of_mem (W : G →* (K →L[ℂ] K)) (χ : G →* ℤˣ) {Ψ : K}
    (hΨ : Ψ ∈ signSubspace W χ) : signProjector W χ Ψ = Ψ := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [signProjector_apply]
  have : ∀ g, ((χ g : ℤ) : ℂ) • W g Ψ = Ψ := fun g => by
    rw [hΨ g, smul_smul, sign_mul_self_cast, one_smul]
  simp only [this, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [inv_mul_cancel₀ hcard, one_smul]

omit [CompleteSpace K] in
lemma signProjector_mem_domain {T : K →ₗ.[ℂ] K} (W : G →* (K →L[ℂ] K)) (χ : G →* ℤˣ)
    (hdom : ∀ g, ∀ x ∈ T.domain, W g x ∈ T.domain) :
    ∀ x ∈ T.domain, signProjector W χ x ∈ T.domain := fun x hx => by
  rw [signProjector_apply]
  exact T.domain.smul_mem _ (T.domain.sum_mem fun g _ => T.domain.smul_mem _ (hdom g x hx))

omit [CompleteSpace K] in
lemma signProjector_commute {T : K →ₗ.[ℂ] K} (W : G →* (K →L[ℂ] K)) (χ : G →* ℤˣ)
    (hdom : ∀ g, ∀ x ∈ T.domain, W g x ∈ T.domain)
    (hcomm : ∀ g, ∀ x : T.domain, T ⟨W g x, hdom g x x.2⟩ = W g (T x)) (x : T.domain) :
    T ⟨signProjector W χ x, signProjector_mem_domain W χ hdom x x.2⟩
      = signProjector W χ (T x) := by
  have hx : (⟨signProjector W χ x, signProjector_mem_domain W χ hdom x x.2⟩ : T.domain)
      = ((Fintype.card G : ℂ))⁻¹ • ∑ g, ((χ g : ℤ) : ℂ) • (⟨W g x, hdom g x x.2⟩ : T.domain) :=
    Subtype.ext (by simp [signProjector_apply])
  have hsum : T (∑ g, ((χ g : ℤ) : ℂ) • (⟨W g x, hdom g x x.2⟩ : T.domain))
      = ∑ g, ((χ g : ℤ) : ℂ) • W g (T x) := by
    show T.toFun _ = _
    rw [_root_.map_sum]
    exact Finset.sum_congr rfl fun g _ => by
      show T (_ • _) = _
      rw [T.map_smul, hcomm g x]
  rw [hx, T.map_smul, hsum, signProjector_apply]

/-- **Reduction to a symmetry sector.** Let `T` be essentially self-adjoint and let a finite
group act by bounded operators `W g` that map the domain of `T` into itself and commute with `T`
there. Then for any sign character `χ` the part of `T` in the sector `signSubspace W χ` is
essentially self-adjoint on `dom T ∩ signSubspace W χ`. -/
theorem isEssentiallySelfAdjoint_restrictTo_signSubspace {T : K →ₗ.[ℂ] K}
    (hT : T.IsEssentiallySelfAdjoint) (W : G →* (K →L[ℂ] K)) (χ : G →* ℤˣ)
    (hdom : ∀ g, ∀ x ∈ T.domain, W g x ∈ T.domain)
    (hcomm : ∀ g, ∀ x : T.domain, T ⟨W g x, hdom g x x.2⟩ = W g (T x))
    (hinv : ∀ x : T.domain, (x : K) ∈ signSubspace W χ → T x ∈ signSubspace W χ) :
    (restrictTo T (signSubspace W χ) hinv).IsEssentiallySelfAdjoint := by
  exact isEssentiallySelfAdjoint_restrictTo hT _ (signProjector W χ)
    (signProjector_mem W χ) (fun _ hm => signProjector_of_mem W χ hm)
    (signProjector_mem_domain W χ hdom) (signProjector_commute W χ hdom hcomm) hinv

/-- **Closure in a symmetry sector.** The closure of the part of `T` in the sector is the part
of `T.closure` in the sector. -/
theorem closure_restrictTo_signSubspace {T : K →ₗ.[ℂ] K}
    (hT : T.IsEssentiallySelfAdjoint) (W : G →* (K →L[ℂ] K)) (χ : G →* ℤˣ)
    (hdom : ∀ g, ∀ x ∈ T.domain, W g x ∈ T.domain)
    (hcomm : ∀ g, ∀ x : T.domain, T ⟨W g x, hdom g x x.2⟩ = W g (T x))
    (hinv : ∀ x : T.domain, (x : K) ∈ signSubspace W χ → T x ∈ signSubspace W χ)
    (hinv' : ∀ x : T.closure.domain, (x : K) ∈ signSubspace W χ →
      T.closure x ∈ signSubspace W χ) :
    (restrictTo T (signSubspace W χ) hinv).closure
      = restrictTo T.closure (signSubspace W χ) hinv' :=
  closure_restrictTo hT _ (signProjector W χ)
    (signProjector_mem W χ) (fun _ hm => signProjector_of_mem W χ hm)
    (signProjector_mem_domain W χ hdom) (signProjector_commute W χ hdom hcomm) hinv hinv'

omit [CompleteSpace K] [Fintype G] in
/-- The invariance hypothesis of the previous theorem follows from the commutation. -/
lemma signSubspace_invariant {T : K →ₗ.[ℂ] K} (W : G →* (K →L[ℂ] K)) (χ : G →* ℤˣ)
    (hdom : ∀ g, ∀ x ∈ T.domain, W g x ∈ T.domain)
    (hcomm : ∀ g, ∀ x : T.domain, T ⟨W g x, hdom g x x.2⟩ = W g (T x))
    (x : T.domain) (hx : (x : K) ∈ signSubspace W χ) : T x ∈ signSubspace W χ := by
  intro g
  rw [← hcomm g x]
  have : (⟨W g x, hdom g x x.2⟩ : T.domain) = ((χ g : ℤ) : ℂ) • x := Subtype.ext (hx g)
  rw [this, T.map_smul]

omit [CompleteSpace K] in
/-- **The sector is nonzero** as soon as some nonzero vector is orthogonal to all of its images
under the non-identity group elements: its sign-weighted average is then a nonzero element. -/
theorem signSubspace_ne_bot (W : G →* (K →L[ℂ] K)) (χ : G →* ℤˣ) {Ψ : K} (hΨ : Ψ ≠ 0)
    (horth : ∀ g, g ≠ 1 → inner ℂ (W g Ψ) Ψ = 0) : signSubspace W χ ≠ ⊥ := by
  classical
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hne : signProjector W χ Ψ ≠ 0 := by
    intro h0
    have h1 : inner ℂ (signProjector W χ Ψ) Ψ
        = (starRingEnd ℂ) ((Fintype.card G : ℂ))⁻¹ * inner ℂ Ψ Ψ := by
      rw [signProjector_apply, inner_smul_left, sum_inner (𝕜 := ℂ),
        Finset.sum_eq_single (1 : G)]
      · simp
      · intro g _ hg
        rw [inner_smul_left, horth g hg, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0, inner_zero_left] at h1
    have h2 : inner ℂ Ψ Ψ = 0 := by
      rcases mul_eq_zero.mp h1.symm with h | h
      · exact absurd ((map_eq_zero _).mp h) (inv_ne_zero hcard)
      · exact h
    exact hΨ (inner_self_eq_zero.mp h2)
  intro hbot
  have := signProjector_mem W χ Ψ
  rw [hbot, Submodule.mem_bot] at this
  exact hne this

end Twisted

end SKEFTHawking.DFT
