/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE of
https://github.com/hyllios/lean_dft; a copy is at docs/third-party/lean_dft-Apache-2.0.txt.
Authors: Miguel A. L. Marques

This file is `QM/Schrodinger/KatoRellich.lean` of lean_dft (commit 3f73d0f5) and remains under
that licence. lean_dft ships no NOTICE file.
Changes from the original: this header only.
-/
import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint

/-!
# The Kato–Rellich theorem

Let `A` be self-adjoint and `B` symmetric on a complex Hilbert space, with `D(A) ⊆ D(B)` and
`‖B x‖ ≤ a ‖A x‖ + b ‖x‖` on `D(A)` for some `0 ≤ a < 1`, `b ≥ 0`. Then `A + B` (with domain
`D(A)`) is self-adjoint.

## Proof

For `t ≠ 0` real and `x ∈ D(A)`, `‖(A + i t) x‖² = ‖A x‖² + t² ‖x‖²`. Hence the resolvent
`R = (A + i t)⁻¹` satisfies `‖A R y‖ ≤ ‖y‖` and `‖R y‖ ≤ ‖y‖ / |t|`, so `‖B R‖ ≤ a + b / |t|`.
After rescaling `A, B` by `μ⁻¹` this is `< 1` at `t = ±1`, so `1 + B R` is invertible and
`A + B + i t = (1 + B R)(A + i t)` is onto. Physlib's criterion
`IsSymmetric.isSelfAdjoint_of_range_eq_top` concludes.

## Main results

* `LinearPMap.norm_add_smul_I_sq`: `‖A x + (t i) x‖² = ‖A x‖² + t² ‖x‖²` for symmetric `A`.
* `LinearPMap.exists_add_add_smul_eq`: `A + B + c` is onto for `c = ±i` when `a + b < 1`.
* `LinearPMap.isSelfAdjoint_add_of_relBound`: **Kato–Rellich**.
* `LinearPMap.isEssentiallySelfAdjoint_add_of_relBound`: the same for essentially self-adjoint `A`;
  the closure of `A + B` has the domain of the closure of `A`. The proof shows that the graph
  norms of `A` and `A + B` are equivalent on `D(A)`, so both closures have the same domain, and
  applies the self-adjoint case to `Ā` and `B̃ = (A + B)‾ - Ā`.
* `LinearPMap.mem_graph_closure_iff`: the graph of the closure, by sequences.
-/

namespace LinearPMap

open Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : H →ₗ.[ℂ] H}

omit [CompleteSpace H] in
/-- For symmetric `A` and real `t`: `‖A x + (t i) x‖² = ‖A x‖² + t² ‖x‖²`. -/
lemma norm_add_smul_I_sq (hA : A.IsSymmetric) (t : ℝ) (x : A.domain) :
    ‖A x + ((t : ℂ) * I) • (x : H)‖ ^ 2 = ‖A x‖ ^ 2 + t ^ 2 * ‖(x : H)‖ ^ 2 := by
  have hre : (inner ℂ (A x) ((t * I : ℂ) • (x : H))).re = 0 := by
    have hreal : (starRingEnd ℂ) (inner ℂ (A x) (x : H)) = inner ℂ (A x) (x : H) := by
      rw [inner_conj_symm, hA x x]
    have him : (inner ℂ (A x) (x : H)).im = 0 := by
      have := congrArg Complex.im hreal
      simp only [Complex.conj_im] at this
      linarith
    rw [inner_smul_right, Complex.mul_re]
    simp [him]
  rw [@norm_add_sq ℂ, RCLike.re_to_complex, hre, norm_smul, mul_pow, norm_mul, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- `A + i t` is onto for self-adjoint `A` and `t ≠ 0`. -/
lemma IsSelfAdjoint.exists_add_smul_I_eq (hA : IsSelfAdjoint A) {t : ℝ} (ht : t ≠ 0) (φ : H) :
    ∃ x : A.domain, A x + ((t : ℂ) * I) • (x : H) = φ := by
  have hz : (-((t : ℂ) * I)).im ≠ 0 := by simpa using ht
  obtain ⟨y, hy⟩ := IsSelfAdjoint.sub_smul_surjective hA hz φ
  refine ⟨⟨y, (Submodule.mem_inf.mp y.2).1⟩, ?_⟩
  rw [← hy]
  simp [sub_apply, smul_apply, sub_eq_add_neg]

/-- **The key step of Kato–Rellich**: if `‖B x‖ ≤ a ‖A x‖ + b ‖x‖` on `D(A) ⊆ D(B)` with
`a + b / |t| < 1`, then `A + B + i t` is onto. -/
lemma exists_add_add_smul_I_eq (hA : IsSelfAdjoint A) (hdom : A.domain ≤ B.domain) {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ≠ 0) (hab : a + b / |t| < 1)
    (hbound : ∀ x : A.domain, ‖B ⟨x, hdom x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖) (φ : H) :
    ∃ x : A.domain, A x + B ⟨x, hdom x.2⟩ + ((t : ℂ) * I) • (x : H) = φ := by
  set c : ℂ := (t : ℂ) * I
  have hsym := LinearPMap.IsSelfAdjoint.isSymmetric hA
  have htpos : 0 < |t| := abs_pos.mpr ht
  -- `P = A + c` is a bijection `D(A) → H`.
  let P : A.domain →ₗ[ℂ] H := A.toFun + c • A.domain.subtype
  have hP : ∀ x, P x = A x + c • (x : H) := fun _ => rfl
  have hnorm : ∀ x, ‖A x‖ ≤ ‖P x‖ ∧ |t| * ‖(x : H)‖ ≤ ‖P x‖ := by
    intro x
    have h := norm_add_smul_I_sq hsym t x
    rw [← hP] at h
    constructor
    · have h2 : 0 ≤ t ^ 2 * ‖(x : H)‖ ^ 2 := by positivity
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    · refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
      rw [mul_pow, sq_abs]; nlinarith [sq_nonneg (‖A x‖)]
  have hinj : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h := (hnorm x).2
    rw [hx, norm_zero] at h
    have : ‖(x : H)‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (x : H)]) (norm_nonneg _)
    exact Subtype.ext (norm_eq_zero.mp this)
  have hsurj : Function.Surjective P := fun ψ => by
    obtain ⟨x, hx⟩ := IsSelfAdjoint.exists_add_smul_I_eq hA ht ψ
    exact ⟨x, hx⟩
  let E := LinearEquiv.ofBijective P ⟨hinj, hsurj⟩
  have hE : ∀ y, P (E.symm y) = y := fun y => E.apply_symm_apply y
  -- `L = B R` with `‖L‖ ≤ a + b / |t| < 1`.
  set q := a + b / |t|
  have hq : 0 ≤ q := by positivity
  let L0 : H →ₗ[ℂ] H := (B.toFun ∘ₗ Submodule.inclusion hdom) ∘ₗ E.symm.toLinearMap
  have hL0 : ∀ y, ‖L0 y‖ ≤ q * ‖y‖ := by
    intro y
    set x := E.symm y
    have h1 := (hnorm x).1
    have h2 := (hnorm x).2
    rw [hE] at h1 h2
    have h3 : ‖(x : H)‖ ≤ ‖y‖ / |t| := by rw [le_div_iff₀ htpos]; linarith
    calc ‖L0 y‖ = ‖B ⟨x, hdom x.2⟩‖ := rfl
      _ ≤ a * ‖A x‖ + b * ‖(x : H)‖ := hbound x
      _ ≤ a * ‖y‖ + b * (‖y‖ / |t|) := by gcongr
      _ = q * ‖y‖ := by simp only [q]; ring
  let L : H →L[ℂ] H := L0.mkContinuous q hL0
  have hLn : ‖-L‖ < 1 := by
    rw [norm_neg]; exact (LinearMap.mkContinuous_norm_le L0 hq hL0).trans_lt hab
  let u := Units.oneSub (-L) hLn
  set y := (↑u⁻¹ : H →L[ℂ] H) φ
  have hy : y + L y = φ := by
    have h := congrArg (fun T : H →L[ℂ] H => T φ) u.mul_inv
    simp only [u, Units.val_oneSub, sub_neg_eq_add, mul_apply_eq_comp, one_apply_eq_self] at h
    simpa [y] using h
  refine ⟨E.symm y, ?_⟩
  have h1 := hE y
  rw [hP] at h1
  have h2 : B ⟨E.symm y, hdom (E.symm y).2⟩ = L y := rfl
  rw [h2, add_right_comm, h1, hy]

/-- **Kato–Rellich**: if `A` is self-adjoint, `B` symmetric, `D(A) ⊆ D(B)` and
`‖B x‖ ≤ a ‖A x‖ + b ‖x‖` on `D(A)` with `0 ≤ a < 1` and `0 ≤ b`, then `A + B` is self-adjoint. -/
theorem isSelfAdjoint_add_of_relBound (hA : IsSelfAdjoint A) (hB : B.IsSymmetric)
    (hdom : A.domain ≤ B.domain) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hbound : ∀ x : A.domain, ‖B ⟨x, hdom x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖) :
    IsSelfAdjoint (A + B) := by
  set μ : ℝ := 2 * b / (1 - a) + 1
  have hμ : 0 < μ := by have : 0 < 1 - a := by linarith
                        positivity
  have hab : a + b / |μ| < 1 := by
    have h1 : 0 < 1 - a := by linarith
    have e : (1 - a) * μ = 2 * b + (1 - a) := by simp only [μ]; field_simp
    have : b / μ < 1 - a := by rw [div_lt_iff₀ hμ]; linarith
    rw [abs_of_pos hμ]; linarith
  have hdomAB : (A + B).domain = A.domain := inf_eq_left.mpr hdom
  set T : H →ₗ.[ℂ] H := μ⁻¹ • (A + B)
  have hTsym : T.IsSymmetric :=
    (LinearPMap.IsSymmetric.add (LinearPMap.IsSelfAdjoint.isSymmetric hA) hB).real_smul μ⁻¹
  have hTdense : T.HasDenseDomain := by
    have h := (LinearPMap.IsSelfAdjoint.isUnbounded hA).1
    unfold HasDenseDomain at h ⊢
    rwa [smul_domain, hdomAB]
  -- `T ± i` is onto.
  have hvec : ∀ sg : ℝ, sg = 1 ∨ sg = -1 → ∀ φ : H, ∃ x : A.domain,
      μ⁻¹ • (A x + B ⟨x, hdom x.2⟩) + ((sg : ℂ) * I) • (x : H) = φ := by
    intro sg hsg φ
    have hsgμ : |sg * μ| = μ := by rcases hsg with rfl | rfl <;> simp [abs_of_pos hμ]
    have hne : sg * μ ≠ 0 := by rw [← abs_ne_zero, hsgμ]; exact hμ.ne'
    obtain ⟨x, hx⟩ := exists_add_add_smul_I_eq hA hdom ha hb hne
      (by rw [hsgμ]; simpa [abs_of_pos hμ] using hab) hbound ((μ : ℂ) • φ)
    refine ⟨x, ?_⟩
    have hAB : A x + B ⟨x, hdom x.2⟩ = (μ : ℂ) • φ - ((sg * μ : ℝ) * I) • (x : H) := by
      rw [← hx]; abel
    have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    have e1 : ((μ⁻¹ : ℝ) : ℂ) * (μ : ℂ) = 1 := by push_cast; field_simp
    have e2 : ((μ⁻¹ : ℝ) : ℂ) * (((sg * μ : ℝ) : ℂ) * I) = (sg : ℂ) * I := by
      push_cast; field_simp
    rw [hAB, ← Complex.coe_smul, smul_sub, smul_smul, smul_smul, e1, e2, one_smul, sub_add_cancel]
  have hmem : ∀ (c : ℂ) (x : A.domain), (x : H) ∈ (T + c • 1).domain := fun c x =>
    ⟨by rw [smul_domain, hdomAB]; exact x.2, by simp⟩
  have hmem' : ∀ (c : ℂ) (x : A.domain), (x : H) ∈ (T - c • 1).domain := fun c x =>
    ⟨by rw [smul_domain, hdomAB]; exact x.2, by simp⟩
  have hT : IsSelfAdjoint T := by
    refine hTsym.isSelfAdjoint_of_range_eq_top hTdense ?_ ?_
    · refine LinearMap.range_eq_top.mpr fun φ => ?_
      obtain ⟨x, hx⟩ := hvec 1 (Or.inl rfl) φ
      refine ⟨⟨x, hmem I x⟩, ?_⟩
      rw [← hx]
      simp only [Complex.ofReal_one, one_mul]
      rfl
    · refine LinearMap.range_eq_top.mpr fun φ => ?_
      obtain ⟨x, hx⟩ := hvec (-1) (Or.inr rfl) φ
      refine ⟨⟨x, hmem' I x⟩, ?_⟩
      rw [← hx]
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, neg_smul, ← sub_eq_add_neg]
      rfl
  have hAB : A + B = μ • T := by
    simp only [T, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
  rw [hAB]
  exact LinearPMap.IsSelfAdjoint.real_smul hT hμ.ne'

/-! ### Closures and relative bounds -/

section Closure

open Filter Topology

omit [CompleteSpace H] in
/-- The graph of the closure, by sequences. -/
lemma mem_graph_closure_iff {f : H →ₗ.[ℂ] H} (hf : f.IsClosable) {x y : H} :
    (x, y) ∈ f.closure.graph ↔ ∃ u : ℕ → f.domain,
      Tendsto (fun n => (u n : H)) atTop (𝓝 x) ∧ Tendsto (fun n => f (u n)) atTop (𝓝 y) := by
  rw [← hf.graph_closure_eq_closure_graph, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨p, hp, hlim⟩
    choose u hu1 hu2 using fun n => (mem_graph_iff f).mp (hp n)
    refine ⟨u, ?_, ?_⟩
    · have := (continuous_fst.tendsto _).comp hlim
      simp only [Function.comp_def] at this
      simpa [hu1] using this
    · have := (continuous_snd.tendsto _).comp hlim
      simp only [Function.comp_def] at this
      simpa [hu2] using this
  · rintro ⟨u, h1, h2⟩
    exact ⟨fun n => ((u n : H), f (u n)), fun n => (mem_graph_iff f).mpr ⟨u n, rfl, rfl⟩,
      h1.prodMk_nhds h2⟩

omit [CompleteSpace H] in
/-- A point of the graph of the closure gives the value of the closure. -/
lemma closure_apply_of_mem_graph {f : H →ₗ.[ℂ] H} {x y : H} (h : (x, y) ∈ f.closure.graph) :
    ∃ hx : x ∈ f.closure.domain, f.closure ⟨x, hx⟩ = y := by
  obtain ⟨z, hz1, hz2⟩ := (mem_graph_iff _).mp h
  have hz1' : (z : H) = x := hz1
  have hz2' : f.closure z = y := hz2
  exact ⟨hz1' ▸ z.2, by rw [← hz2']; congr 1; exact Subtype.ext hz1'.symm⟩

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- If `‖u_n - u_m‖ ≤ α ‖v_n - v_m‖ + β ‖w_n - w_m‖` and `v`, `w` are Cauchy, so is `u`. -/
lemma cauchySeq_of_le {u v w : ℕ → H} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : ∀ n m, ‖u n - u m‖ ≤ α * ‖v n - v m‖ + β * ‖w n - w m‖)
    (hv : CauchySeq v) (hw : CauchySeq w) : CauchySeq u := by
  rw [Metric.cauchySeq_iff] at hv hw ⊢
  intro ε hε
  have hδ : 0 < ε / (2 * (α + β + 1)) := by positivity
  obtain ⟨N1, hN1⟩ := hv _ hδ
  obtain ⟨N2, hN2⟩ := hw _ hδ
  refine ⟨max N1 N2, fun m hm n hn => ?_⟩
  have h1 := hN1 m (le_of_max_le_left hm) n (le_of_max_le_left hn)
  have h2 := hN2 m (le_of_max_le_right hm) n (le_of_max_le_right hn)
  rw [dist_eq_norm] at h1 h2 ⊢
  calc ‖u m - u n‖ ≤ α * ‖v m - v n‖ + β * ‖w m - w n‖ := h m n
    _ ≤ α * (ε / (2 * (α + β + 1))) + β * (ε / (2 * (α + β + 1))) := by gcongr
    _ = (α + β) / (α + β + 1) * (ε / 2) := by field_simp
    _ < ε := by
        have : (α + β) / (α + β + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith

end Closure

section Essential

open Filter Topology

variable (hdom : A.domain ≤ B.domain) {a b : ℝ}
  (hbound : ∀ x : A.domain, ‖B ⟨x, hdom x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖)

/-- `D(A)` inside `D(A + B)`. -/
def inclAdd (x : A.domain) : (A + B).domain := ⟨x, ⟨x.2, hdom x.2⟩⟩

omit [CompleteSpace H] in
lemma add_inclAdd (x : A.domain) :
    (A + B) (inclAdd hdom x) = A x + B ⟨x, hdom x.2⟩ := by
  rw [add_apply]; rfl

omit [CompleteSpace H] in
lemma inclAdd_sub (x y : A.domain) : inclAdd hdom (x - y) = inclAdd hdom x - inclAdd hdom y := rfl

include hbound in
omit [CompleteSpace H] in
lemma norm_add_le_of_relBound (x : A.domain) :
    ‖(A + B) (inclAdd hdom x)‖ ≤ (1 + a) * ‖A x‖ + b * ‖(x : H)‖ := by
  rw [add_inclAdd]
  have := hbound x
  calc ‖A x + B ⟨x, hdom x.2⟩‖ ≤ ‖A x‖ + ‖B ⟨x, hdom x.2⟩‖ := norm_add_le _ _
    _ ≤ _ := by linarith

include hbound in
omit [CompleteSpace H] in
lemma norm_le_of_relBound (x : A.domain) :
    (1 - a) * ‖A x‖ ≤ ‖(A + B) (inclAdd hdom x)‖ + b * ‖(x : H)‖ := by
  rw [add_inclAdd]
  have := hbound x
  have h2 : ‖A x‖ ≤ ‖A x + B ⟨x, hdom x.2⟩‖ + ‖B ⟨x, hdom x.2⟩‖ := by
    calc ‖A x‖ = ‖(A x + B ⟨x, hdom x.2⟩) - B ⟨x, hdom x.2⟩‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  linarith

include hbound in
/-- If `u_n → x` in `D(A)` and `A u_n` converges, then `(A + B) u_n` converges. -/
lemma tendsto_add_of_relBound (ha : 0 ≤ a) (hb : 0 ≤ b) (u : ℕ → A.domain) {x z : H}
    (hu : Tendsto (fun n => (u n : H)) atTop (𝓝 x)) (hAu : Tendsto (fun n => A (u n)) atTop (𝓝 z)) :
    ∃ y, Tendsto (fun n => (A + B) (inclAdd hdom (u n))) atTop (𝓝 y) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le (α := 1 + a) (β := b) (by linarith) hb
    (fun n m => ?_) hAu.cauchySeq hu.cauchySeq)
  rw [← LinearPMap.map_sub A, ← LinearPMap.map_sub (A + B), ← inclAdd_sub, ← Submodule.coe_sub]
  exact norm_add_le_of_relBound hdom hbound (u n - u m)

include hbound in
/-- If `u_n → x` in `D(A)` and `(A + B) u_n` converges, then `A u_n` converges (`a < 1`). -/
lemma tendsto_of_add_of_relBound (ha1 : a < 1) (hb : 0 ≤ b) (u : ℕ → A.domain) {x z : H}
    (hu : Tendsto (fun n => (u n : H)) atTop (𝓝 x))
    (hAu : Tendsto (fun n => (A + B) (inclAdd hdom (u n))) atTop (𝓝 z)) :
    ∃ y, Tendsto (fun n => A (u n)) atTop (𝓝 y) := by
  have h1a : 0 < 1 - a := by linarith
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le (α := (1 - a)⁻¹) (β := b / (1 - a))
    (by positivity) (by positivity) (fun n m => ?_) hAu.cauchySeq hu.cauchySeq)
  rw [← LinearPMap.map_sub A, ← LinearPMap.map_sub (A + B), ← inclAdd_sub]
  have := norm_le_of_relBound hdom hbound (u n - u m)
  rw [Submodule.coe_sub] at this
  have e : (1 - a)⁻¹ * ‖(A + B) (inclAdd hdom (u n - u m))‖ + b / (1 - a) * ‖(u n : H) - u m‖ =
      (‖(A + B) (inclAdd hdom (u n - u m))‖ + b * ‖(u n : H) - u m‖) / (1 - a) := by
    field_simp
  rw [e, le_div_iff₀ h1a]
  linarith

include hbound in
/-- **Kato–Rellich for essentially self-adjoint operators**: if `A` is essentially self-adjoint, `B`
symmetric, `D(A) ⊆ D(B)` and `‖B x‖ ≤ a ‖A x‖ + b ‖x‖` on `D(A)` with `0 ≤ a < 1`, `0 ≤ b`, then
`A + B` is essentially self-adjoint and its closure has the domain of the closure of `A`. -/
theorem isEssentiallySelfAdjoint_add_of_relBound (hA : A.IsEssentiallySelfAdjoint)
    (hB : B.IsSymmetric) (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) :
    (A + B).IsEssentiallySelfAdjoint ∧ (A + B).closure.domain = A.closure.domain := by
  have hdomAB : (A + B).domain = A.domain := inf_eq_left.mpr hdom
  have hAsym := hA.isSymmetric
  have hABsym : (A + B).IsSymmetric := hAsym.add hB
  have hABdense : (A + B).HasDenseDomain := by
    have h := hA.hasDenseDomain
    unfold HasDenseDomain at h ⊢; rwa [hdomAB]
  have hABcl : (A + B).IsClosable := (hABsym.isUnbounded_iff_hasDenseDomain.mpr hABdense).2
  have hAcl : A.IsClosable := hA.isClosable
  have hAbar : IsSelfAdjoint A.closure := hA
  -- sequences in `D(A + B)` are sequences in `D(A)`
  let back : (A + B).domain → A.domain := fun x => ⟨x, by rw [← hdomAB]; exact x.2⟩
  have hback : ∀ x, inclAdd hdom (back x) = x := fun x => rfl
  -- The domains agree.
  have hdomC : (A + B).closure.domain = A.closure.domain := by
    ext x
    constructor
    · intro hx
      obtain ⟨u', h1, h2⟩ := (mem_graph_closure_iff hABcl).mp
        ((mem_graph_iff _).mpr ⟨⟨x, hx⟩, rfl, rfl⟩ : (x, (A + B).closure ⟨x, hx⟩) ∈ _)
      obtain ⟨z, hz⟩ := tendsto_of_add_of_relBound hdom hbound ha1 hb (fun n => back (u' n)) h1
        (by simpa only [hback] using h2)
      exact (closure_apply_of_mem_graph ((mem_graph_closure_iff hAcl).mpr ⟨_, h1, hz⟩)).1
    · intro hx
      obtain ⟨u, h1, h2⟩ := (mem_graph_closure_iff hAcl).mp
        ((mem_graph_iff _).mpr ⟨⟨x, hx⟩, rfl, rfl⟩ : (x, A.closure ⟨x, hx⟩) ∈ _)
      obtain ⟨z, hz⟩ := tendsto_add_of_relBound hdom hbound ha hb u h1 h2
      exact (closure_apply_of_mem_graph ((mem_graph_closure_iff hABcl).mpr
        ⟨fun n => inclAdd hdom (u n), h1, hz⟩)).1
  refine ⟨?_, hdomC⟩
  -- `B̃ = C - Ā` on `D(Ā)`.
  set C := (A + B).closure
  set Bt := C - A.closure
  have hBtsym : Bt.IsSymmetric :=
    (hABsym.closure hABdense).sub (LinearPMap.IsSelfAdjoint.isSymmetric hAbar)
  have hdom' : A.closure.domain ≤ Bt.domain := by
    intro x hx; exact ⟨hdomC ▸ hx, hx⟩
  have hbound' : ∀ x : A.closure.domain, ‖Bt ⟨x, hdom' x.2⟩‖ ≤
      a * ‖A.closure x‖ + b * ‖(x : H)‖ := by
    intro x
    obtain ⟨u, h1, h2⟩ := (mem_graph_closure_iff hAcl).mp
      ((mem_graph_iff _).mpr ⟨x, rfl, rfl⟩ : ((x : H), A.closure x) ∈ _)
    obtain ⟨y, hy⟩ := tendsto_add_of_relBound hdom hbound ha hb u h1 h2
    obtain ⟨hyC, hCy⟩ := closure_apply_of_mem_graph ((mem_graph_closure_iff hABcl).mpr
      ⟨fun n => inclAdd hdom (u n), h1, hy⟩)
    have hBt : Bt ⟨x, hdom' x.2⟩ = y - A.closure x := by
      rw [sub_apply, ← hCy]
    have hBu : Tendsto (fun n => B ⟨u n, hdom (u n).2⟩) atTop (𝓝 (y - A.closure x)) := by
      have := hy.sub h2
      simpa only [add_inclAdd, add_sub_cancel_left] using this
    rw [hBt]
    exact le_of_tendsto_of_tendsto' hBu.norm
      (((h2.norm).const_mul a).add ((h1.norm).const_mul b)) fun n => hbound (u n)
  have hsa := isSelfAdjoint_add_of_relBound hAbar hBtsym hdom' ha ha1 hb hbound'
  have heq : A.closure + Bt = C := by
    refine LinearPMap.ext ?_ fun x hf hg => ?_
    · change A.closure.domain ⊓ (C.domain ⊓ A.closure.domain) = C.domain
      rw [hdomC]; simp
    · rw [add_apply, sub_apply]
      have e2 : C ⟨x, hf.2.1⟩ = C ⟨x, hg⟩ := rfl
      rw [e2, add_sub_cancel]
  rw [isEssentiallySelfAdjoint_def]
  change IsSelfAdjoint C
  rw [← heq]
  exact hsa

end Essential

end LinearPMap
