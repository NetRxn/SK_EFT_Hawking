import SKEFTHawking.SpinZ4Homotopy

/-!
# Exactness and degrees for the resolution of the Spin-`ℤ₄` module

Consequences of the homotopy identity of `SpinZ4Homotopy`.

* `homotopy`: `d (h x) + h (d x) + σ (ε x) = x` on the whole resolution; `eps_sec`: `ε ∘ σ = 1`.
* `d_comp_d`, `epsT_d`: `d² = 0` and `ε ∘ d = 0`.
* `exact_succ`, `exact_zero`: exactness in every homological degree.
* `d_mem_Hdeg`: the differential preserves the internal degree; `epsGen_homogeneous`: so does the
  augmentation on generators.
-/

namespace SKEFTHawking.A1.SpinZ4

open SKEFTHawking.A1 Finsupp
open SKEFTHawking.A1.Periodic (E coordA coordA_E span_E_top)
open Typ

set_option linter.unusedSimpArgs false

/-- An additive property that holds on the `F₂`-basis `E i · g` holds everywhere. -/
theorem basis_induction {Q : Pt → Prop} (h0 : Q 0) (hadd : ∀ x y, Q x → Q y → Q (x + y))
    (hE : ∀ g i, Q (single g (E i))) (x : Pt) : Q x := by
  induction x using Finsupp.induction_linear with
  | zero => exact h0
  | add x y hx hy => exact hadd x y hx hy
  | single g b =>
    have hb : b ∈ Submodule.span F2 (Set.range E) := by rw [span_E_top]; trivial
    induction hb using Submodule.span_induction with
    | mem b hb => obtain ⟨i, rfl⟩ := hb; exact hE g i
    | zero => rw [single_zero]; exact h0
    | add b c _ _ hb hc => rw [single_add]; exact hadd _ _ hb hc
    | smul c b _ hb =>
      have hc : c = 0 ∨ c = 1 := by revert c; decide
      rcases hc with rfl | rfl
      · rw [zero_smul, single_zero]; exact h0
      · rw [one_smul]; exact hb

/-- **The contracting homotopy.** `d ∘ h + h ∘ d + σ ∘ ε = 1` on the whole resolution. -/
theorem homotopy (x : Pt) : d (h x) + h (d x) + sec (epsT x) = x := by
  refine basis_induction (Q := fun x => d (h x) + h (d x) + sec (epsT x) = x) (by simp)
    (fun x y hx hy => ?_) homotopy_E x
  have e : d (h (x + y)) + h (d (x + y)) + sec (epsT (x + y))
      = (d (h x) + h (d x) + sec (epsT x)) + (d (h y) + h (d y) + sec (epsT y)) := by
    simp only [map_add]; abel
  rw [e, hx, hy]

/-! ## `d² = 0` and the augmentation -/

macro "z4_gen_case" : tactic => `(tactic|
  ((simp [d_single, dGen, corr, epsT_single, epsGen, E_smul_u0, E_smul_u1, E_smul_u5, smul_add,
      Finsupp.smul_single, single_add, Nat.add_assoc]) <;>
   (simp only [add_assoc_Pt, add_left_comm_Pt, add_comm_Pt, add_self_Pt, add_self_left_Pt,
      add_zero, zero_add])))

theorem d_dGen (g : Gen) : d (dGen g) = 0 := by
  obtain ⟨k, t⟩ := g
  rcases k with _ | k <;> cases t with
  | a n => rcases n with _ | _ | n <;> z4_gen_case
  | c n => rcases n with _ | _ | n <;> z4_gen_case
  | _ => z4_gen_case

/-- **`d² = 0`.** -/
theorem d_comp_d : d ∘ₗ d = 0 := by
  apply Finsupp.lhom_ext'
  intro g
  apply LinearMap.ext_ring
  simp [d_single, d_dGen]

theorem d_d (x : Pt) : d (d x) = 0 := LinearMap.congr_fun d_comp_d x

theorem u_add_self (m : Mtw) : m + m = 0 := by
  funext r; exact CharTwo.add_self_eq_zero (R := F2) (m r)

theorem epsT_dGen (g : Gen) : epsT (dGen g) = 0 := by
  obtain ⟨k, t⟩ := g
  rcases k with _ | k <;> cases t with
  | a n =>
    rcases n with _ | _ | n <;>
      simp [dGen, corr, epsT_single, epsGen, E_smul_u0, E_smul_u1, E_smul_u5, u_add_self]
  | c n =>
    rcases n with _ | _ | n <;>
      simp [dGen, corr, epsT_single, epsGen, E_smul_u0, E_smul_u1, E_smul_u5, u_add_self]
  | _ => simp [dGen, corr, epsT_single, epsGen, E_smul_u0, E_smul_u1, E_smul_u5, u_add_self]

/-- **The augmentation vanishes on boundaries.** -/
theorem epsT_d (x : Pt) : epsT (d x) = 0 := by
  have e : epsT ∘ₗ d = 0 := by
    apply Finsupp.lhom_ext'
    intro g
    apply LinearMap.ext_ring
    simp [d_single, epsT_dGen]
  exact LinearMap.congr_fun e x

theorem epsT_F2_smul (c : F2) (x : Pt) : epsT (c • x) = c • epsT x := by
  have hc : c = 0 ∨ c = 1 := by revert c; decide
  rcases hc with rfl | rfl
  · rw [zero_smul, zero_smul, map_zero]
  · rw [one_smul, one_smul]

theorem epsT_secGen (i : Fin 7) : epsT (secGen i) = u i := by
  fin_cases i <;> simp [secGen, epsT_single, epsGen, E_smul_u0, E_smul_u1, E_smul_u5]

/-- **`sec` is a section of the augmentation.** -/
theorem eps_sec (m : Mtw) : epsT (sec m) = m := by
  rw [sec_apply, map_sum]
  simp only [epsT_F2_smul, epsT_secGen]
  funext r
  refine (Finset.sum_apply (M := fun _ : Fin 7 => F2) r _ _).trans ?_
  have key : ∀ m : Fin 7 → F2, ∑ i, m i * (Pi.single i 1 : Fin 7 → F2) r = m r := by
    intro m; simp [Pi.single_apply]
  exact key m

/-! ## Homological degree -/

/-- The homological degree of a generator. -/
def sdeg : Gen → ℕ
  | (k, a n) => 4 * k + n
  | (k, c n) => 4 * k + n + 2
  | (k, p0) => 4 * k
  | (k, p1) => 4 * k + 1
  | (k, q0) => 4 * k
  | (k, q1) => 4 * k + 1
  | (k, q2) => 4 * k + 2
  | (k, q3) => 4 * k + 3
  | (k, r1) => 4 * k + 1
  | (k, r2) => 4 * k + 2
  | (k, r3) => 4 * k + 3

/-- The free module `P s` on the generators of homological degree `s`, as a submodule of the
total module. -/
noncomputable def Pdeg (s : ℕ) : Submodule A1op Pt :=
  Finsupp.supported A1op A1op {g | sdeg g = s}

theorem single_mem_Pdeg {g : Gen} {s : ℕ} (hg : sdeg g = s) (x : A1op) :
    single g x ∈ Pdeg s :=
  Finsupp.single_mem_supported A1op x hg

theorem F2_smul_mem_Pdeg {s : ℕ} (c : F2) {x : Pt} (hx : x ∈ Pdeg s) : c • x ∈ Pdeg s := by
  have hc : c = 0 ∨ c = 1 := by revert c; decide
  rcases hc with rfl | rfl
  · rw [zero_smul]; exact zero_mem _
  · rw [one_smul]; exact hx

/-- Membership of an explicit sum of generators in a degree piece. -/
macro "z4_deg_mem" : tactic => `(tactic|
  (repeat' first
    | exact zero_mem _
    | apply add_mem
    | (apply single_mem_Pdeg; simp only [sdeg, Nat.zero_eq] at * <;> omega)))

theorem dGen_mem (g : Gen) (s : ℕ) (hg : sdeg g = s + 1) : dGen g ∈ Pdeg s := by
  obtain ⟨k, t⟩ := g
  obtain rfl | ⟨k, rfl⟩ : k = 0 ∨ ∃ j, k = j + 1 := by cases k <;> simp
  all_goals cases t with
  | a n => rcases n with _ | n <;> simp only [dGen, corr] <;> z4_deg_mem
  | c n => rcases n with _ | n <;> simp only [dGen] <;> z4_deg_mem
  | _ => simp only [dGen]; z4_deg_mem

/-- `d` lowers the homological degree by one. -/
theorem d_mem_Pdeg {s : ℕ} {x : Pt} (hx : x ∈ Pdeg (s + 1)) : d x ∈ Pdeg s := by
  rw [d, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (dGen_mem g s ?_)
  exact (Finsupp.mem_supported A1op x).1 hx hg

theorem H_mem (g : Gen) (i : Idx) : H g i ∈ Pdeg (sdeg g + 1) := by
  obtain ⟨k, t⟩ := g
  cases t with
  | a n => rcases n with _ | n <;> fin_cases i <;> simp [H] <;> z4_deg_mem
  | c n => rcases n with _ | n <;> fin_cases i <;> simp [H] <;> z4_deg_mem
  | _ => fin_cases i <;> simp [H] <;> z4_deg_mem

/-- `h` raises the homological degree by one. -/
theorem h_mem_Pdeg {s : ℕ} {x : Pt} (hx : x ∈ Pdeg s) : h x ∈ Pdeg (s + 1) := by
  rw [h, Finsupp.lsum_apply]
  refine Submodule.sum_mem _ fun g hg => ?_
  have hs : sdeg g = s := (Finsupp.mem_supported A1op x).1 hx hg
  subst hs
  simp only [hGen, LinearMap.sum_apply, LinearMap.smulRight_apply]
  exact Submodule.sum_mem _ fun i _ => F2_smul_mem_Pdeg _ (H_mem g i)

theorem epsGen_eq_zero (g : Gen) (hg : sdeg g ≠ 0) : epsGen g = 0 := by
  obtain ⟨k, t⟩ := g
  rcases k with _ | k <;> cases t with
  | a n => rcases n with _ | n <;> simp_all [epsGen, sdeg]
  | _ => simp_all [epsGen, sdeg]

theorem epsT_eq_zero_of_mem_Pdeg {s : ℕ} {x : Pt} (hx : x ∈ Pdeg (s + 1)) : epsT x = 0 := by
  rw [epsT, Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun g hg => ?_
  have hs : sdeg g = s + 1 := (Finsupp.mem_supported A1op x).1 hx hg
  change x g • epsGen g = 0
  rw [epsGen_eq_zero g (by omega), smul_zero]

theorem dGen_eq_zero (g : Gen) (hg : sdeg g = 0) : dGen g = 0 := by
  obtain ⟨k, t⟩ := g
  rcases k with _ | k <;> cases t with
  | a n => rcases n with _ | n <;> simp_all [dGen, sdeg]
  | _ => simp_all [dGen, sdeg]

/-! ## Exactness in every degree -/

/-- **Exactness in every positive degree.** A cycle of degree `s + 1` is the boundary of an
element of degree `s + 2`, for every `s`. -/
theorem exact_succ (s : ℕ) (x : Pt) (hx : x ∈ Pdeg (s + 1)) (hd : d x = 0) :
    ∃ y ∈ Pdeg (s + 2), d y = x := by
  refine ⟨h x, h_mem_Pdeg hx, ?_⟩
  have key := homotopy x
  rwa [hd, map_zero, add_zero, epsT_eq_zero_of_mem_Pdeg hx, map_zero, add_zero] at key

/-- **Exactness at degree zero.** An element of degree `0` in the kernel of the augmentation is
a boundary. -/
theorem exact_zero (x : Pt) (hx : x ∈ Pdeg 0) (hε : epsT x = 0) :
    ∃ y ∈ Pdeg 1, d y = x := by
  refine ⟨h x, h_mem_Pdeg hx, ?_⟩
  have hd : d x = 0 := by
    rw [d, Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun g hg => ?_
    change x g • dGen g = 0
    rw [dGen_eq_zero g ((Finsupp.mem_supported A1op x).1 hx hg), smul_zero]
  have key := homotopy x
  rwa [hd, map_zero, add_zero, hε, map_zero, add_zero] at key

/-! ## Internal degree -/

/-- The internal degree of a generator. -/
def tdeg : Gen → ℕ
  | (k, a n) => 12 * k + n
  | (k, c n) => 12 * k + n + 6
  | (k, p0) => 12 * k + 1
  | (k, p1) => 12 * k + 2
  | (k, q0) => 12 * k + 5
  | (k, q1) => 12 * k + 6
  | (k, q2) => 12 * k + 7
  | (k, q3) => 12 * k + 8
  | (k, r1) => 12 * k + 7
  | (k, r2) => 12 * k + 9
  | (k, r3) => 12 * k + 12

/-- The degree of a Milnor basis element: `1, Sq¹, Sq², Sq³, Q₁, …` in degrees
`0, 1, 2, 3, 3, 4, 5, 6`. -/
def ideg : Idx → ℕ := ![0, 1, 2, 3, 3, 4, 5, 6]

/-- The part of the total module of internal degree `t`. -/
noncomputable def Hdeg (t : ℕ) : Submodule F2 Pt :=
  Submodule.span F2 {x | ∃ g i, tdeg g + ideg i = t ∧ x = single g (E i)}

theorem single_mem_Hdeg {g : Gen} {i : Idx} {t : ℕ} (hg : tdeg g + ideg i = t) :
    single g (E i) ∈ Hdeg t := Submodule.subset_span ⟨g, i, hg, rfl⟩

/-- Membership of an explicit sum of basis elements in an internal degree. -/
macro "z4_int_mem" : tactic => `(tactic|
  (repeat' first
    | exact zero_mem _
    | apply add_mem
    | (apply single_mem_Hdeg; simp [tdeg, ideg] <;> omega)))

/-- The differential of a generator is homogeneous of the internal degree of that generator. -/
theorem dGen_homogeneous (g : Gen) : dGen g ∈ Hdeg (tdeg g) := by
  obtain ⟨k, t⟩ := g
  rcases k with _ | k <;> cases t with
  | a n => rcases n with _ | n <;> simp only [dGen, corr] <;> z4_int_mem
  | c n => rcases n with _ | n <;> simp only [dGen] <;> z4_int_mem
  | _ => simp only [dGen]; z4_int_mem

theorem E_mul_homogeneous (g : Gen) (i j : Idx) :
    single g (E i * E j) ∈ Hdeg (tdeg g + ideg j + ideg i) := by
  fin_cases i <;> fin_cases j <;> simp [single_add] <;>
    (repeat' first
      | apply add_mem
      | (apply single_mem_Hdeg; simp [ideg]))

theorem E_smul_mem_Hdeg (i : Idx) {t : ℕ} {x : Pt} (hx : x ∈ Hdeg t) :
    E i • x ∈ Hdeg (t + ideg i) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, j, rfl, rfl⟩ := hx
    rw [Finsupp.smul_single]
    exact E_mul_homogeneous g i j
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx

/-- **The differential preserves the internal degree.** -/
theorem d_mem_Hdeg {t : ℕ} {x : Pt} (hx : x ∈ Hdeg t) : d x ∈ Hdeg t := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, j, rfl, rfl⟩ := hx
    rw [d_single]
    exact E_smul_mem_Hdeg j (dGen_homogeneous g)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl
    · rw [zero_smul, map_zero]; exact zero_mem _
    · rw [one_smul]; exact hx

/-- The augmentation sends a generator of homological degree `0` to the basis element of `Mtw` of
its internal degree. -/
theorem epsGen_homogeneous (g : Gen) (hg : sdeg g = 0) :
    ∃ i : Fin 7, i.val = tdeg g ∧ epsGen g = u i := by
  obtain ⟨k, t⟩ := g
  have hk : k = 0 := by cases t <;> simp only [sdeg] at hg <;> omega
  subst hk
  cases t with
  | a n =>
    have hn : n = 0 := by simp only [sdeg] at hg; omega
    subst hn; exact ⟨0, rfl, rfl⟩
  | p0 => exact ⟨1, rfl, rfl⟩
  | q0 => exact ⟨5, rfl, rfl⟩
  | _ => simp [sdeg] at hg

end SKEFTHawking.A1.SpinZ4
