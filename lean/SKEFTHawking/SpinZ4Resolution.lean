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
open Gen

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
  ((simp [d_single, dGen, epsT_single, epsGen, E_smul_u_zero, E_smul_u_one, smul_add,
      Finsupp.smul_single, single_add, Nat.add_assoc]) <;>
   (simp only [add_assoc_Pt, add_left_comm_Pt, add_comm_Pt, add_self_Pt, add_self_left_Pt,
      add_zero, zero_add])))

theorem d_dGen (g : Gen) : d (dGen g) = 0 := by
  cases g with
  | tw l n => rcases l with _ | _ | l <;> rcases n with _ | _ | n <;> z4_gen_case
  | ev l n => rcases l with _ | _ | l <;> rcases n with _ | _ | n <;> z4_gen_case
  | od l n => rcases l with _ | _ | l <;> rcases n with _ | _ | n <;> z4_gen_case

/-- **`d² = 0`.** -/
theorem d_comp_d : d ∘ₗ d = 0 := by
  apply Finsupp.lhom_ext'
  intro g
  apply LinearMap.ext_ring
  simp [d_single, d_dGen]

theorem d_d (x : Pt) : d (d x) = 0 := LinearMap.congr_fun d_comp_d x

theorem u_add_self (m : Mtw) : m + m = 0 := by
  rw [← two_smul F2 m, show (2 : F2) = 0 from rfl, zero_smul]

theorem epsT_dGen (g : Gen) : epsT (dGen g) = 0 := by
  cases g with
  | tw l n => rcases l with _ | _ | l <;> rcases n with _ | _ | n <;> simp [dGen, epsT_single, epsGen, E_smul_u_zero, E_smul_u_one,
      u_add_self, show E 1 • u 1 = u 2 from E_smul_u_one 0 1, show E 6 • u 1 = u 6 from E_smul_u_one 0 6]
  | ev l n => rcases l with _ | _ | l <;> rcases n with _ | _ | n <;> simp [dGen, epsT_single, epsGen, E_smul_u_zero, E_smul_u_one,
      u_add_self, show E 1 • u 1 = u 2 from E_smul_u_one 0 1, show E 6 • u 1 = u 6 from E_smul_u_one 0 6]
  | od l n =>
    rcases l with _ | l <;> rcases n with _ | n
    rotate_left
    · have h1 : E 1 • u (4 * (n + 1) + 1) = u (4 * n + 6) := E_smul_u_one (n + 1) 1
      have h2 : E 6 • u (4 * n + 1) = u (4 * n + 6) := E_smul_u_one n 6
      simp only [dGen, map_add, epsT_single, epsGen]
      rw [h1, h2, u_add_self]
    all_goals simp [dGen, epsT_single, epsGen, E_smul_u_zero, E_smul_u_one,
      u_add_self, show E 1 • u 1 = u 2 from E_smul_u_one 0 1, show E 6 • u 1 = u 6 from E_smul_u_one 0 6]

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

theorem epsT_secGen (m : ℕ) : epsT (secGen m) = u m := by
  rcases m with _ | m
  · rw [secGen_0, epsT_single]; exact E_smul_u_zero 0
  · obtain ⟨n, r, rfl⟩ := four_cases m
    rw [secGen_succ, epsT_single]
    fin_cases r
    · exact E_smul_u_one n 0
    · exact E_smul_u_one n 1
    · exact E_smul_u_one n 2
    · exact E_smul_u_one n 4

/-- **`sec` is a section of the augmentation.** -/
theorem eps_sec (m : Mtw) : epsT (sec m) = m := by
  induction m using Finsupp.induction_linear with
  | zero => exact (congrArg epsT (map_zero sec)).trans (map_zero epsT)
  | add x y hx hy =>
    exact (congrArg epsT (map_add sec (x : Mtw) y)).trans
      ((map_add epsT _ _).trans (congrArg₂ (fun p q : Mtw => p + q) hx hy))
  | single i c =>
    have hc : (single i c : ℕ →₀ F2) = c • u i := (Finsupp.smul_single_one i c).symm
    rw [hc]
    refine (congrArg epsT (map_smul sec c (u i))).trans ?_
    rw [epsT_F2_smul, sec_u, epsT_secGen]

/-! ## Homological degree -/

/-- The homological degree of a generator. -/
def sdeg : Gen → ℕ
  | tw l n => 2 * l + n
  | ev l _ => 2 * l
  | od l _ => 2 * l + 1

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
    | (apply single_mem_Pdeg; simp only [sdeg] at * <;> omega)))

theorem dGen_mem (g : Gen) (s : ℕ) (hg : sdeg g = s + 1) : dGen g ∈ Pdeg s := by
  cases g with
  | tw l n => rcases l with _ | l <;> rcases n with _ | n <;> simp only [dGen] <;> z4_deg_mem
  | ev l n => rcases l with _ | l <;> rcases n with _ | n <;> simp only [dGen] <;> z4_deg_mem
  | od l n => rcases l with _ | l <;> rcases n with _ | n <;> simp only [dGen] <;> z4_deg_mem

/-- `d` lowers the homological degree by one. -/
theorem d_mem_Pdeg {s : ℕ} {x : Pt} (hx : x ∈ Pdeg (s + 1)) : d x ∈ Pdeg s := by
  rw [d, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (dGen_mem g s ?_)
  exact (Finsupp.mem_supported A1op x).1 hx hg

theorem H_mem (g : Gen) (i : Idx) : H g i ∈ Pdeg (sdeg g + 1) := by
  cases g <;> rename_i l n <;> rcases n with _ | n <;> fin_cases i <;> simp [H] <;> z4_deg_mem

/-- `h` raises the homological degree by one. -/
theorem h_mem_Pdeg {s : ℕ} {x : Pt} (hx : x ∈ Pdeg s) : h x ∈ Pdeg (s + 1) := by
  rw [h, Finsupp.lsum_apply]
  refine Submodule.sum_mem _ fun g hg => ?_
  have hs : sdeg g = s := (Finsupp.mem_supported A1op x).1 hx hg
  subst hs
  simp only [hGen, LinearMap.sum_apply, LinearMap.smulRight_apply]
  exact Submodule.sum_mem _ fun i _ => F2_smul_mem_Pdeg _ (H_mem g i)

theorem epsGen_eq_zero (g : Gen) (hg : sdeg g ≠ 0) : epsGen g = 0 := by
  cases g with
  | tw l n => rcases l with _ | l <;> rcases n with _ | n <;> simp_all [epsGen, sdeg]
  | ev l n => rcases l with _ | l <;> rcases n with _ | n <;> simp_all [epsGen, sdeg]
  | od l n => rcases l with _ | l <;> rcases n with _ | n <;> simp_all [epsGen, sdeg]

theorem epsT_eq_zero_of_mem_Pdeg {s : ℕ} {x : Pt} (hx : x ∈ Pdeg (s + 1)) : epsT x = 0 := by
  rw [epsT, Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun g hg => ?_
  have hs : sdeg g = s + 1 := (Finsupp.mem_supported A1op x).1 hx hg
  change x g • epsGen g = 0
  rw [epsGen_eq_zero g (by omega), smul_zero]

theorem dGen_eq_zero (g : Gen) (hg : sdeg g = 0) : dGen g = 0 := by
  cases g with
  | tw l n => rcases l with _ | l <;> rcases n with _ | n <;> simp_all [dGen, sdeg]
  | ev l n => rcases l with _ | l <;> rcases n with _ | n <;> simp_all [dGen, sdeg]
  | od l n => rcases l with _ | l <;> rcases n with _ | n <;> simp_all [dGen, sdeg]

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
  | tw l n => 6 * l + n
  | ev l n => 4 * (l + n) + 1 + 2 * l
  | od l n => 4 * (l + n) + 2 + 2 * l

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
  cases g with
  | tw l n => rcases l with _ | l <;> rcases n with _ | n <;> simp only [dGen] <;> z4_int_mem
  | ev l n => rcases l with _ | l <;> rcases n with _ | n <;> simp only [dGen] <;> z4_int_mem
  | od l n => rcases l with _ | l <;> rcases n with _ | n <;> simp only [dGen] <;> z4_int_mem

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
    epsGen g = u (tdeg g) := by
  cases g with
  | tw l n =>
    obtain ⟨rfl, rfl⟩ : l = 0 ∧ n = 0 := by simp only [sdeg] at hg; omega
    rfl
  | ev l n =>
    obtain rfl : l = 0 := by simp only [sdeg] at hg; omega
    simp [epsGen, tdeg]
  | od l n => simp [sdeg] at hg

end SKEFTHawking.A1.SpinZ4
