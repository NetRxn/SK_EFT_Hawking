import SKEFTHawking.ADW.SimplicialExchange
import SKEFTHawking.ADW.FiniteGrassmannComplementaryMinor

/-!
# Fixed-link chiral selection in the scalar-source slice

Change sign on the lower two components of both independent Grassmann fields.
This preserves the top form and the scalar source, negates each frame and
preserves both action words. All odd insertions under this involution vanish
pointwise at every scalar source. No transfer or infinite-volume assumption.
This is a discrete central action. The ordered transport products require
matched endpoints and vector contractions for a physical observable.
The degree 4V−1 coefficient of a single pair supplies a diagonal control.
-/

namespace SKEFTHawking.ADW.SimplicialSelection.ChiralProbe
open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin FiniteGrassmannEvaluation Matrix
noncomputable section
variable (L : Torus)
def s : Fin 4 → ℂ := ![1, 1, -1, -1]
theorem sign_gamma5 (i : Fin 4) : s i = gamma5 i i := by
  obtain ⟨j,rfl⟩ := diracIndex.surjective i
  cases j with
  | inl j => fin_cases j <;> simp [gamma5, reindex_apply] <;> rfl
  | inr j => fin_cases j <;> simp [gamma5, reindex_apply] <;> rfl

def signLinear : Coordinate L →ₗ[ℂ] Coordinate L :=
  (Pi.basisFun ℂ (Gen L)).constr ℂ fun (x,a) ↦
    Sum.elim s s a • Pi.basisFun ℂ (Gen L) (x,a)
def flip : Grassmann L →ₐ[ℂ] Grassmann L := ExteriorAlgebra.map (signLinear L)

theorem on_pair (x y : Site L) (i j : Fin 4) :
    flip L (pair L (x,.inr i) (y,.inl j)) =
      (s i * s j) • pair L (x,.inr i) (y,.inl j) := by
  simp only [pair, flip, map_mul, theta, ExteriorAlgebra.map_apply_ι, signLinear,
    Module.Basis.constr_basis, map_smul, Sum.elim_inr, Sum.elim_inl, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  rw [mul_comm (s j)]

theorem keeps_local (x : Site L) :
    flip L ((List.ofFn fun i : Fin 8 ↦ theta L (x,localSourceOrder i)).prod) =
      (List.ofFn fun i : Fin 8 ↦ theta L (x,localSourceOrder i)).prod := by
  simp [List.ofFn_succ, flip, theta, ExteriorAlgebra.map_apply_ι, signLinear, localSourceOrder, s]

theorem keeps_top :
    flip L ((sourceBasis L).ExteriorAlgebra Finset.univ) =
      (sourceBasis L).ExteriorAlgebra Finset.univ := by
  rw [source_top_sites, map_list_prod, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  exact keeps_local L _

abbrev M := Matrix (Fin 4) (Fin 4) ℂ
def HasParity (c : ℂ) (A : M) := ∀ i j, s i * s j * A i j = c * A i j

lemma sign_left (i : Fin 2) : s (diracIndex (.inl i)) = 1 := by fin_cases i <;> rfl
lemma sign_right (i : Fin 2) : s (diracIndex (.inr i)) = -1 := by fin_cases i <;> rfl
theorem gamma_odd (C : Fin 4) : HasParity (-1) (gamma C) := by
  intro i j
  obtain ⟨i,rfl⟩ := diracIndex.surjective i
  obtain ⟨j,rfl⟩ := diracIndex.surjective j
  cases i <;> cases j <;> simp [gamma, sign_left, sign_right, reindex_apply]

theorem dirac_even (U : Spin4) : HasParity 1 (dirac U) := by
  intro i j
  obtain ⟨i,rfl⟩ := diracIndex.surjective i
  obtain ⟨j,rfl⟩ := diracIndex.surjective j
  cases i <;> cases j <;> simp [dirac, sign_left, sign_right, reindex_apply]

lemma sign_square (i : Fin 4) : s i * s i = 1 := by fin_cases i <;> simp [s]

lemma HasParity.mul {c d : ℂ} {A B : M} (ha : HasParity c A) (hb : HasParity d B) :
    HasParity (c*d) (A*B) := by
  intro i j
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    _ = (s i * s k * A i k) * (s k * s j * B k j) := by
      linear_combination -(s i * s j * A i k * B k j) * (sign_square k)
    _ = _ := by rw [ha, hb]; ring

lemma adjoint_even (U : Spin4) : HasParity 1 (dirac U)ᴴ := by
  intro i j
  obtain ⟨i,rfl⟩ := diracIndex.surjective i
  obtain ⟨j,rfl⟩ := diracIndex.surjective j
  cases i <;> cases j <;> simp [dirac,sign_left,sign_right,reindex_apply]

theorem acts (x y : Site L) {c : ℂ} {A : M} (ha : HasParity c A) :
    flip L (bilinear L x y A) = c • bilinear L x y A := by
  simp only [bilinear, map_sum, map_smul, on_pair, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (A i j), ha]

theorem fixes_scalar : flip L (scalarSource L) = scalarSource L := by
  unfold scalarSource
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : HasParity 1 (1 : M) := by
    intro j k
    by_cases hh : j = k
    · subst k; simp [sign_square]
    · simp [hh]
  rw [acts L i i h, one_smul]

theorem neg_frame (a : Leg L) : flip L (frame a) = -frame a := by
  have gh := gamma_odd a.axis
  have uh := dirac_even a.link
  have ah := adjoint_even a.link
  cases h : a.hopping <;> simp [frame, h, acts L _ _ ((ah.mul gh).mul uh),
    acts L _ _ (gh.mul uh), acts L _ _ (ah.mul gh), acts L _ _ gh, smul_sub] <;> abel

theorem word_sign (a : List (Leg L)) :
    flip L ((a.map frame).prod) = (-1 : ℂ) ^ a.length • (a.map frame).prod := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [map_mul, neg_frame, ih, pow_succ]

theorem fixes_words {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → List (Leg L))
    {m : ℕ} (len : ∀ i, (a i).length = m) (hm : Even m) :
    flip L (words c a) = words c a := by
  simp only [words, map_sum, map_smul, word_sign, len, hm.neg_one_pow, one_smul]

variable {ι κ : Type} [Fintype ι] [Fintype κ] (a : Slice L ι κ)

/-- Selection holds pointwise, with no restriction on the two truncation cutoffs. -/
theorem insertion_zero {X : Grassmann L} (hx : flip L X = -X)
    (h : ℝ) (cut n : ℕ) :
    inserted cut n a.curvatureWord a.volumeWord (scalarSource L) X h = 0 := by
  have he : flip L a.volumeWord = a.volumeWord := fixes_words L _ _ a.lenE (by decide)
  have hq : flip L a.curvatureWord = a.curvatureWord := fixes_words L _ _ a.lenQ (by decide)
  let W := X * nilExp n ((h:ℂ) • scalarSource L) * nilExp cut (a.curvatureWord + a.volumeWord)
  have hW : flip L W = -W := by
    unfold W
    rw [map_mul, map_mul, hx, map_nilExp, map_smul, fixes_scalar,
      map_nilExp, map_add, he, hq, neg_mul, neg_mul]
  have hB : berezin L (flip L W) = berezin L W := berezin_of_top L (signLinear L) (keeps_top L) W
  rw [hW, map_neg] at hB
  change berezin L W = 0
  linear_combination -hB / 2

theorem path_even (us : List Spin4) : HasParity 1 (us.map dirac).prod := by
  induction us with
  | nil =>
    intro i j
    by_cases hh : i = j
    · subst j; simp [sign_square]
    · simp [hh]
  | cons u us ih =>
    simpa only [List.map_cons, List.prod_cons, one_mul] using (dirac_even u).mul ih

theorem vector_zero (x y : Site L) (C : Fin 4) (us : List Spin4)
    (h : ℝ) (cut n : ℕ) :
    inserted cut n a.curvatureWord a.volumeWord (scalarSource L)
      (bilinear L x y (gamma C * (us.map dirac).prod)) h = 0 := by
  apply insertion_zero
  rw [acts L x y ((gamma_odd C).mul (path_even us)), mul_one, neg_one_smul]

theorem odd_dressed_zero (x y : Site L) (us : List Spin4) (xs : List (Leg L))
    (ho : Odd xs.length) (h : ℝ) (cut n : ℕ) :
    inserted cut n a.curvatureWord a.volumeWord (scalarSource L)
      ((xs.map frame).prod * bilinear L x y (us.map dirac).prod) h = 0 := by
  apply insertion_zero
  rw [map_mul, word_sign, ho.neg_one_pow, neg_one_smul, neg_mul, acts L x y (path_even us), one_smul]

theorem offblock_zero (x y : Site L) (i j : Fin 4) (hij : s i * s j = -1)
    (h : ℝ) (cut n : ℕ) :
    inserted cut n a.curvatureWord a.volumeWord (scalarSource L)
      (pair L (x,.inr i) (y,.inl j)) h = 0 := by
  apply insertion_zero
  rw [on_pair, hij, neg_one_smul]

/-- Even frame dressings preserve the forbidden vector channel. -/
theorem dressed_vector_zero (x y : Site L) (C : Fin 4) (us : List Spin4) (xs : List (Leg L))
    (he : Even xs.length) (h : ℝ) (cut n : ℕ) :
    inserted cut n a.curvatureWord a.volumeWord (scalarSource L)
      ((xs.map frame).prod * bilinear L x y (gamma C * (us.map dirac).prod)) h = 0 := by
  apply insertion_zero
  rw [map_mul, word_sign, he.neg_one_pow, one_smul,
    acts L x y ((gamma_odd C).mul (path_even us)), mul_one, neg_one_smul, mul_neg]

/-- The highest possible source coefficient (degree 4V−1) of any single pair is precisely the
identity matrix entry, independently of the action and the action cutoff. -/
theorem pair_leading {Q E : Grassmann L} (hq : Q ∈ grade L 4) (he : E ∈ grade L 8)
    (cut : ℕ) (p q : Fermion L) :
    ((4 * volume L - 1).factorial : ℂ)⁻¹ *
      berezin L (pair L (p.1,.inr p.2) (q.1,.inl q.2) * scalarSource L ^ (4 * volume L - 1) *
        nilExp cut (Q+E)) = (1 : DiracMatrix L) p q := by
  classical
  let X := pair L (p.1,.inr p.2) (q.1,.inl q.2)
  let N := 4 * volume L - 1
  have hv : 0 < volume L := Fintype.card_pos
  have gx : X ∈ grade L 2 := pair_grade L _ _
  have ha : X * scalarSource L ^ N * nilExp cut (Q+E) = X * scalarSource L ^ N := by
    unfold nilExp
    rw [Finset.mul_sum, Finset.sum_eq_single 0]
    · simp
    · intro n _ hn
      rw [mul_smul_comm, overfull hq he n
        (SetLike.mul_mem_graded gx (SetLike.pow_mem_graded _ (scalarSource_grade L)))
        (by simp only [smul_eq_mul]; unfold N; omega), smul_zero]
    · simp
  have hb : berezin L (X * nilExp (4 * volume L) (scalarSource L)) =
      (N.factorial : ℂ)⁻¹ * berezin L (X * scalarSource L ^ N) := by
    unfold nilExp
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single N]
    · rw [mul_smul_comm, map_smul, smul_eq_mul]
    · intro k _ hk
      rw [mul_smul_comm, map_smul, berezin_grade_zero L
        (SetLike.mul_mem_graded gx (SetLike.pow_mem_graded _ (scalarSource_grade L)))
        (by simp only [smul_eq_mul]; unfold N at hk; omega), smul_zero]
    · simp [N]
  rw [ha, ← hb, scalarSource_identity]
  have hi := berezin_grouped_insert_rows L 1 [p] (fun _ ↦ q) (by simp)
  let A := insertionRows L 1 {p} (fun _ ↦ q)
  have hdet : A.det = (1 : DiracMatrix L) p q := by
    by_cases hp : p = q
    · subst q
      have h : A = 1 := by
        ext i j
        by_cases e : i = p
        · subst i; simp [A, insertionRows, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
        · simp [A, insertionRows, e]
      rw [h, det_one, one_apply_eq]
    · have hr : A p = A q := by
        funext j
        simp [A, insertionRows, Ne.symm hp, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
      rw [det_zero_of_row_eq hp hr, one_apply_ne hp]
  rw [← hdet]
  simpa [X, pair, A] using hi

end
end SKEFTHawking.ADW.SimplicialSelection.ChiralProbe
