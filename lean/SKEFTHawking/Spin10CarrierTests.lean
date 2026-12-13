import SKEFTHawking.Spin10PairMixing
import SKEFTHawking.ADW.FiniteGrassmannCoframe

/-!
# Two carrier tests for the missing exterior line

The real skew part of the padded complex Dirac blocks preserves the visible
subspace in the exterior representation. For a proposed internal real-vector
action, two pairs of quaternion generators on the same four axes give
shared-axis rotations and force the full even sector by `top_of_shared_axis`.

The internal generators, their common embedding, and stability under their
action are hypotheses. The charge calculation uses a specified colour/weak
split and catalogue normalization in the left-handed Weyl convention. Applying
it to a substrate requires deriving the internal action and its weights.
-/
namespace SKEFTHawking.Spin10.Exterior
open ADW.FiniteGrassmannCoframe
noncomputable section

/-- Pad the given Dirac matrix by one zero row and column. -/
def padDirac (U : Spin4) (i j : Mode) : ℂ :=
  if hi : i.val < 4 then
    if hj : j.val < 4 then dirac U ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0
  else 0

/-- Realification in the same pairing used by polarization. -/
def realForm (B : Mode → Mode → ℂ) (x y : Axis) : ℝ :=
  if x.2 = y.2 then (B x.1 y.1).re else
    if x.2 then (B x.1 y.1).im else -(B x.1 y.1).im

/-- Realification of the unhalved skew-Hermitian part `B - Bᴴ` at finite `B`. -/
def realSkew (B : Mode → Mode → ℂ) : Matrix Axis Axis ℝ :=
  Matrix.of (realForm fun i j ↦ B i j - star (B j i))

theorem realSkew_skew (B : Mode → Mode → ℂ) (x y : Axis) :
    realSkew B x y = -realSkew B y x := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  cases a <;> cases b <;> simp [realSkew, realForm] <;> ring

theorem realSkew_commutes (B : Mode → Mode → ℂ) :
    Commute (realSkew B) polarization := by
  apply (commutes_iff_anomalous_zero (realSkew_skew B)).mpr
  intro i j _
  rw [anomalous_zero_iff]
  simp [realSkew, realForm]

/-- The finite Dirac-block skew-part test preserves the vanishing vacuum coefficient. -/
theorem dirac_visible (U : Spin4) (v : State) (hv : v ∈ visible) :
    spinGenerator (realSkew (padDirac U)) v ∈ visible := by
  have h := (visible_spin_iff_of_invariant (realSkew_skew (padDirac U))
    (T := 0) (by simp)).mpr (realSkew_commutes _) v hv
  simpa using h

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- A rotation and its dual are added and subtracted in the two isoclinic
families. Their span contains the original rotation. -/
theorem isolate_plane {ι : Type} (A : ι → Matrix Axis Axis ℝ)
    {a b : Axis} {D : Matrix Axis Axis ℝ}
    (hL : -(planeRotation a b + D) ∈ Set.range A)
    (hR : planeRotation a b - D ∈ Set.range A) :
    planeRotation a b ∈ LieSubalgebra.lieSpan ℝ _ (Set.range A) := by
  let S := LieSubalgebra.lieSpan ℝ _ (Set.range A)
  have h := S.smul_mem (1/2 : ℝ) (S.sub_mem (LieSubalgebra.subset_lieSpan hR)
    (LieSubalgebra.subset_lieSpan hL))
  have he : (1/2 : ℝ) • (planeRotation a b - D - -(planeRotation a b + D)) =
      planeRotation a b := by module
  rwa [he] at h

/-- Use the ordered quaternion basis `(1, i, j, k)` on `e 0, e 1, e 2, e 3`.
With column vectors, `planeRotation a b` sends the basis vector at `a` to minus
the one at `b`. For the action `x ↦ qL * x * conjugate qR`, the left generators
are multiplication by `i` and `j`, while the right generators multiply on the
right by `-i` and `-j`. These are the four signed matrices required below.

The result assumes these matrices lie in the range of the proposed real-vector
generators. The extra terms `T` must preserve `visible`, and `W` must be stable
under the resulting combined action. -/
theorem top_of_vector_generators {ι : Type} (A : ι → Matrix Axis Axis ℝ)
    {W : Submodule ℂ State} (hw : visible ≤ W)
    (skew : ∀ i x y, A i x y = -A i y x)
    (T : ι → Module.End ℂ State) (hT : ∀ i, ∀ v ∈ visible, T i v ∈ visible)
    (stable : ∀ i, ∀ v ∈ W, (T i + spinGenerator (A i)) v ∈ W)
    (e : Fin 4 ↪ Axis)
    (hl₁ : -(planeRotation (e 0) (e 1) + planeRotation (e 2) (e 3)) ∈ Set.range A)
    (hr₁ : planeRotation (e 0) (e 1) - planeRotation (e 2) (e 3) ∈ Set.range A)
    (hl₂ : -(planeRotation (e 0) (e 2) - planeRotation (e 1) (e 3)) ∈ Set.range A)
    (hr₂ : planeRotation (e 0) (e 2) + planeRotation (e 1) (e 3) ∈ Set.range A) :
    W = ⊤ := by
  refine top_of_shared_axis A hw skew T hT stable AlgEquiv.refl
    (a := e 0) (b := e 1) (c := e 2) (by simp) (by simp) (by simp)
    (isolate_plane A hl₁ hr₁) ?_
  exact isolate_plane A (D := -planeRotation (e 1) (e 3))
    (by simpa [sub_eq_add_neg] using hl₂) (by simpa using hr₂)

/-- Occupied colour modes in the chosen splitting, with colour indices 0 through 2. -/
def colors (s : Blade) : ℕ := (s.val.filter (fun i ↦ i.val < 3)).card
/-- Occupied weak modes, with indices 3 and 4 in the same splitting. -/
def weaks (s : Blade) : ℕ := (s.val.filter (fun i ↦ 3 ≤ i.val)).card

def label (s : Blade) : SMFermion :=
  match colors s, weaks s with
  | 1,1 => .Q_L
  | 2,0 => .u_R_bar
  | 2,2 => .d_R_bar
  | 3,1 => .L
  | 0,2 => .e_R_bar
  | _,_ => .nu_R_bar

theorem label_components (f : SMFermion) :
    (Finset.univ.filter fun s : Blade ↦ label s = f).card = components f := by
  cases f <;> decide

/-- Compare the occupancy formulas with the catalogue weights for this splitting.
Here hypercharge uses `Q = T₃ + Y`, and the raw charge `5(B-L) - 4Y` precedes
reduction modulo four. -/
theorem label_weights (s : Blade) :
    hyperchargeY (label s) = -(colors s : ℚ)/3 + (weaks s : ℚ)/2 ∧
    bMinusL (label s) = 1 - 2*(colors s : ℚ)/3 ∧
    z4ChargeRaw (label s) = 5 - 2*(s.val.card : ℚ) := by
  have hs : colors s + weaks s = s.val.card := by
    simpa [colors,weaks] using Finset.card_filter_add_card_filter_not (s := s.val)
      (fun i ↦ i.val < 3)
  have hc : colors s ≤ 3 := by
    apply le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
    decide
  have hw : weaks s ≤ 2 := by
    apply le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
    decide
  have he := s.property
  rw [← hs] at he ⊢
  unfold label
  generalize colors s = c, weaks s = w at *
  interval_cases c <;> interval_cases w <;> first | omega | norm_num [hyperchargeY, bMinusL, z4ChargeRaw]

theorem singlet_iff (s : Blade) : label s = .nu_R_bar ↔ s = empty := by
  revert s
  decide

/-- The catalogue hypercharges are distinct. In this colour/weak convention
even the hypercharge alone pins down the catalogue label. -/
theorem label_unique {s : Blade} {f : SMFermion}
    (h : hyperchargeY f = -(colors s : ℚ)/3 + (weaks s : ℚ)/2) : f = label s := by
  have hi : Function.Injective hyperchargeY := by
    intro a b
    cases a <;> cases b <;> norm_num [hyperchargeY]
  exact hi (h.trans (label_weights s).1.symm)

/-- This identifies a coefficient in a basis with specified weights.
The physical realization of those weights is a separate input. -/
theorem visible_iff_no_singlet (v : State) :
    v ∈ visible ↔ ∀ s, label s = .nu_R_bar → v s = 0 := by
  simp_rw [singlet_iff]
  simp [mem_visible]

end
end SKEFTHawking.Spin10.Exterior
