import SKEFTHawking.Spin10ExteriorClosure

/-!
# When does a real bivector force the missing exterior line?

Pair the ten real coordinates into five complex modes. On the full occupation basis we
construct the signed Majorana operators. On the even sector, a skew real matrix gives a
sum of their ordered pair products. The normalization of this generator is immaterial
for invariant subspaces.

A degree-preserving background is allowed. The visible fifteen are invariant exactly
when the real matrix commutes with the chosen complex structure. Thus the criterion
can be checked on the ten-dimensional input, before forming the spinor action.
The physical availability of this action, the choice of polarization, the presence of
all visible states, and the particle identification of the vacuum remain inputs.
-/

namespace SKEFTHawking.Spin10.Exterior

noncomputable section

open Complex

abbrev Axis := Mode × Bool
abbrev Occupation := Finset Mode → ℂ

private def toggle (i : Mode) (s : Finset Mode) : Finset Mode :=
  if i ∈ s then s.erase i else insert i s

private def signAt (i : Mode) (s : Finset Mode) : ℂ :=
  (-1 : ℂ) ^ (s.filter (· < i)).card

private def phaseAt (a : Axis) (s : Finset Mode) : ℂ :=
  if a.2 then if a.1 ∈ s then I else -I else 1

/-- Real and imaginary Majorana operators, respectively creation plus annihilation
and i times creation minus annihilation. The sign counts occupied lower modes. -/
def majorana (a : Axis) : Module.End ℂ Occupation where
  toFun v s := signAt a.1 s * phaseAt a s * v (toggle a.1 s)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

private theorem toggle_self (i : Mode) (s : Finset Mode) :
    toggle i (toggle i s) = s := by
  by_cases h : i ∈ s
  · simp [toggle, h, Finset.insert_erase h]
  · simp [toggle, h, Finset.erase_insert h]

private theorem mem_toggle (i j : Mode) (s : Finset Mode) :
    i ∈ toggle j s ↔ (if i = j then i ∉ s else i ∈ s) := by
  by_cases he : i = j <;> by_cases hj : j ∈ s <;> simp_all [toggle]

private theorem toggle_comm (i j : Mode) (s : Finset Mode) :
    toggle i (toggle j s) = toggle j (toggle i s) := by
  ext k
  simp only [mem_toggle]
  split_ifs <;> simp

private theorem sign_insert (i j : Mode) {s : Finset Mode} (hj : j ∉ s) :
    signAt i (insert j s) = if j < i then -signAt i s else signAt i s := by
  unfold signAt
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ]
    simp
  · rfl

private theorem sign_toggle (i j : Mode) (s : Finset Mode) :
    signAt i (toggle j s) = if j < i then -signAt i s else signAt i s := by
  unfold toggle
  split
  next h =>
    have he := sign_insert i j (Finset.notMem_erase j s)
    rw [Finset.insert_erase h] at he
    split at he <;> simp_all
  next h => exact sign_insert i j h

private theorem sign_sq (i : Mode) (s : Finset Mode) :
    signAt i s * signAt i s = 1 := by
  simp [signAt, ← mul_pow]

/-- The square of each signed toggle is the identity on all occupations. -/
theorem majorana_sq (a : Axis) : majorana a * majorana a = 1 := by
  apply LinearMap.ext
  intro v
  funext s
  have hp : phaseAt a s * phaseAt a (toggle a.1 s) = 1 := by
    by_cases h : a.1 ∈ s <;> cases ha : a.2 <;> simp [phaseAt, ha, h, mem_toggle]
  change signAt a.1 s * phaseAt a s *
    (signAt a.1 (toggle a.1 s) * phaseAt a (toggle a.1 s) *
      v (toggle a.1 (toggle a.1 s))) = v s
  rw [sign_toggle, if_neg (lt_irrefl _), toggle_self]
  calc
    _ = (signAt a.1 s * signAt a.1 s) * (phaseAt a s * phaseAt a (toggle a.1 s)) * v s := by ring
    _ = _ := by rw [hp, sign_sq, one_mul, one_mul]

private theorem different_modes {a b : Axis} (h : a.1 < b.1) :
    majorana a * majorana b = -(majorana b * majorana a) := by
  have hp {x y : Axis} (hne : x.1 ≠ y.1) (s : Finset Mode) :
      phaseAt x (toggle y.1 s) = phaseAt x s := by simp [phaseAt, mem_toggle, hne]
  apply LinearMap.ext
  intro v
  funext s
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, majorana,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [hp (x := b) (y := a) h.ne', hp (x := a) (y := b) h.ne,
    sign_toggle, sign_toggle, if_pos h, if_neg (not_lt_of_gt h), toggle_comm]
  ring

/-- Distinct real coordinates anticommute, including the two coordinates of one mode. -/
theorem majorana_anticommute {a b : Axis} (h : a ≠ b) :
    majorana a * majorana b = -(majorana b * majorana a) := by
  rcases lt_trichotomy a.1 b.1 with hl | he | hg
  · exact different_modes hl
  · rcases a with ⟨i, a⟩
    rcases b with ⟨j, b⟩
    change i = j at he
    subst j
    apply LinearMap.ext
    intro v
    funext s
    cases a <;> cases b <;> by_cases hi : i ∈ s <;>
      simp_all [majorana, phaseAt, mem_toggle, Module.End.mul_apply] <;> ring
  · rw [different_modes hg, neg_neg]

/-- Inclusion by zero on odd occupation numbers. -/
def extendEven : State →ₗ[ℂ] Occupation where
  toFun v s := if h : s.card % 2 = 0 then v ⟨s,h⟩ else 0
  map_add' _ _ := by ext; simp; split <;> simp
  map_smul' _ _ := by ext; simp

private def readEven : Occupation →ₗ[ℂ] State where
  toFun v s := v s.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Compose two actual Majoranas between the even inclusion and projection. -/
def bivector (a b : Axis) : Module.End ℂ State :=
  readEven.comp ((majorana a * majorana b).comp extendEven)

private theorem toggle_parity (i : Mode) (s : Finset Mode) :
    (toggle i s).card % 2 = 1 - s.card % 2 := by
  unfold toggle
  split
  next h =>
    have he := Finset.card_erase_add_one h
    omega
  next h =>
    rw [Finset.card_insert_of_notMem h]
    omega

/-- Two toggles preserve parity, so the even projection loses no component. -/
theorem bivector_restrict (a b : Axis) (v : State) :
    extendEven (bivector a b v) = (majorana a * majorana b) (extendEven v) := by
  funext s
  by_cases h : s.card % 2 = 0
  · simp only [extendEven, LinearMap.coe_mk, AddHom.coe_mk, dif_pos h]
    rfl
  · have hs : (toggle b.1 (toggle a.1 s)).card % 2 ≠ 0 := by
      rw [toggle_parity, toggle_parity]
      omega
    simp [extendEven, majorana, Module.End.mul_apply, h, hs]

/-- All cross terms for a pair of distinct complex modes. -/
def crossTerm (A : Matrix Axis Axis ℝ) (i j : Mode) : Module.End ℂ State :=
  ∑ a : Bool, ∑ b : Bool,
    (A (i,a) (j,b) : ℂ) • bivector (i,a) (j,b)

private def ordered : Finset (Mode × Mode) := Finset.univ.filter fun p ↦ p.1 < p.2

/-- The upper triangular bivector expansion in lexicographic order.
For skew A this is half of the sum over all ordered real axes. -/
def spinGenerator (A : Matrix Axis Axis ℝ) : Module.End ℂ State :=
  (∑ i : Mode, (A (i,false) (i,true) : ℂ) • bivector (i,false) (i,true)) +
  ∑ p ∈ ordered, crossTerm A p.1 p.2

/-- Coefficient multiplying the ordered annihilation product. The vacuum row on the
increasing pair has its negative, because the rightmost operator acts first. -/
def anomalous (A : Matrix Axis Axis ℝ) (i j : Mode) : ℂ :=
  (A (i,false) (j,false) - A (i,true) (j,true) : ℝ) -
    (A (i,false) (j,true) + A (i,true) (j,false) : ℝ) * I

private theorem cross_empty (A : Matrix Axis Axis ℝ) {i j : Mode} (h : i < j) (v : State) :
    crossTerm A i j v empty = -anomalous A i j * extendEven v {i,j} := by
  simp [crossTerm, bivector, readEven, majorana, Module.End.mul_apply,
    empty, signAt, phaseAt, toggle, Finset.filter_singleton, h, h.ne', anomalous]
  rw [Finset.pair_comm j i]
  ring_nf
  simp [I_sq]

private theorem same_empty {v : State} (hv : v ∈ visible) (i : Mode) :
    bivector (i,false) (i,true) v empty = 0 := by
  have h : extendEven v ∅ = 0 := by simpa [extendEven, empty] using (mem_visible v).mp hv
  simp [bivector, readEven, majorana, Module.End.mul_apply, empty, toggle, h]

private theorem vacuum_row (A : Matrix Axis Axis ℝ) {v : State} (hv : v ∈ visible) :
    spinGenerator A v empty =
      ∑ p ∈ ordered, -anomalous A p.1 p.2 * extendEven v {p.1,p.2} := by
  simp only [spinGenerator, LinearMap.add_apply, Pi.add_apply, LinearMap.sum_apply,
    Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, same_empty hv, smul_zero,
    Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun p hp ↦ cross_empty A (Finset.mem_filter.mp hp).2 v

private theorem isolate (A : Matrix Axis Axis ℝ) {i j : Mode} (h : i < j) :
    ∃ v ∈ visible, spinGenerator A v empty = -anomalous A i j := by
  let b : Blade := ⟨{i,j}, by simp [h.ne]⟩
  let v : State := Pi.single b 1
  have hb : empty ≠ b := by
    intro he
    have hi : i ∈ b.val := by simp [b]
    rw [← he] at hi
    simp [empty] at hi
  have hv : v ∈ visible := (mem_visible v).mpr (Pi.single_eq_of_ne hb _)
  refine ⟨v, hv, ?_⟩
  rw [vacuum_row A hv, Finset.sum_eq_single_of_mem (i,j) (by simp [ordered, h])]
  · simp [extendEven, v, b, h.ne]
  · rintro ⟨k,l⟩ hkl hne
    have hlt : k < l := (Finset.mem_filter.mp hkl).2
    have he : ({k,l} : Finset Mode) ≠ {i,j} := by
      intro heq
      have hk : k ∈ ({k,l} : Finset Mode) := by simp
      have hl : l ∈ ({k,l} : Finset Mode) := by simp
      rw [heq] at hk hl
      simp at hk hl
      rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;>
        first | exact hne rfl | exact (lt_irrefl _ hlt) | exact (not_lt_of_gt h hlt)
    have hz : extendEven v {k,l} = 0 := by
      simp only [extendEven, LinearMap.coe_mk, AddHom.coe_mk]
      split
      · exact Pi.single_eq_of_ne (fun e ↦ he (congrArg Subtype.val e)) _
      · rfl
    exact mul_eq_zero_of_right _ hz

/-- The orthogonal complex structure rotating the real coordinate of each mode into
the imaginary coordinate. -/
def polarization : Matrix Axis Axis ℝ := fun x y ↦
  if y = (x.1, !x.2) then (if x.2 then 1 else -1) else 0

private theorem polarization_col (x y : Axis) :
    polarization x y = if x = (y.1, !y.2) then (if y.2 then -1 else 1) else 0 := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  cases a <;> cases b <;> simp [polarization, eq_comm]

private theorem polarization_mul (A : Matrix Axis Axis ℝ) (x y : Axis) :
    (polarization * A) x y = (if x.2 then 1 else -1) * A (x.1, !x.2) y := by
  simp [Matrix.mul_apply, polarization, ite_mul]

private theorem mul_polarization (A : Matrix Axis Axis ℝ) (x y : Axis) :
    (A * polarization) x y = A x (y.1, !y.2) * (if y.2 then -1 else 1) := by
  simp [Matrix.mul_apply, polarization_col, mul_ite]

theorem polarization_sq : polarization * polarization = -1 := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  rw [polarization_mul]
  cases a <;> cases b <;> simp [polarization, Matrix.one_apply, eq_comm] <;>
    split <;> simp

theorem polarization_skew (x y : Axis) : polarization x y = -polarization y x := by
  rw [polarization_col]
  cases hy : y.2 <;> simp [polarization, hy] <;> split <;> simp

theorem anomalous_zero_iff (A : Matrix Axis Axis ℝ) (i j : Mode) :
    anomalous A i j = 0 ↔
      A (i,false) (j,false) = A (i,true) (j,true) ∧
      A (i,false) (j,true) = -A (i,true) (j,false) := by
  rw [Complex.ext_iff]
  simp [anomalous, sub_eq_zero, add_eq_zero_iff_eq_neg]
  intro _
  exact eq_comm

/-- Only the ten ordered mode pairs need to be tested for a real skew matrix. -/
theorem commutes_iff_anomalous_zero {A : Matrix Axis Axis ℝ} (skew : ∀ x y, A x y = -A y x) :
    A * polarization = polarization * A ↔ ∀ i j, i < j → anomalous A i j = 0 := by
  constructor
  · intro h i j _
    have h₁ := congrFun (congrFun h (i,false)) (j,true)
    have h₂ := congrFun (congrFun h (i,false)) (j,false)
    simp [polarization_mul, mul_polarization] at h₁ h₂
    exact (anomalous_zero_iff A i j).mpr ⟨h₁,h₂⟩
  · intro h
    have hz (i j : Mode) : anomalous A i j = 0 := by
      rcases lt_trichotomy i j with hl | he | hg
      · exact h i j hl
      · subst j
        rw [anomalous_zero_iff]
        exact ⟨by linarith only [skew (i,false) (i,false), skew (i,true) (i,true)], skew _ _⟩
      · obtain ⟨he, hf⟩ := (anomalous_zero_iff A j i).mp (h j i hg)
        rw [anomalous_zero_iff, skew (i,false) (j,false), skew (i,true) (j,true),
          skew (i,false) (j,true), skew (i,true) (j,false)]
        constructor <;> linarith
    apply Matrix.ext
    rintro ⟨i,a⟩ ⟨j,b⟩
    obtain ⟨he, hf⟩ := (anomalous_zero_iff A i j).mp (hz i j)
    cases a <;> cases b <;> simp [polarization_mul, mul_polarization] <;> linarith

/-- A background preserving the visible subspace may freely mix degrees two and four.
It contributes nothing to the vacuum row on those states. -/
theorem visible_spin_iff_of_invariant {A : Matrix Axis Axis ℝ} (skew : ∀ x y, A x y = -A y x)
    {T : Module.End ℂ State} (hT : ∀ v ∈ visible, T v ∈ visible) :
    (∀ v ∈ visible, (T + spinGenerator A) v ∈ visible) ↔
      A * polarization = polarization * A := by
  rw [commutes_iff_anomalous_zero skew]
  have hzero {v : State} (hv : v ∈ visible) : T v empty = 0 := hT _ hv
  constructor
  · intro h i j hij
    obtain ⟨v,hv,he⟩ := isolate A hij
    simpa [mem_visible, hzero hv, he] using h v hv
  · intro h v hv
    rw [mem_visible, LinearMap.add_apply, Pi.add_apply, hzero hv, zero_add, vacuum_row A hv]
    exact Finset.sum_eq_zero fun p hp ↦ by
      rw [h _ _ (Finset.mem_filter.mp hp).2, neg_zero, zero_mul]

/-- A degree-preserving background cannot mask a nonzero pair-annihilation amplitude.
Conversely, even a nonzero skew generator leaves the visible sector invariant if it
commutes with the polarization. -/
theorem visible_spin_iff {A : Matrix Axis Axis ℝ} (skew : ∀ x y, A x y = -A y x)
    {T : Module.End ℂ State} (hT : PreservesDegree T) :
    (∀ v ∈ visible, (T + spinGenerator A) v ∈ visible) ↔
      A * polarization = polarization * A := by
  exact visible_spin_iff_of_invariant skew fun _ hv ↦ visible_invariant hT hv

/-- Closure under a single mixing generator forces all sixteen states even when its
background is only known to preserve the visible subspace. -/
theorem top_of_skew_mixing_of_invariant {W : Submodule ℂ State} (hw : visible ≤ W)
    {A : Matrix Axis Axis ℝ} (skew : ∀ x y, A x y = -A y x)
    (mix : A * polarization ≠ polarization * A)
    {T : Module.End ℂ State} (hT : ∀ v ∈ visible, T v ∈ visible)
    (stable : ∀ v ∈ W, (T + spinGenerator A) v ∈ W) : W = ⊤ := by
  have h := mt (visible_spin_iff_of_invariant skew hT).mp mix
  push Not at h
  obtain ⟨v,hv,hm⟩ := h
  exact top_of_mixing hw stable hv (mt (mem_visible _).mpr hm)

/-- One skew generator not commuting with the complex structure suffices. No separate stability under
creation or contraction operators is assumed. -/
theorem top_of_skew_mixing {W : Submodule ℂ State} (hw : visible ≤ W)
    {A : Matrix Axis Axis ℝ} (skew : ∀ x y, A x y = -A y x)
    (mix : A * polarization ≠ polarization * A)
    {T : Module.End ℂ State} (hT : PreservesDegree T)
    (stable : ∀ v ∈ W, (T + spinGenerator A) v ∈ W) : W = ⊤ := by
  exact top_of_skew_mixing_of_invariant hw skew mix (fun _ hv ↦ visible_invariant hT hv) stable

/-- Rotate two distinct modes in the real coordinates, and with relative strength
`r` in their imaginary coordinates. -/
def pairedRotation (i j : Mode) (r : ℝ) : Matrix Axis Axis ℝ := fun x y ↦
  (if x = (i,false) ∧ y = (j,false) then 1 else 0) -
  (if y = (i,false) ∧ x = (j,false) then 1 else 0) +
  (if x = (i,true) ∧ y = (j,true) then r else 0) -
  (if y = (i,true) ∧ x = (j,true) then r else 0)

theorem pairedRotation_skew (i j : Mode) (r : ℝ) (x y : Axis) :
    pairedRotation i j r x y = -pairedRotation i j r y x := by
  unfold pairedRotation
  ring

/-- An unmatched rotation forces mixing. Two matched rotations cancel it exactly. -/
theorem pairedRotation_commutes_iff {i j : Mode} (h : i < j) (r : ℝ) :
    pairedRotation i j r * polarization = polarization * pairedRotation i j r ↔ r = 1 := by
  rw [commutes_iff_anomalous_zero (pairedRotation_skew i j r)]
  constructor
  · intro hz
    have he := ((anomalous_zero_iff _ _ _).mp (hz i j h)).1
    simpa [pairedRotation, h.ne, h.ne', eq_comm] using he
  · rintro rfl k l _
    simp [anomalous_zero_iff, pairedRotation]

/-! ## A criterion independent of the chosen complex structure -/

/-- Infinitesimal rotation in the coordinate plane with axes `a` and `b`. -/
def planeRotation (a b : Axis) : Matrix Axis Axis ℝ :=
  Matrix.single a b 1 - Matrix.single b a 1

theorem planeRotation_skew (a b x y : Axis) :
    planeRotation a b x y = -planeRotation a b y x := by
  simp [planeRotation, Matrix.single_apply, and_comm, sub_eq_add_neg]

/-- A lone rotation in one complex mode preserves the polarization. -/
theorem planeRotation_commutes_same_mode (i : Mode) :
    Commute (planeRotation (i,false) (i,true)) polarization := by
  apply (commutes_iff_anomalous_zero (planeRotation_skew _ _)).mpr
  intro j k hjk
  rw [anomalous_zero_iff]
  simp [planeRotation, Matrix.single_apply]

/-- Commutation forces the image of the first axis to stay in the rotation plane. -/
/-- A commuting map takes the first axis into the rotation plane. -/
theorem off_plane {J : Matrix Axis Axis ℝ} {a b x : Axis}
    (hab : a ≠ b) (h : Commute (planeRotation a b) J) (ha : x ≠ a) (hb : x ≠ b) :
    J x a = 0 := by
  have he := congrFun (congrFun h.eq x) b
  simpa [planeRotation, sub_mul, mul_sub, ha, hb, hab.symm] using he.symm

/-- A common complex structure would preserve the two rotation planes and hence
their real one-dimensional intersection. Orthogonality of `J` is unnecessary. -/
theorem shared_axis_obstruction {a b c : Axis} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (J : Matrix Axis Axis ℝ) (hJ : J * J = -1)
    (h₁ : Commute (planeRotation a b) J) (h₂ : Commute (planeRotation a c) J) : False := by
  have col (x : Axis) (hx : x ≠ a) : J x a = 0 := by
    by_cases h : x = b
    · subst x
      exact off_plane hac h₂ hx hbc
    · exact off_plane hab h₁ hx h
  have he := congrFun (congrFun hJ a) a
  rw [Matrix.mul_apply, Finset.sum_eq_single a] at he
  · simp at he
    nlinarith [sq_nonneg (J a a)]
  · exact fun i _ hi ↦ by rw [col i hi, mul_zero]
  · simp

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type*} (A : ι → Matrix Axis Axis ℝ)

/-- The commutant of a family also commutes with its real Lie span. -/
private theorem commute_lieSpan (J : Matrix Axis Axis ℝ) (hc : ∀ i, Commute (A i) J)
    {B : Matrix Axis Axis ℝ} (hb : B ∈ LieSubalgebra.lieSpan ℝ _ (Set.range A)) :
    Commute B J := by
  induction hb using LieSubalgebra.lieSpan_induction with
  | mem _ h => obtain ⟨i,rfl⟩ := h; exact hc i
  | zero => exact Commute.zero_left _
  | add _ _ _ _ hx hy => exact hx.add_left hy
  | smul r _ _ hx => exact hx.smul_left r
  | lie _ _ _ _ hx hy => exact (hx.mul_left hy).sub_left (hy.mul_left hx)

/-- The family preserves the visible sector exactly when the whole real Lie span
commutes with the polarization. Only the original spin generators need act on states. -/
theorem visible_family_iff (skew : ∀ i x y, A i x y = -A i y x)
    (T : ι → Module.End ℂ State) (hT : ∀ i, ∀ v ∈ visible, T i v ∈ visible) :
    (∀ i, ∀ v ∈ visible, (T i + spinGenerator (A i)) v ∈ visible) ↔
      ∀ B ∈ LieSubalgebra.lieSpan ℝ _ (Set.range A), Commute B polarization := by
  constructor
  · exact fun h _ hb ↦ commute_lieSpan A polarization
      (fun i ↦ (visible_spin_iff_of_invariant (skew i) (hT i)).mp (h i)) hb
  · exact fun h i ↦ (visible_spin_iff_of_invariant (skew i) (hT i)).mpr
      (h _ (LieSubalgebra.subset_lieSpan (Set.mem_range_self i)))

/-- If the real Lie span admits no common complex structure, closure under the
original spin generators forces the whole even sector. -/
theorem top_of_no_complex_structure {W : Submodule ℂ State} (hw : visible ≤ W)
    (skew : ∀ i x y, A i x y = -A i y x)
    (T : ι → Module.End ℂ State) (hT : ∀ i, ∀ v ∈ visible, T i v ∈ visible)
    (stable : ∀ i, ∀ v ∈ W, (T i + spinGenerator (A i)) v ∈ W)
    (h : ∀ J : Matrix Axis Axis ℝ, J * J = -1 →
      ¬ ∀ B ∈ LieSubalgebra.lieSpan ℝ _ (Set.range A), Commute B J) : W = ⊤ := by
  have hn := mt (visible_family_iff A skew T hT).mp (h polarization polarization_sq)
  push Not at hn
  obtain ⟨i,v,hv,hm⟩ := hn
  exact top_of_mixing hw (stable i) hv (mt (mem_visible _).mpr hm)

/-- Two rotations in the real Lie span sharing one axis force full closure.
The rotations may be presented in a different frame via any real matrix algebra
automorphism. The existence of such generators in a physical model remains an input. -/
theorem top_of_shared_axis {W : Submodule ℂ State} (hw : visible ≤ W)
    (skew : ∀ i x y, A i x y = -A i y x)
    (T : ι → Module.End ℂ State) (hT : ∀ i, ∀ v ∈ visible, T i v ∈ visible)
    (stable : ∀ i, ∀ v ∈ W, (T i + spinGenerator (A i)) v ∈ W)
    (P : Matrix Axis Axis ℝ ≃ₐ[ℝ] Matrix Axis Axis ℝ)
    {a b c : Axis} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : P (planeRotation a b) ∈ LieSubalgebra.lieSpan ℝ _ (Set.range A))
    (h₂ : P (planeRotation a c) ∈ LieSubalgebra.lieSpan ℝ _ (Set.range A)) : W = ⊤ := by
  apply top_of_no_complex_structure A hw skew T hT stable
  intro J hJ hc
  apply shared_axis_obstruction hab hac hbc (P.symm J)
  · rw [← map_mul, hJ, map_neg, map_one]
  · apply P.injective
    simpa [map_mul] using (hc _ h₁).eq
  · apply P.injective
    simpa [map_mul] using (hc _ h₂).eq

end

end SKEFTHawking.Spin10.Exterior
