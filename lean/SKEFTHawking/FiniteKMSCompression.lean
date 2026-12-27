import SKEFTHawking.FiniteKMSIsometry

/-! Compression at a faithful finite state. A subspace of observables has a projection that
is orthogonal for the symmetric form of the state: it lands in the subspace, fixes the
subspace and is symmetric for the form, and the projection of an observable is the only
observable of the subspace with the same form against the subspace. The rest of the
observable is its hidden part. It is orthogonal to the subspace, and the form of an observable
with itself is the sum of the forms of the two parts. The projection and the hidden part are
a pair of sectors of the state, and every sector map is the projection onto its range. For
the span of a finite orthogonal family the projection weights each member by its form with
the observable divided by its form with itself. The projection onto the multiples of the
identity is the expectation map, and the dephasing map is the projection onto its range.

On the reconstructed space of a form kernel every Heisenberg map has a compression: apply
the map and project back onto the span of the observables. Its matrix elements are the form
with the map inserted, so the inserted kernel of any map is Hermitian or positive
semidefinite exactly when the compression is symmetric or positive, and two maps have the
same compression exactly when they have the same inserted kernel. For a map that keeps the
observables in their span the compression is the transfer. The compression of a composition
is the composition of the compressions plus the compression of the path through the hidden
part. The compressed powers of a map satisfy a memory equation whose kernels leave the span,
stay hidden for a number of steps and return; it is an instance of an identity that holds in
any ring for a step and a visible part, and the compressed kernels vanish for a map that
keeps the observables in their span. A map that does not increase the form on the span
compresses to a contraction, and the squared norm of the compression and the form of the
hidden part of the image add up to the form of the image. The compression is positive
exactly when it is symmetric and the form of every observable of the span with its image is
nonnegative, and a polynomial in the map that annihilates the observables gives a linear
recurrence for the compressed powers. For a form isometry the compression of the inverse is
the adjoint of the compression, the compression keeps the norm of a class exactly when the
isometry keeps its observable in the span, and the compression followed by the compression
of the inverse is the identity exactly when the isometry keeps the observables in their
span. The identity minus that composition is a positive operator. -/

noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace SKEFTHawking.FiniteKMSGeometry
open FinitePositiveKernel FiniteGramReconstruction

variable {n : Type*} [Fintype n] [DecidableEq n]

section Memory
variable {A : Type*} [Ring A] (u p : A)

/-- The memory kernel of a step `u` and a visible part `p` in a ring: leave the visible
part, take `k` steps inside the hidden part `1 - p`, and return. -/
def memoryKernel (k : ℕ) : A := p * u * ((1 - p) * u) ^ k * (1 - p) * u

/-- The shortest memory kernel is one step out and one step back. -/
theorem memoryKernel_zero : memoryKernel u p 0 = p * u * (1 - p) * u := by
  rw [memoryKernel, pow_zero, mul_one]

/-- When the step maps the visible part into itself, the memory kernel vanishes on the
visible part. -/
theorem memoryKernel_mul_of_invariant (h : (1 - p) * u * p = 0) (k : ℕ) :
    memoryKernel u p k * p = 0 := by
  rw [memoryKernel, mul_assoc, mul_assoc, ← mul_assoc (1 - p), h, mul_zero]

/-- One more step from any left factor splits into the step from the visible part and the
step from the hidden part. -/
theorem mul_pow_succ_split (a : A) (k : ℕ) :
    a * u ^ (k + 1) = a * u * (p * u ^ k) + a * u * ((1 - p) * u ^ k) := by
  rw [pow_succ']
  noncomm_ring

/-- The hidden part after `k` steps: the initial hidden part moved by `k` hidden steps, plus
what each earlier visible part fed into the hidden part. -/
theorem hidden_mul_pow (k : ℕ) :
    (1 - p) * u ^ k = ((1 - p) * u) ^ k * (1 - p) +
      ∑ j ∈ Finset.range k, ((1 - p) * u) ^ (k - j) * (p * u ^ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : ∀ j ∈ Finset.range k,
        (1 - p) * u * (((1 - p) * u) ^ (k - j) * (p * u ^ j)) =
          ((1 - p) * u) ^ (k + 1 - j) * (p * u ^ j) := by
      intro j hj
      have hk : k + 1 - j = (k - j) + 1 := by
        have := Finset.mem_range.mp hj
        omega
      rw [hk, pow_succ']
      simp only [mul_assoc]
    rw [mul_pow_succ_split u p, ih, mul_add, Finset.mul_sum, Finset.sum_congr rfl hs,
      Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one, pow_succ']
    simp only [mul_assoc]
    abel

/-- The visible part after `k + 1` steps: one visible step from the visible part after `k`
steps, plus the memory of every earlier visible part, plus the contribution of the initial
hidden part. -/
theorem visible_mul_pow_succ (k : ℕ) :
    p * u ^ (k + 1) = p * u * (p * u ^ k) +
      ∑ j ∈ Finset.range k, memoryKernel u p (k - 1 - j) * (p * u ^ j) +
        p * u * ((1 - p) * u) ^ k * (1 - p) := by
  have hs : ∀ j ∈ Finset.range k,
      p * u * (((1 - p) * u) ^ (k - j) * (p * u ^ j)) =
        memoryKernel u p (k - 1 - j) * (p * u ^ j) := by
    intro j hj
    have hk : k - j = (k - 1 - j) + 1 := by
      have := Finset.mem_range.mp hj
      omega
    rw [hk, pow_succ, memoryKernel]
    simp only [mul_assoc]
  rw [mul_pow_succ_split u p, hidden_mul_pow, mul_add, Finset.mul_sum,
    Finset.sum_congr rfl hs]
  simp only [mul_assoc]
  abel

end Memory

namespace Root
variable (S : Root n)

section Projection
open scoped HilbertSchmidt
variable (W : Submodule ℂ (Matrix n n ℂ))

/-- The projection of observables onto a subspace that is orthogonal for the form of the
state. -/
def projection : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := S.unfeature ((W.map S.feature).starProjection (S.feature A))
  map_add' A B := by simp only [map_add]
  map_smul' c A := by simp only [map_smul, RingHom.id_apply]

/-- On the feature side the projection is the orthogonal projection onto the features of
the subspace. -/
theorem feature_projection (A : Matrix n n ℂ) :
    S.feature (S.projection W A) = (W.map S.feature).starProjection (S.feature A) :=
  S.feature_unfeature _

attribute [irreducible] projection

/-- The projection lands in the subspace. -/
theorem projection_mem (A : Matrix n n ℂ) : S.projection W A ∈ W := by
  have h := (W.map S.feature).starProjection_apply_mem (S.feature A)
  rw [← feature_projection] at h
  obtain ⟨B, hB, he⟩ := h
  exact S.feature_injective he ▸ hB

/-- The projection fixes the subspace. -/
theorem projection_of_mem {A : Matrix n n ℂ} (hA : A ∈ W) : S.projection W A = A := by
  apply S.feature_injective
  rw [feature_projection]
  exact Submodule.starProjection_eq_self_iff.mpr ⟨A, hA, rfl⟩

/-- The projection is idempotent. -/
theorem projection_idem (A : Matrix n n ℂ) :
    S.projection W (S.projection W A) = S.projection W A :=
  S.projection_of_mem W (S.projection_mem W A)

/-- The range of the projection is the subspace. -/
theorem range_projection : LinearMap.range (S.projection W) = W := by
  apply le_antisymm
  · rintro _ ⟨A, rfl⟩
    exact S.projection_mem W A
  · exact fun A hA => ⟨A, S.projection_of_mem W hA⟩

/-- Against an observable of the subspace the projection does not change the form. -/
theorem form_projection_of_mem {B : Matrix n n ℂ} (hB : B ∈ W) (A : Matrix n n ℂ) :
    S.form B (S.projection W A) = S.form B A := by
  have hB' : (W.map S.feature).starProjection (S.feature B) = S.feature B :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_map_of_mem hB)
  rw [← S.inner_feature, ← S.inner_feature, feature_projection,
    ← Submodule.inner_starProjection_left_eq_right, hB']

end Projection

section Form
variable (W : Submodule ℂ (Matrix n n ℂ))

/-- Against an observable of the subspace on the right the projection does not change the
form. -/
theorem form_projection_left_of_mem {B : Matrix n n ℂ} (hB : B ∈ W) (A : Matrix n n ℂ) :
    S.form (S.projection W A) B = S.form A B := by
  rw [← S.form_conj_symm, form_projection_of_mem S W hB, S.form_conj_symm]

/-- The projection is symmetric for the form. -/
theorem form_projection (A B : Matrix n n ℂ) :
    S.form (S.projection W A) B = S.form A (S.projection W B) := by
  rw [← form_projection_of_mem S W (S.projection_mem W A) B,
    form_projection_left_of_mem S W (S.projection_mem W B) A]

/-- The projection of an observable is the only observable of the subspace that has the
same form with every observable of the subspace. -/
theorem projection_eq_of_form {A C : Matrix n n ℂ} (hC : C ∈ W)
    (h : ∀ B ∈ W, S.form B C = S.form B A) : S.projection W A = C := by
  have hD : S.projection W A - C ∈ W := W.sub_mem (S.projection_mem W A) hC
  have h0 : S.form (S.projection W A - C) (S.projection W A - C) = 0 := by
    rw [form_sub_right, form_projection_of_mem S W hD, h _ hD, sub_self]
  exact sub_eq_zero.mp ((S.form_self_eq_zero_iff _).mp h0)

/-- The projection onto a subspace that contains the identity fixes the identity. -/
theorem projection_one (h1 : (1 : Matrix n n ℂ) ∈ W) : S.projection W 1 = 1 :=
  S.projection_of_mem W h1

/-- The projection onto a subspace that contains the identity keeps the expectation in the
state. -/
theorem trace_rho_projection (h1 : (1 : Matrix n n ℂ) ∈ W) (A : Matrix n n ℂ) :
    (S.rho * S.projection W A).trace = (S.rho * A).trace := by
  rw [← form_one_left, ← form_one_left, form_projection_of_mem S W h1]

/-- The projection onto all observables is the identity. -/
theorem projection_top : S.projection ⊤ = LinearMap.id :=
  LinearMap.ext fun _ => S.projection_of_mem ⊤ Submodule.mem_top

/-- The projection onto the multiples of the identity is the expectation in the state. -/
theorem projection_span_one (A : Matrix n n ℂ) :
    S.projection (Submodule.span ℂ {(1 : Matrix n n ℂ)}) A =
      (S.rho * A).trace • (1 : Matrix n n ℂ) := by
  refine S.projection_eq_of_form _
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) fun B hB => ?_
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hB
  rw [form_smul_left, form_smul_left, form_smul_right, form_one_one, form_one_left, mul_one]

/-- The part of an observable that is orthogonal to the subspace for the form. -/
def hidden : Module.End ℂ (Matrix n n ℂ) := 1 - S.projection W

/-- The hidden part is the observable minus its projection. -/
theorem hidden_apply (A : Matrix n n ℂ) : S.hidden W A = A - S.projection W A := rfl

/-- The projection and the hidden part add up to the observable. -/
theorem projection_add_hidden (A : Matrix n n ℂ) : S.projection W A + S.hidden W A = A := by
  rw [hidden_apply, add_sub_cancel]

/-- The hidden part has no projection. -/
theorem projection_hidden (A : Matrix n n ℂ) : S.projection W (S.hidden W A) = 0 := by
  rw [hidden_apply, map_sub, projection_idem, sub_self]

/-- An observable of the subspace has no hidden part. -/
theorem hidden_of_mem {A : Matrix n n ℂ} (hA : A ∈ W) : S.hidden W A = 0 := by
  rw [hidden_apply, S.projection_of_mem W hA, sub_self]

/-- An observable has no hidden part exactly when it lies in the subspace. -/
theorem hidden_eq_zero_iff (A : Matrix n n ℂ) : S.hidden W A = 0 ↔ A ∈ W := by
  refine ⟨fun h => ?_, S.hidden_of_mem W⟩
  rw [hidden_apply, sub_eq_zero] at h
  exact h ▸ S.projection_mem W A

/-- The hidden part is orthogonal to the subspace for the form. -/
theorem form_hidden_of_mem {B : Matrix n n ℂ} (hB : B ∈ W) (A : Matrix n n ℂ) :
    S.form B (S.hidden W A) = 0 := by
  rw [hidden_apply, form_sub_right, form_projection_of_mem S W hB, sub_self]

/-- The form of two hidden parts is the form of the observables minus the form of their
projections. -/
theorem form_hidden (A B : Matrix n n ℂ) :
    S.form (S.hidden W A) (S.hidden W B) =
      S.form A B - S.form (S.projection W A) (S.projection W B) := by
  rw [hidden_apply, form_sub_left, form_hidden_of_mem S W (S.projection_mem W A), sub_zero,
    hidden_apply, form_sub_right, ← form_projection_left_of_mem S W (S.projection_mem W B) A]

/-- The form of an observable with itself splits into the projected and the hidden part. -/
theorem form_self_eq_add (A : Matrix n n ℂ) :
    S.form A A = S.form (S.projection W A) (S.projection W A) +
      S.form (S.hidden W A) (S.hidden W A) := by
  rw [form_hidden]
  ring

/-- The projection does not increase the form of an observable with itself. -/
theorem form_projection_self_le (A : Matrix n n ℂ) :
    (S.form (S.projection W A) (S.projection W A)).re ≤ (S.form A A).re := by
  rw [S.form_self_eq_add W A, Complex.add_re]
  exact le_add_of_nonneg_right (Complex.le_def.mp (S.form_self_nonneg _)).1

/-- An observable has no projection exactly when it is orthogonal to the subspace for the
form. -/
theorem projection_eq_zero_iff (A : Matrix n n ℂ) :
    S.projection W A = 0 ↔ ∀ B ∈ W, S.form B A = 0 := by
  refine ⟨fun h B hB => ?_, fun h => S.projection_eq_of_form W W.zero_mem fun B hB => ?_⟩
  · rw [← form_projection_of_mem S W hB, h, form_zero_right]
  · rw [form_zero_right, h B hB]

omit [DecidableEq n] in
/-- An observable that is orthogonal to a family for the form is orthogonal to its span. -/
theorem form_eq_zero_of_span {ι : Type*} {M : ι → Matrix n n ℂ} {A : Matrix n n ℂ}
    (h : ∀ u, S.form (M u) A = 0) {B : Matrix n n ℂ}
    (hB : B ∈ Submodule.span ℂ (Set.range M)) : S.form B A = 0 := by
  induction hB using Submodule.span_induction with
  | mem B hB => obtain ⟨u, rfl⟩ := hB; exact h u
  | zero => simp [form]
  | add B C _ _ hB hC => rw [form_add_left, hB, hC, add_zero]
  | smul c B _ hB => rw [form_smul_left, hB, mul_zero]

/-- An observable has no projection onto the span of a family exactly when it is orthogonal
to every member of the family for the form. -/
theorem projection_span_eq_zero_iff {ι : Type*} (M : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    S.projection (Submodule.span ℂ (Set.range M)) A = 0 ↔ ∀ u, S.form (M u) A = 0 := by
  rw [projection_eq_zero_iff]
  exact ⟨fun h u => h _ (Submodule.subset_span ⟨u, rfl⟩),
    fun h B hB => S.form_eq_zero_of_span h hB⟩

/-- The projection onto the span of a family is the only observable of the span that has the
same form with every member of the family. -/
theorem projection_span_eq_of_form {ι : Type*} (M : ι → Matrix n n ℂ) {A C : Matrix n n ℂ}
    (hC : C ∈ Submodule.span ℂ (Set.range M)) (h : ∀ u, S.form (M u) C = S.form (M u) A) :
    S.projection (Submodule.span ℂ (Set.range M)) A = C := by
  refine S.projection_eq_of_form _ hC fun B hB => ?_
  have h0 : S.form B (C - A) = 0 :=
    S.form_eq_zero_of_span (fun u => by rw [form_sub_right, h u, sub_self]) hB
  rwa [form_sub_right, sub_eq_zero] at h0

/-- The projection onto the span of a finite family of observables that are orthogonal for
the form: each member is weighted by the form of the member with the observable, divided by
the form of the member with itself. A zero member contributes nothing. -/
theorem projection_span_of_orthogonal {ι : Type*} [Fintype ι] (M : ι → Matrix n n ℂ)
    (horth : ∀ u v, u ≠ v → S.form (M u) (M v) = 0) (A : Matrix n n ℂ) :
    S.projection (Submodule.span ℂ (Set.range M)) A =
      ∑ u, (S.form (M u) A / S.form (M u) (M u)) • M u := by
  classical
  refine S.projection_span_eq_of_form M (Submodule.sum_mem _ fun u _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)) fun v => ?_
  have hsum : S.form (M v) (∑ u, (S.form (M u) A / S.form (M u) (M u)) • M u) =
      ∑ u, S.form (M u) A / S.form (M u) (M u) * S.form (M v) (M u) := by
    rw [form_sum_right]
    exact Finset.sum_congr rfl fun u _ => S.form_smul_right _ _ _
  rw [hsum, Finset.sum_eq_single v (fun u _ huv => by rw [horth v u (Ne.symm huv), mul_zero])
    (fun h => absurd (Finset.mem_univ v) h)]
  by_cases hv : M v = 0
  · simp [hv, form]
  · exact div_mul_cancel₀ _ (mt (S.form_self_eq_zero_iff _).mp hv)

/-- The projection of an observable is characterized by lying in the subspace and having
the same form with every observable of the subspace. -/
theorem projection_eq_iff {A C : Matrix n n ℂ} :
    S.projection W A = C ↔ C ∈ W ∧ ∀ B ∈ W, S.form B C = S.form B A :=
  ⟨fun h => h ▸ ⟨S.projection_mem W A, fun _ hB => S.form_projection_of_mem W hB A⟩,
    fun h => S.projection_eq_of_form W h.1 h.2⟩

/-- Projecting onto a larger subspace first does not change the projection onto a smaller
one. -/
theorem projection_projection_of_le {W W' : Submodule ℂ (Matrix n n ℂ)} (h : W ≤ W')
    (A : Matrix n n ℂ) : S.projection W (S.projection W' A) = S.projection W A :=
  S.projection_eq_of_form W (S.projection_mem W A) fun B hB => by
    rw [S.form_projection_of_mem W hB, S.form_projection_of_mem W' (h hB)]

/-- A map that is symmetric for the form and idempotent is the projection onto its
range. -/
theorem projection_range_of_symm_idem (E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hs : ∀ A B, S.form (E A) B = S.form A (E B)) (hi : ∀ A, E (E A) = E A) :
    S.projection (LinearMap.range E) = E := by
  refine LinearMap.ext fun A =>
    S.projection_eq_of_form _ (LinearMap.mem_range_self _ A) ?_
  rintro _ ⟨B, rfl⟩
  rw [hs, hi, ← hs]

/-- The projection onto the multiples of the identity is the expectation map of the
state. -/
theorem projection_span_one_eq_expectation :
    S.projection (Submodule.span ℂ {(1 : Matrix n n ℂ)}) =
      FiniteDephasingSchedule.expectation S :=
  LinearMap.ext fun A => by
    rw [projection_span_one, FiniteDephasingSchedule.expectation_apply]

/-- The projection of a projection has no hidden part. -/
theorem hidden_projection (A : Matrix n n ℂ) : S.hidden W (S.projection W A) = 0 :=
  S.hidden_of_mem W (S.projection_mem W A)

/-- The observables without projection are exactly the hidden parts. -/
theorem ker_projection : LinearMap.ker (S.projection W) = LinearMap.range (S.hidden W) := by
  ext A
  constructor
  · intro h
    refine ⟨A, ?_⟩
    rw [hidden_apply, LinearMap.mem_ker.mp h, sub_zero]
  · rintro ⟨B, rfl⟩
    exact S.projection_hidden W B

/-- The dimensions of a subspace and of the observables without projection onto it add up
to the dimension of all observables. -/
theorem finrank_add_finrank_ker_projection :
    Module.finrank ℂ W + Module.finrank ℂ (LinearMap.ker (S.projection W)) =
      Module.finrank ℂ (Matrix n n ℂ) := by
  have h := (S.projection W).finrank_range_add_finrank_ker
  rwa [range_projection] at h

end Form

section Sectors
variable (W : Submodule ℂ (Matrix n n ℂ))

/-- The hidden part is symmetric for the form. -/
theorem form_hidden_symm (A B : Matrix n n ℂ) :
    S.form (S.hidden W A) B = S.form A (S.hidden W B) := by
  rw [hidden_apply, hidden_apply, form_sub_left, form_sub_right, form_projection]

/-- The projection onto a subspace and its hidden part are a pair of sectors of the
state: sector `0` is the projection and sector `1` is the hidden part. -/
def visibleSectors : FiniteKMSSectors.Sectors S (Fin 2) where
  P := ![S.projection W, S.hidden W]
  symm k A B := by
    fin_cases k
    · exact S.form_projection W A B
    · exact S.form_hidden_symm W A B
  orth j k hjk A := by
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact S.projection_hidden W A
    · exact S.hidden_projection W A
    · exact absurd rfl hjk
  complete A := by
    rw [Fin.sum_univ_two]
    exact S.projection_add_hidden W A

variable {S} in
/-- Every sector map is the projection onto its range. -/
theorem _root_.SKEFTHawking.FiniteKMSSectors.Sectors.P_eq_projection {κ : Type*} [Fintype κ]
    (T : FiniteKMSSectors.Sectors S κ) (k : κ) :
    T.P k = S.projection (LinearMap.range (T.P k)) :=
  (S.projection_range_of_symm_idem (T.P k) (T.symm k) (T.idem k)).symm

variable {S} in
/-- The dephasing map of a state is the projection onto its range. -/
theorem _root_.SKEFTHawking.FiniteDephasingSchedule.Dephasing.D_eq_projection
    (T : FiniteDephasingSchedule.Dephasing S) :
    T.D = S.projection (LinearMap.range T.D) :=
  (S.projection_range_of_symm_idem T.D T.pair.form_symm T.idem).symm

end Sectors

section Compression
variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}
variable (hK : K.PosSemidef) (hKM : K = S.formKernel M)
variable (Ψ Φ : Module.End ℂ (Matrix n n ℂ))

omit [Fintype ι] in
/-- A map followed by the projection onto the span keeps the observables in their span. -/
theorem projection_comp_mem_span (u : ι) :
    ((S.projection (Submodule.span ℂ (Set.range M))).comp Ψ) (M u) ∈
      Submodule.span ℂ (Set.range M) :=
  S.projection_mem (Submodule.span ℂ (Set.range M)) (Ψ (M u))

/-- The compression of a Heisenberg map to the reconstructed space of a form kernel: apply
the map, then project back onto the span of the observables. It is defined for every map and
is linear in the map. -/
def compression : Module.End ℂ (Matrix n n ℂ) →ₗ[ℂ] Module.End ℂ (Space K hK) where
  toFun Ψ := S.transfer hK hKM ((S.projection (Submodule.span ℂ (Set.range M))).comp Ψ)
    (S.projection_comp_mem_span Ψ)
  map_add' Ψ Φ := by
    refine LinearMap.ext fun z => S.coordinates_injective hK hKM ?_
    simp only [LinearMap.add_apply, map_add, coordinates_transfer, LinearMap.comp_apply]
  map_smul' c Ψ := by
    refine LinearMap.ext fun z => S.coordinates_injective hK hKM ?_
    simp only [LinearMap.smul_apply, map_smul, coordinates_transfer, LinearMap.comp_apply,
      RingHom.id_apply]

/-- In coordinates the compression applies the map and projects onto the span. -/
theorem coordinates_compression (z : Space K hK) :
    S.coordinates hK hKM (S.compression hK hKM Ψ z) =
      S.projection (Submodule.span ℂ (Set.range M)) (Ψ (S.coordinates hK hKM z)) :=
  S.coordinates_transfer hK hKM (S.projection_comp_mem_span Ψ) z

/-- For a map that keeps the observables in their span the compression is the transfer. -/
theorem compression_eq_transfer (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M)) :
    S.compression hK hKM Ψ = S.transfer hK hKM Ψ hΨ := by
  refine LinearMap.ext fun z => S.coordinates_injective hK hKM ?_
  rw [coordinates_compression, coordinates_transfer]
  exact S.projection_of_mem _ ((preserves_iff_generators M Ψ).mpr hΨ _
    (S.coordinates_mem_span hK hKM z))

/-- The matrix element of the compression is the form with the map inserted. No projection
appears, because the left observable lies in the span. -/
theorem inner_compression (z w : Space K hK) :
    ⟪z, S.compression hK hKM Ψ w⟫_ℂ =
      S.form (S.coordinates hK hKM z) (Ψ (S.coordinates hK hKM w)) := by
  rw [← S.form_coordinates hK hKM, coordinates_compression,
    form_projection_of_mem S _ (S.coordinates_mem_span hK hKM z)]

/-- The matrix element with the compression on the left is the form with the map applied to
the left observable. -/
theorem inner_compression_left (z w : Space K hK) :
    ⟪S.compression hK hKM Ψ z, w⟫_ℂ =
      S.form (Ψ (S.coordinates hK hKM z)) (S.coordinates hK hKM w) := by
  rw [← S.form_coordinates hK hKM, coordinates_compression,
    form_projection_left_of_mem S _ (S.coordinates_mem_span hK hKM w)]

/-- Two maps that are adjoint for the form on the span have adjoint compressions. -/
theorem inner_compression_comm
    (h : ∀ A ∈ Submodule.span ℂ (Set.range M), ∀ B ∈ Submodule.span ℂ (Set.range M),
      S.form (Φ A) B = S.form A (Ψ B)) (z w : Space K hK) :
    ⟪S.compression hK hKM Φ z, w⟫_ℂ = ⟪z, S.compression hK hKM Ψ w⟫_ℂ := by
  rw [inner_compression_left, inner_compression]
  exact h _ (S.coordinates_mem_span hK hKM z) _ (S.coordinates_mem_span hK hKM w)

/-- The compression is symmetric exactly when the map is symmetric for the form on the
span. -/
theorem compression_isSymmetric_iff :
    (S.compression hK hKM Ψ).IsSymmetric ↔
      ∀ A ∈ Submodule.span ℂ (Set.range M), ∀ B ∈ Submodule.span ℂ (Set.range M),
        S.form (Ψ A) B = S.form A (Ψ B) := by
  constructor
  · intro hs A hA B hB
    rw [← S.range_coordinates hK hKM] at hA hB
    obtain ⟨z, rfl⟩ := hA
    obtain ⟨w, rfl⟩ := hB
    rw [← inner_compression_left, ← inner_compression]
    exact hs z w
  · exact fun h z w => S.inner_compression_comm hK hKM Ψ Ψ h z w

omit [Fintype ι] in
/-- Projecting after the map does not change the inserted kernel. -/
theorem insertedKernel_projection :
    S.insertedKernel M ((S.projection (Submodule.span ℂ (Set.range M))).comp Ψ) =
      S.insertedKernel M Ψ := by
  ext u v
  exact S.form_projection_of_mem (Submodule.span ℂ (Set.range M))
    (Submodule.subset_span (Set.mem_range_self u)) (Ψ (M v))

/-- The inserted kernel of any map is Hermitian exactly when its compression is
symmetric. -/
theorem insertedKernel_isHermitian_iff_compression :
    (S.insertedKernel M Ψ).IsHermitian ↔ (S.compression hK hKM Ψ).IsSymmetric := by
  rw [← insertedKernel_projection]
  exact S.insertedKernel_isHermitian_iff hK hKM (S.projection_comp_mem_span Ψ)

/-- The inserted kernel of any map is positive semidefinite exactly when its compression is
positive. -/
theorem insertedKernel_posSemidef_iff_compression :
    (S.insertedKernel M Ψ).PosSemidef ↔ (S.compression hK hKM Ψ).IsPositive := by
  rw [← insertedKernel_projection]
  exact S.insertedKernel_posSemidef_iff hK hKM (S.projection_comp_mem_span Ψ)

/-- The compression vanishes exactly when the inserted kernel vanishes. -/
theorem compression_eq_zero_iff :
    S.compression hK hKM Ψ = 0 ↔ S.insertedKernel M Ψ = 0 := by
  classical
  constructor
  · intro h
    ext u v
    have h1 := S.inner_compression hK hKM Ψ (FinitePositiveKernel.feature K hK u)
      (FinitePositiveKernel.feature K hK v)
    rw [h, LinearMap.zero_apply, inner_zero_right, coordinates_feature,
      coordinates_feature] at h1
    exact h1.symm
  · intro h
    refine LinearMap.ext fun z => S.coordinates_injective hK hKM ?_
    obtain ⟨c, rfl⟩ := mk_surjective _ _ z
    rw [coordinates_compression, coordinates_mk, LinearMap.zero_apply, map_zero, map_sum,
      map_sum]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [map_smul, map_smul, (S.projection_span_eq_zero_iff M _).mpr fun u =>
      congrFun (congrFun h u) v, smul_zero]

/-- Two maps have the same compression exactly when they have the same inserted kernel. -/
theorem compression_eq_iff :
    S.compression hK hKM Ψ = S.compression hK hKM Φ ↔
      S.insertedKernel M Ψ = S.insertedKernel M Φ := by
  rw [← sub_eq_zero, ← map_sub, compression_eq_zero_iff,
    ← sub_eq_zero (a := S.insertedKernel M Ψ)]
  refine Eq.congr ?_ rfl
  ext u v
  simp [insertedKernel, form_sub_right]

/-- The compression of the identity is the identity. -/
theorem compression_one : S.compression hK hKM 1 = 1 := by
  rw [compression_eq_transfer S hK hKM 1 fun u => Submodule.subset_span ⟨u, rfl⟩]
  exact S.transfer_id hK hKM

/-- Composing compressions is compressing with the projection in between. -/
theorem compression_mul :
    S.compression hK hKM Ψ * S.compression hK hKM Φ =
      S.compression hK hKM (Ψ * S.projection (Submodule.span ℂ (Set.range M)) * Φ) := by
  refine LinearMap.ext fun z => S.coordinates_injective hK hKM ?_
  rw [mul_apply_eq_comp, coordinates_compression, coordinates_compression,
    coordinates_compression]
  rfl

/-- A projection before the map is not seen by the compression. -/
theorem compression_mul_projection :
    S.compression hK hKM (Ψ * S.projection (Submodule.span ℂ (Set.range M))) =
      S.compression hK hKM Ψ := by
  have h := S.compression_mul hK hKM Ψ 1
  rwa [compression_one, mul_one, mul_one, eq_comm] at h

/-- A projection after the map is not seen by the compression. -/
theorem compression_projection_mul :
    S.compression hK hKM (S.projection (Submodule.span ℂ (Set.range M)) * Ψ) =
      S.compression hK hKM Ψ := by
  have h := S.compression_mul hK hKM 1 Ψ
  rwa [compression_one, one_mul, one_mul, eq_comm] at h

/-- The compression does not see a map that starts with the hidden part. -/
theorem compression_mul_hidden :
    S.compression hK hKM (Ψ * S.hidden (Submodule.span ℂ (Set.range M))) = 0 := by
  rw [hidden, mul_sub, map_sub, compression_mul_projection]
  exact sub_self _

/-- The compression of a composition is the composition of the compressions plus the
compression of the path through the hidden part. -/
theorem compression_mul_eq_add :
    S.compression hK hKM (Ψ * Φ) =
      S.compression hK hKM Ψ * S.compression hK hKM Φ +
        S.compression hK hKM (Ψ * S.hidden (Submodule.span ℂ (Set.range M)) * Φ) := by
  rw [compression_mul, ← map_add, hidden, mul_sub, sub_mul, add_sub_cancel]
  rfl

/-- When the map applied first, the right factor, keeps the observables in their span, the
compression of the composition is the composition of the compressions. -/
theorem compression_mul_of_mem (hΦ : ∀ u, Φ (M u) ∈ Submodule.span ℂ (Set.range M)) :
    S.compression hK hKM (Ψ * Φ) = S.compression hK hKM Ψ * S.compression hK hKM Φ := by
  refine LinearMap.ext fun z => S.coordinates_injective hK hKM ?_
  rw [mul_apply_eq_comp, coordinates_compression, coordinates_compression,
    coordinates_compression, mul_apply_eq_comp,
    S.projection_of_mem _ ((preserves_iff_generators M Φ).mpr hΦ _
      (S.coordinates_mem_span hK hKM z))]

/-- The squared norm of the compression and the form of the hidden part of the image add
up to the form of the image. -/
theorem norm_sq_compression_add (z : Space K hK) :
    ‖S.compression hK hKM Ψ z‖ ^ 2 +
        (S.form (S.hidden (Submodule.span ℂ (Set.range M)) (Ψ (S.coordinates hK hKM z)))
          (S.hidden (Submodule.span ℂ (Set.range M)) (Ψ (S.coordinates hK hKM z)))).re =
      (S.form (Ψ (S.coordinates hK hKM z)) (Ψ (S.coordinates hK hKM z))).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← S.form_coordinates hK hKM, coordinates_compression,
    S.form_self_eq_add (Submodule.span ℂ (Set.range M)) (Ψ _), Complex.add_re]
  rfl

/-- A map that does not increase the form on the span has a contractive compression. -/
theorem norm_compression_le
    (hc : ∀ A ∈ Submodule.span ℂ (Set.range M), (S.form (Ψ A) (Ψ A)).re ≤ (S.form A A).re)
    (z : Space K hK) : ‖S.compression hK hKM Ψ z‖ ≤ ‖z‖ :=
  S.norm_transfer_le hK hKM (S.projection_comp_mem_span Ψ)
    (fun A hA => (S.form_projection_self_le _ (Ψ A)).trans (hc A hA)) z

/-- For a map that preserves the form of an observable of the span, the compression keeps
the norm of its class exactly when the image stays in the span. -/
theorem norm_compression_eq_iff (z : Space K hK)
    (hz : S.form (Ψ (S.coordinates hK hKM z)) (Ψ (S.coordinates hK hKM z)) =
      S.form (S.coordinates hK hKM z) (S.coordinates hK hKM z)) :
    ‖S.compression hK hKM Ψ z‖ = ‖z‖ ↔
      Ψ (S.coordinates hK hKM z) ∈ Submodule.span ℂ (Set.range M) := by
  have h1 := S.norm_sq_compression_add hK hKM Ψ z
  have h4 := norm_sq_eq_re_inner (𝕜 := ℂ) z
  rw [← S.form_coordinates hK hKM] at h4
  rw [hz] at h1
  have hn := S.form_self_nonneg
    (S.hidden (Submodule.span ℂ (Set.range M)) (Ψ (S.coordinates hK hKM z)))
  rw [← S.hidden_eq_zero_iff, ← S.form_self_eq_zero_iff, ← sq_eq_sq₀ (norm_nonneg _)
    (norm_nonneg _)]
  have him := (Complex.le_def.mp hn).2
  constructor
  · intro h
    apply Complex.ext
    · change (S.form _ _).re = 0
      change _ = (S.form _ _).re at h4
      linarith
    · exact him.symm
  · intro h
    rw [h, Complex.zero_re, add_zero] at h1
    rw [h1]
    exact h4.symm

/-- The compression is the only operator on the reconstructed space that in coordinates
applies the map and projects onto the span. -/
theorem compression_unique (T : Module.End ℂ (Space K hK))
    (h : ∀ z, S.coordinates hK hKM (T z) =
      S.projection (Submodule.span ℂ (Set.range M)) (Ψ (S.coordinates hK hKM z))) :
    T = S.compression hK hKM Ψ :=
  LinearMap.ext fun z => S.coordinates_injective hK hKM (by rw [h, coordinates_compression])

/-- The compression sends the class of coefficients `c` to the class of any coefficients
whose combination of observables is the projection of the image of the combination of
`c`. -/
theorem compression_mk (c d : Coefficients hK)
    (hcd : ∑ u, (d : ι → ℂ) u • M u =
      S.projection (Submodule.span ℂ (Set.range M)) (Ψ (∑ u, (c : ι → ℂ) u • M u))) :
    S.compression hK hKM Ψ (FinitePositiveKernel.mk K hK c) =
      FinitePositiveKernel.mk K hK d := by
  apply S.coordinates_injective hK hKM
  rw [coordinates_compression, coordinates_mk, coordinates_mk, hcd]

/-- The pairing of coefficients in the inserted kernel of any map is the matrix element of
its compression between their classes. -/
theorem pairing_insertedKernel_compression (x y : Coefficients hK) :
    pairing (S.insertedKernel M Ψ) x y =
      ⟪FinitePositiveKernel.mk K hK x,
        S.compression hK hKM Ψ (FinitePositiveKernel.mk K hK y)⟫_ℂ := by
  rw [← S.insertedKernel_projection Ψ]
  exact S.pairing_insertedKernel hK hKM (S.projection_comp_mem_span Ψ) x y

/-- The inner product of two compressions and the form of the hidden parts of the two
images add up to the form of the images. -/
theorem inner_compression_compression (z w : Space K hK) :
    ⟪S.compression hK hKM Ψ z, S.compression hK hKM Φ w⟫_ℂ +
        S.form (S.hidden (Submodule.span ℂ (Set.range M)) (Ψ (S.coordinates hK hKM z)))
          (S.hidden (Submodule.span ℂ (Set.range M)) (Φ (S.coordinates hK hKM w))) =
      S.form (Ψ (S.coordinates hK hKM z)) (Φ (S.coordinates hK hKM w)) := by
  rw [← S.form_coordinates hK hKM, coordinates_compression, coordinates_compression,
    form_hidden, add_sub_cancel]

/-- A map that fixes every observable of the family compresses to the identity. -/
theorem compression_eq_one_of_fixed (h : ∀ u, Ψ (M u) = M u) :
    S.compression hK hKM Ψ = 1 := by
  rw [← S.compression_one hK hKM, compression_eq_iff]
  ext u v
  simp [insertedKernel, h]

/-- A composition whose first map, the right factor, sends every observable of the family
to zero compresses to zero. -/
theorem compression_mul_eq_zero (h : ∀ u, Φ (M u) = 0) :
    S.compression hK hKM (Ψ * Φ) = 0 := by
  rw [compression_eq_zero_iff]
  ext u v
  simp [insertedKernel, h, form_zero_right]

/-- The compression of a composition is the composition of the compressions exactly when
the inserted kernel of the path through the hidden part vanishes. -/
theorem compression_mul_eq_iff :
    S.compression hK hKM (Ψ * Φ) = S.compression hK hKM Ψ * S.compression hK hKM Φ ↔
      S.insertedKernel M (Ψ * S.hidden (Submodule.span ℂ (Set.range M)) * Φ) = 0 := by
  rw [compression_mul_eq_add, add_eq_left, compression_eq_zero_iff]

/-- A polynomial in the map that sends every observable of the family to zero gives a
linear recurrence for the compressed powers, with the coefficients of the polynomial. -/
theorem compression_pow_recurrence (q : Polynomial ℂ)
    (h : ∀ u, Polynomial.aeval Ψ q (M u) = 0) (k : ℕ) :
    ∑ i ∈ Finset.range (q.natDegree + 1),
      q.coeff i • S.compression hK hKM (Ψ ^ (k + i)) = 0 := by
  have h0 := S.compression_mul_eq_zero hK hKM (Ψ ^ k) (Polynomial.aeval Ψ q) h
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, map_sum] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, map_smul, pow_add]

/-- The compression is positive exactly when it is symmetric and the form of every
observable of the span with its image is nonnegative. -/
theorem compression_isPositive_iff :
    (S.compression hK hKM Ψ).IsPositive ↔
      (S.compression hK hKM Ψ).IsSymmetric ∧
        ∀ A ∈ Submodule.span ℂ (Set.range M), 0 ≤ S.form A (Ψ A) := by
  rw [LinearMap.isPositive_iff]
  refine and_congr_right fun hs => ?_
  constructor
  · intro h A hA
    rw [← S.range_coordinates hK hKM] at hA
    obtain ⟨z, rfl⟩ := hA
    rw [← inner_compression]
    have := h z
    rwa [hs] at this
  · intro h z
    rw [hs, inner_compression]
    exact h _ (S.coordinates_mem_span hK hKM z)

/-- The compression moves the class of an observable of the span to the class of the
projection of its image. -/
theorem compression_vector (A : Matrix n n ℂ) (hA : A ∈ Submodule.span ℂ (Set.range M)) :
    S.compression hK hKM Ψ (S.vector hK hKM A hA) =
      S.vector hK hKM (S.projection (Submodule.span ℂ (Set.range M)) (Ψ A))
        (S.projection_mem _ _) := by
  apply S.coordinates_injective hK hKM
  rw [coordinates_compression, coordinates_vector, coordinates_vector]

/-- Two maps that are adjoint for the form on the span have compressions that are adjoint
operators. -/
theorem adjoint_compression
    (h : ∀ A ∈ Submodule.span ℂ (Set.range M), ∀ B ∈ Submodule.span ℂ (Set.range M),
      S.form (Φ A) B = S.form A (Ψ B)) :
    LinearMap.adjoint (S.compression hK hKM Ψ) = S.compression hK hKM Φ :=
  ((LinearMap.eq_adjoint_iff _ _).mpr (S.inner_compression_comm hK hKM Ψ Φ h)).symm

/-- The compressions of two maps are adjoint operators exactly when the maps are adjoint
for the form on the span. -/
theorem adjoint_compression_iff :
    LinearMap.adjoint (S.compression hK hKM Ψ) = S.compression hK hKM Φ ↔
      ∀ A ∈ Submodule.span ℂ (Set.range M), ∀ B ∈ Submodule.span ℂ (Set.range M),
        S.form (Φ A) B = S.form A (Ψ B) := by
  refine ⟨fun h A hA B hB => ?_, S.adjoint_compression hK hKM Ψ Φ⟩
  rw [← S.range_coordinates hK hKM] at hA hB
  obtain ⟨z, rfl⟩ := hA
  obtain ⟨w, rfl⟩ := hB
  rw [← inner_compression_left, ← inner_compression, ← h, LinearMap.adjoint_inner_left]

/-- The memory equation of the compressed powers of a map: the compression of `k + 1` steps
is one compressed step after the compression of `k` steps, plus the memory kernels acting
on the compressions of fewer steps. The initial hidden part does not appear, because the
reconstructed space has none. -/
theorem compression_pow_succ (k : ℕ) :
    S.compression hK hKM (Ψ ^ (k + 1)) =
      S.compression hK hKM Ψ * S.compression hK hKM (Ψ ^ k) +
        ∑ j ∈ Finset.range k,
          S.compression hK hKM
              (memoryKernel Ψ (S.projection (Submodule.span ℂ (Set.range M))) (k - 1 - j)) *
            S.compression hK hKM (Ψ ^ j) := by
  have hmul : ∀ X Y : Module.End ℂ (Matrix n n ℂ),
      S.compression hK hKM (X * (S.projection (Submodule.span ℂ (Set.range M)) * Y)) =
        S.compression hK hKM X * S.compression hK hKM Y :=
    fun X Y => by rw [compression_mul, mul_assoc]
  have h := congrArg (S.compression hK hKM)
    (visible_mul_pow_succ Ψ (S.projection (Submodule.span ℂ (Set.range M))) k)
  rw [compression_projection_mul, map_add, map_add, map_sum, mul_assoc _ Ψ,
    compression_projection_mul, hmul] at h
  rw [h, show (1 : Module.End ℂ (Matrix n n ℂ)) -
      S.projection (Submodule.span ℂ (Set.range M)) = S.hidden _ from rfl,
    compression_mul_hidden, add_zero]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => hmul _ _)

/-- When the map keeps the observables in their span, the compressed powers are the powers
of the compression. -/
theorem compression_pow_of_mem (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M))
    (k : ℕ) : S.compression hK hKM (Ψ ^ k) = S.compression hK hKM Ψ ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, compression_one]
  | succ k ih => rw [pow_succ, pow_succ, compression_mul_of_mem S hK hKM _ _ hΨ, ih]

/-- When the map keeps the observables in their span, every compressed memory kernel
vanishes. -/
theorem compression_memoryKernel_of_mem
    (hΨ : ∀ u, Ψ (M u) ∈ Submodule.span ℂ (Set.range M)) (k : ℕ) :
    S.compression hK hKM
      (memoryKernel Ψ (S.projection (Submodule.span ℂ (Set.range M))) k) = 0 := by
  rw [← compression_mul_projection, memoryKernel_mul_of_invariant, map_zero]
  exact LinearMap.ext fun A => S.hidden_of_mem _
    ((preserves_iff_generators M Ψ).mpr hΨ _ (S.projection_mem _ A))

/-- Two steps compress to two compressed steps plus the shortest memory kernel. -/
theorem compression_sq :
    S.compression hK hKM (Ψ ^ 2) = S.compression hK hKM Ψ ^ 2 +
      S.compression hK hKM
        (memoryKernel Ψ (S.projection (Submodule.span ℂ (Set.range M))) 0) := by
  rw [compression_pow_succ, Finset.sum_range_one, pow_one, pow_zero, compression_one, mul_one,
    sq]

variable {S} in
/-- The action of a sector-scalar map on the reconstructed space is its compression. -/
theorem _root_.SKEFTHawking.FiniteKMSSectors.Sectors.transfer_eq_compression
    {κ : Type*} [Fintype κ] (T : FiniteKMSSectors.Sectors S κ)
    (hP : ∀ k u, T.P k (M u) ∈ Submodule.span ℂ (Set.range M)) (c : κ → ℂ) :
    T.transfer hK hKM hP c = S.compression hK hKM (T.spectral c) :=
  (S.compression_eq_transfer hK hKM _ _).symm

variable {S} in
/-- The projection onto the classes of the multiples of the identity is the compression of
the expectation map. -/
theorem _root_.SKEFTHawking.FiniteDephasingSchedule.Dephasing.scalarProjection_eq_compression
    (T : FiniteDephasingSchedule.Dephasing S)
    (hE : ∀ u, FiniteDephasingSchedule.expectation S (M u) ∈ Submodule.span ℂ (Set.range M))
    (hD : ∀ u, T.D (M u) ∈ Submodule.span ℂ (Set.range M)) :
    T.scalarProjection hK hKM hE hD =
      S.compression hK hKM (FiniteDephasingSchedule.expectation S) := by
  refine LinearMap.ext fun z => S.coordinates_injective hK hKM ?_
  rw [T.coordinates_scalarProjection, coordinates_compression,
    S.projection_of_mem _ ((preserves_iff_generators M _).mpr hE _
      (S.coordinates_mem_span hK hKM z))]

end Compression

section Isometry
variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}
variable (hK : K.PosSemidef) (hKM : K = S.formKernel M)
variable {S} {C C' : Module.End ℂ (Matrix n n ℂ)}

/-- The compression of the inverse of a form isometry is the adjoint of the compression of
the isometry. -/
theorem FormIsometry.adjoint_compression (h : S.FormIsometry C C') :
    LinearMap.adjoint (S.compression hK hKM C) = S.compression hK hKM C' :=
  S.adjoint_compression hK hKM C C' fun A _ B _ => (h.symm.form_left A B)

/-- The compression of a form isometry is a contraction. -/
theorem FormIsometry.norm_compression_le (h : S.FormIsometry C C') (z : Space K hK) :
    ‖S.compression hK hKM C z‖ ≤ ‖z‖ :=
  S.norm_compression_le hK hKM C (fun A _ => (congrArg Complex.re (h.form A A)).le) z

/-- The compression of a form isometry keeps the norm of a class exactly when the isometry
keeps its observable in the span. -/
theorem FormIsometry.norm_compression_eq_iff (h : S.FormIsometry C C') (z : Space K hK) :
    ‖S.compression hK hKM C z‖ = ‖z‖ ↔
      C (S.coordinates hK hKM z) ∈ Submodule.span ℂ (Set.range M) :=
  S.norm_compression_eq_iff hK hKM C z (h.form _ _)

/-- The compression of a form isometry and the compression of its inverse compose to the
identity minus the compression of the path through the hidden part. -/
theorem FormIsometry.compression_mul_symm (h : S.FormIsometry C C') :
    S.compression hK hKM C * S.compression hK hKM C' =
      1 - S.compression hK hKM (C * S.hidden (Submodule.span ℂ (Set.range M)) * C') := by
  have h1 := S.compression_mul_eq_add hK hKM C C'
  rw [show C * C' = 1 from LinearMap.ext h.right_inv, compression_one] at h1
  rw [h1, add_sub_cancel_right]

/-- For a form isometry the inner product lost by the compression is the form of the
hidden parts of the two images. -/
theorem FormIsometry.inner_sub_compression (h : S.FormIsometry C C') (z w : Space K hK) :
    ⟪z, w⟫_ℂ - ⟪S.compression hK hKM C z, S.compression hK hKM C w⟫_ℂ =
      S.form (S.hidden (Submodule.span ℂ (Set.range M)) (C (S.coordinates hK hKM z)))
        (S.hidden (Submodule.span ℂ (Set.range M)) (C (S.coordinates hK hKM w))) := by
  rw [← S.form_coordinates hK hKM, ← S.form_coordinates hK hKM, coordinates_compression,
    coordinates_compression, form_hidden, h.form]

/-- The identity minus the compression of a form isometry followed by the compression of
its inverse is a positive operator. -/
theorem FormIsometry.isPositive_one_sub (h : S.FormIsometry C C') :
    (1 - S.compression hK hKM C' * S.compression hK hKM C).IsPositive := by
  rw [← h.adjoint_compression hK hKM, LinearMap.isPositive_iff]
  have key : ∀ z w : Space K hK,
      ⟪(1 - LinearMap.adjoint (S.compression hK hKM C) * S.compression hK hKM C) z, w⟫_ℂ =
        S.form (S.hidden (Submodule.span ℂ (Set.range M)) (C (S.coordinates hK hKM z)))
        (S.hidden (Submodule.span ℂ (Set.range M)) (C (S.coordinates hK hKM w))) := by
    intro z w
    rw [LinearMap.sub_apply, inner_sub_left, mul_apply_eq_comp, LinearMap.adjoint_inner_left,
      ← h.inner_sub_compression hK hKM]
    rfl
  refine ⟨fun z w => ?_, fun z => ?_⟩
  · rw [key, ← inner_conj_symm, key, form_conj_symm]
  · rw [key]
    exact S.form_self_nonneg _

/-- The compression of a form isometry followed by the compression of its inverse is the
identity exactly when the isometry keeps the observables in their span. -/
theorem FormIsometry.compression_symm_mul_eq_one_iff (h : S.FormIsometry C C') :
    S.compression hK hKM C' * S.compression hK hKM C = 1 ↔
      ∀ u, C (M u) ∈ Submodule.span ℂ (Set.range M) := by
  classical
  constructor
  · intro he u
    have h1 := h.inner_sub_compression hK hKM (FinitePositiveKernel.feature K hK u)
      (FinitePositiveKernel.feature K hK u)
    rw [← h.adjoint_compression hK hKM] at he
    have h2 : ⟪S.compression hK hKM C (FinitePositiveKernel.feature K hK u),
        S.compression hK hKM C (FinitePositiveKernel.feature K hK u)⟫_ℂ =
        ⟪FinitePositiveKernel.feature K hK u, FinitePositiveKernel.feature K hK u⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right, ← mul_apply_eq_comp, he]
      rfl
    rw [h2, sub_self, coordinates_feature] at h1
    exact (S.hidden_eq_zero_iff _ _).mp ((S.form_self_eq_zero_iff _).mp h1.symm)
  · intro hC
    have h2 := S.compression_mul_of_mem hK hKM C' C hC
    rw [← h2, show C' * C = 1 from LinearMap.ext h.left_inv, compression_one]

end Isometry

end Root

end SKEFTHawking.FiniteKMSGeometry
