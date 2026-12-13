import SKEFTHawking.PinPlusSpectralResponse

/-!
# Reconstructing signed multiplicities from the shifted square

Metlitski, arXiv:1510.05663, Appendix D, equations (D13)–(D16).
Work on an algebraic space of modes stable under the operator and chirality.
For the shifted square we subtract the constant 1/4, leaving D² + D.
The block dimensions, spectral gap (or algebraic span) and antipodal action on each block
are geometric inputs. We do not assume the ranks of the individual branches.
-/

namespace SKEFTHawking.PinPlusSquaredSpectrum

open Module Module.End PinPlusSpectralResponse
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (D : Module.End ℂ V)

def block (n : ℕ) : Submodule ℂ V :=
  eigenspace (D * D + D) (((n : ℂ) + 1) * (n + 2))

/-- Positive root of the shifted square at block n. The first such space vanishes. -/
def pos (n : ℕ) := eigenspace D ((n : ℂ) + 1)

/-- Negative root at block n. -/
def neg (n : ℕ) := eigenspace D (-((n : ℂ) + 2))

/-- Split the quadratic equation by its two distinct roots. -/
theorem split_block (n : ℕ) : block D n = pos D n ⊔ neg D n := by
  apply le_antisymm
  · intro v hv
    rw [block, mem_eigenspace_iff, LinearMap.add_apply, Module.End.mul_apply] at hv
    have hp : D v + ((n : ℂ) + 2) • v ∈ pos D n := by
      rw [pos, mem_eigenspace_iff, map_add, map_smul, show D (D v) = _ from
        (eq_sub_of_add_eq hv)]
      module
    have hm : ((n : ℂ) + 1) • v - D v ∈ neg D n := by
      rw [neg, mem_eigenspace_iff, map_sub, map_smul, show D (D v) = _ from
        (eq_sub_of_add_eq hv)]
      module
    have hne : (2 * (n : ℂ) + 3) ≠ 0 := by
      exact_mod_cast (by omega : 2 * n + 3 ≠ 0)
    have hs := Submodule.add_mem_sup hp hm
    rw [show D v + ((n : ℂ) + 2) • v + (((n : ℂ) + 1) • v - D v) =
      (2 * (n : ℂ) + 3) • v by module] at hs
    simpa [smul_smul, hne] using (pos D n ⊔ neg D n).smul_mem (2 * (n : ℂ) + 3)⁻¹ hs
  · apply sup_le
    · intro v hv
      rw [pos, mem_eigenspace_iff] at hv
      rw [block, mem_eigenspace_iff, LinearMap.add_apply, Module.End.mul_apply, hv, map_smul, hv]
      module
    · intro v hv
      rw [neg, mem_eigenspace_iff] at hv
      rw [block, mem_eigenspace_iff, LinearMap.add_apply, Module.End.mul_apply, hv, map_smul, hv]
      module

theorem rank_split (n : ℕ) (h : Module.Finite ℂ (block D n)) :
    finrank ℂ (block D n) = finrank ℂ (pos D n) + finrank ℂ (neg D n) := by
  haveI := Submodule.finiteDimensional_of_le
    (show pos D n ≤ block D n by rw [split_block]; exact le_sup_left)
  haveI := Submodule.finiteDimensional_of_le
    (show neg D n ≤ block D n by rw [split_block]; exact le_sup_right)
  have hd : Disjoint (pos D n) (neg D n) := by
    apply D.eigenspaces_iSupIndep.pairwiseDisjoint
    intro he
    have hh : 2 * (n : ℂ) + 3 = 0 := by linear_combination he
    exact (by omega : 2 * n + 3 ≠ 0) (by exact_mod_cast hh)
  rw [split_block, ← Submodule.finrank_sup_add_finrank_inf_eq, hd.eq_bot]
  simp

variable (J : V ≃ₗ[ℂ] V) (hJ : ∀ v, D (J v) = - J (D v))

include hJ in
theorem pair (a : ℂ) :
    Submodule.map (J : V →ₗ[ℂ] V) (eigenspace D a) = eigenspace D (-a) := by
  ext v
  rw [Submodule.mem_map, mem_eigenspace_iff]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [mem_eigenspace_iff] at hx
    change D (J x) = -a • J x
    rw [hJ, hx, map_smul, neg_smul]
  · intro hv
    obtain ⟨x,rfl⟩ := J.surjective v
    refine ⟨x, mem_eigenspace_iff.mpr (J.injective ?_), rfl⟩
    rw [hJ, neg_smul, neg_inj] at hv
    rw [map_smul, hv]

include hJ in
theorem pair_rank (n : ℕ) : finrank ℂ (pos D (n + 1)) = finrank ℂ (neg D n) := by
  have he := J.finrank_map_eq (eigenspace D ((n : ℂ) + 2))
  rw [pair D J hJ] at he
  rw [pos, neg, Nat.cast_add, Nat.cast_one, show (n : ℂ) + 1 + 1 = n + 2 by ring]
  exact he.symm

include hJ in
/-- Chirality sends the putative +1 eigenspace into the kernel of D² + D. -/
theorem no_first_positive (gap : Function.Injective (D * D + D)) : pos D 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  simp only [pos, mem_eigenspace_iff, Nat.cast_zero, zero_add, one_smul] at hv
  rw [Submodule.mem_bot]
  apply J.injective
  rw [map_zero]
  apply gap
  rw [map_zero, LinearMap.add_apply, Module.End.mul_apply, hJ, hv, map_neg, hJ, hv]
  simp

/-- Algebraic coverage by the squared blocks excludes a zero eigenvalue of D² + D.
Here the space consists of finite sums of modes. -/
theorem gap_of_span (span : (⨆ n, block D n) = ⊤) : Function.Injective (D * D + D) := by
  rw [← LinearMap.ker_eq_bot, ← eigenspace_zero]
  let S : Set ℂ := Set.range (fun n : ℕ ↦ ((n : ℂ) + 1) * (n + 2))
  have hz : (0 : ℂ) ∉ S := by
    rintro ⟨n,hn⟩
    change ((n : ℂ) + 1) * (n + 2) = 0 at hn
    have hp : ((n : ℂ) + 1) * (n + 2) ≠ 0 := by
      exact_mod_cast (by positivity : (n + 1) * (n + 2) ≠ 0)
    exact hp hn
  have hd := (D * D + D).eigenspaces_iSupIndep.disjoint_biSup hz
  have ht : (⨆ μ ∈ S, (D * D + D).eigenspace μ) = ⊤ := by
    apply top_unique
    rw [← span]
    exact iSup_le fun n ↦ le_iSup₂_of_le _ (Set.mem_range_self n) le_rfl
  rw [ht] at hd
  simpa using hd

include hJ in
/-- Algebraic modes are exhausted by the paired branches if the squared blocks span. -/
theorem branches_span (span : (⨆ n, block D n) = ⊤) :
    (⨆ n, pos D (n + 1) ⊔ neg D n) = ⊤ := by
  apply top_unique
  rw [← span]
  apply iSup_le
  intro n
  rw [split_block]
  apply sup_le
  · cases n with
    | zero => rw [no_first_positive D J hJ (gap_of_span D span)]; exact bot_le
    | succ n => exact le_iSup_of_le n le_sup_left
  · exact le_iSup_of_le n le_sup_right

variable (dims : ∀ n, (finrank ℂ (block D n) : ℝ) =
      2 / 3 * (n + 1 : ℝ) * (n + 2 : ℝ) * (2 * n + 3 : ℝ))

include dims in
/-- Positive block dimensions rule out infinite rank, whose natural finrank would be zero. -/
theorem finite_block (n : ℕ) : Module.Finite ℂ (block D n) := by
  apply Module.finite_of_finrank_pos
  have h : (0 : ℝ) < finrank ℂ (block D n) := by
    rw [dims n]
    positivity
  exact_mod_cast h

include hJ dims in
/-- Recover the negative branch without a separately supplied base multiplicity. -/
theorem neg_rank (gap : Function.Injective (D * D + D)) (n : ℕ) :
    (finrank ℂ (neg D n) : ℝ) = PinPlusSpectralResponse.multiplicity n := by
  induction n with
  | zero =>
    have h := dims 0
    rw [rank_split D 0 (finite_block D dims 0), no_first_positive D J hJ gap] at h
    norm_num [PinPlusSpectralResponse.multiplicity] at h ⊢
    exact h
  | succ n ih =>
    have h := dims (n + 1)
    rw [rank_split D _ (finite_block D dims _), pair_rank D J hJ, Nat.cast_add, ih] at h
    unfold PinPlusSpectralResponse.multiplicity at h ⊢
    push_cast at h ⊢
    linear_combination h

include hJ dims in
/-- The two branches at absolute value n+2 belong to adjacent blocks. -/
theorem paired_ranks (gap : Function.Injective (D * D + D)) (n : ℕ) :
    (finrank ℂ (pos D (n + 1)) : ℝ) = PinPlusSpectralResponse.multiplicity n ∧
    (finrank ℂ (neg D n) : ℝ) = PinPlusSpectralResponse.multiplicity n := by
  rw [pair_rank D J hJ]
  exact ⟨neg_rank D J hJ dims gap n, neg_rank D J hJ dims gap n⟩

/-- A scalar action places all of a subspace in its own sector and none in any other. -/
theorem parity_rank (P : Module.End ℂ V) (U : Submodule ℂ V) (s t : ℂ)
    (h : ∀ v ∈ U, P v = s • v) :
    finrank ℂ (U ⊓ eigenspace P t : Submodule ℂ V) =
      if s = t then finrank ℂ U else 0 := by
  split
  next he =>
    rw [inf_eq_left.mpr (show U ≤ eigenspace P t from fun v hv ↦
      mem_eigenspace_iff.mpr (he ▸ h v hv))]
  next he =>
    have hd : U ⊓ eigenspace P t = ⊥ := by
      apply eq_bot_iff.mpr
      intro v hv
      rw [Submodule.mem_bot]
      by_contra hne
      exact he (smul_left_injective ℂ hne
        ((h v hv.1).symm.trans (mem_eigenspace_iff.mp hv.2)))
    rw [hd, finrank_bot]

include hJ dims in
/-- Select one lift on the original space, taking the positive branch minus the negative
branch. The parity assumption concerns whole squared blocks, before splitting by sign. -/
theorem signed_rank (gap : Function.Injective (D * D + D)) (P : Module.End ℂ V)
    (hP : ∀ n, ∀ v ∈ block D n, P v = (-1 : ℂ)^n • v)
    (l : PinPlusSpectralResponse.Lift) (n : ℕ) :
    (finrank ℂ (pos D (n + 1) ⊓ eigenspace P (-(l.firstSign : ℂ)) : Submodule ℂ V) : ℝ)
      - (finrank ℂ (neg D n ⊓ eigenspace P (-(l.firstSign : ℂ)) : Submodule ℂ V) : ℝ) =
        signedMultiplicity l n := by
  have hp : pos D (n+1) ≤ block D (n+1) := by rw [split_block]; exact le_sup_left
  have hn : neg D n ≤ block D n := by rw [split_block]; exact le_sup_right
  obtain ⟨a,b⟩ := paired_ranks D J hJ dims gap n
  rw [parity_rank P _ ((-1 : ℂ)^(n+1)) _ (fun v hv ↦ hP _ v (hp hv)),
    parity_rank P _ ((-1 : ℂ)^n) _ (fun v hv ↦ hP _ v (hn hv)), signedMultiplicity, pow_succ]
  rcases Nat.even_or_odd n with he | he <;> cases l <;>
    norm_num [Lift.firstSign, he.neg_one_pow, a, b]

end
end SKEFTHawking.PinPlusSquaredSpectrum
