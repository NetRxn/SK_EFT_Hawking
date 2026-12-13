import SKEFTHawking.PinPlusSpinorRestriction
import SKEFTHawking.PinPlusSquaredSpectrum

/-!
# Counting actual polynomial modes on the real sphere

On the algebraic span of restricted solutions and their radial partners it suffices
that one linear operator implements the angular formula on generators. Its well-definedness
on this span is an input. We require no rank, gap, parity or chirality hypotheses.
Completeness in a physical Hilbert space and identification with the intrinsic Dirac
operator and the physical lift are separate questions.
-/

namespace SKEFTHawking.PinPlusSpectralRealization

open Module Module.End PinPlusSpinorTower PinPlusSpinorRestriction PinPlusSpectralResponse
open scoped Topology

noncomputable section

/-- The positive branch is the Clifford multiple of the original solution. -/
def mode (i : Bool × ℕ) : solutions diracMatrices i.2 →ₗ[ℂ] (UnitSphere → Spinor) :=
  if i.1 then radialRestriction diracMatrices i.2 else sphereRestriction diracMatrices i.2

def frequency (i : Bool × ℕ) : ℂ :=
  if i.1 then (i.2 : ℂ) + 2 else -((i.2 : ℂ) + 2)

theorem frequency_injective : Function.Injective frequency := by
  rintro ⟨b,m⟩ ⟨c,n⟩ h
  cases b <;> cases c <;> simp [frequency] at h ⊢
  all_goals first | exact h | (exfalso; apply (by omega : m + n + 4 ≠ 0)
                               exact_mod_cast (show (m : ℂ) + n + 4 = 0 by
                                 first | linear_combination h | linear_combination -h))

/-- Finite sums of the two families, as functions, with pointwise equality. -/
def tower : Submodule ℂ (UnitSphere → Spinor) := ⨆ i, LinearMap.range (mode i)

def embed (i : Bool × ℕ) : solutions diracMatrices i.2 →ₗ[ℂ] tower :=
  (mode i).codRestrict tower fun u ↦
    (le_iSup (fun j ↦ LinearMap.range (mode j)) i) (LinearMap.mem_range_self _ u)

theorem embed_span : (⨆ i, LinearMap.range (embed i)) = ⊤ := by
  apply Submodule.map_injective_of_injective tower.subtype_injective
  rw [Submodule.map_subtype_top, Submodule.map_iSup]
  simp_rw [← LinearMap.range_comp]
  rfl

variable (D : Module.End ℂ tower)

private theorem range_eq (h : ∀ i, LinearMap.range (embed i) ≤ eigenspace D (frequency i))
    (i : Bool × ℕ) : eigenspace D (frequency i) = LinearMap.range (embed i) := by
  refine le_antisymm ?_ (h i)
  let U := ⨆ a ∈ ({frequency i}ᶜ : Set ℂ), eigenspace D a
  have hd : Disjoint (eigenspace D (frequency i)) U :=
    D.eigenspaces_iSupIndep.disjoint_biSup (by simp)
  have ht : ⊤ ≤ LinearMap.range (embed i) ⊔ U := by
    rw [← embed_span]
    refine iSup_le fun j ↦ ?_
    by_cases he : j = i
    · subst j; exact le_sup_left
    · have hn : frequency j ∈ ({frequency i}ᶜ : Set ℂ) :=
        fun e ↦ he (frequency_injective e)
      exact le_sup_of_le_right ((h j).trans (le_iSup₂_of_le _ hn le_rfl))
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (ht (show x ∈ (⊤ : Submodule ℂ tower) from Submodule.mem_top))
  have hz' : z ∈ eigenspace D (frequency i) := by
    simpa using (eigenspace D (frequency i)).sub_mem hx (h i hy)
  rw [Submodule.disjoint_def.mp hd z hz' hz, add_zero]
  exact hy

/-- Compatibility of an operator on sphere functions with the two ambient first-jet
formulas. Neither the eigenvalues nor the action of the antipode are specified here. -/
def ImplementsAngular : Prop :=
  ∀ (n : ℕ) (u : solutions diracMatrices n) (p : UnitSphere),
    let z := coords p
    let j := polynomialJet z n u.val
    (D (embed (false,n) u)).val p = j.angular z ∧
    (D (embed (true,n) u)).val p = (j.radial z).angular z

/-- Every eigenspinor of the given signed frequency in the tower is represented by
one homogeneous solution. -/
theorem eigenspace_eq (h : ImplementsAngular D) (i : Bool × ℕ) :
    Submodule.map tower.subtype (eigenspace D (frequency i)) = LinearMap.range (mode i) := by
  have he : ∀ k, LinearMap.range (embed k) ≤ eigenspace D (frequency k) := by
    rintro ⟨b,n⟩ _ ⟨u,rfl⟩
    apply mem_eigenspace_iff.mpr
    apply Subtype.ext
    funext p
    cases b
    · exact (h n u p).1.trans (angular_pair n u p).1
    · exact (h n u p).2.trans (angular_pair n u p).2
  rw [range_eq D he, ← LinearMap.range_comp]
  rfl

/-- Dimension after selecting a lift by the antipodal pullback on actual functions. -/
def sectorDim (l : PinPlusSpectralResponse.Lift) (U : Submodule ℂ (UnitSphere → Spinor)) : ℝ :=
  (finrank ℂ (U ⊓ eigenspace (LinearMap.funLeft ℂ Spinor antipode)
    (-(l.firstSign : ℂ)) : Submodule ℂ (UnitSphere → Spinor)) : ℝ)

/-- Positive minus negative dimension in the chosen antipodal sector. -/
def imbalance (l : PinPlusSpectralResponse.Lift) (n : ℕ) : ℝ :=
  sectorDim l ((eigenspace D (frequency (true,n))).map tower.subtype) -
    sectorDim l ((eigenspace D (frequency (false,n))).map tower.subtype)

theorem imbalance_eq (h : ImplementsAngular D) (l : PinPlusSpectralResponse.Lift) (n : ℕ) :
    imbalance D l n = signedMultiplicity l n := by
  let P := LinearMap.funLeft ℂ Spinor antipode
  have hp : ∀ v ∈ LinearMap.range (mode (true,n)), P v = (-1 : ℂ)^(n+1) • v := by
    rintro _ ⟨u,rfl⟩
    exact funext (radialRestriction_antipode diracMatrices n u)
  have hm : ∀ v ∈ LinearMap.range (mode (false,n)), P v = (-1 : ℂ)^n • v := by
    rintro _ ⟨u,rfl⟩
    exact funext (sphereRestriction_antipode diracMatrices n u)
  rw [imbalance, eigenspace_eq D h, eigenspace_eq D h, sectorDim, sectorDim,
    PinPlusSquaredSpectrum.parity_rank P _ _ _ hp,
    PinPlusSquaredSpectrum.parity_rank P _ _ _ hm]
  have hp' : Function.Injective (mode (true,n)) := radialRestriction_injective diracMatrices n
  have hm' : Function.Injective (mode (false,n)) := sphereRestriction_injective diracMatrices n
  rw [LinearMap.finrank_range_of_inj hp', LinearMap.finrank_range_of_inj hm',
    signedMultiplicity, multiplicity_eq_finrank diracMatrices n, pow_succ]
  rcases Nat.even_or_odd n with he | he <;> cases l <;>
    norm_num [PinPlusSpectralResponse.Lift.firstSign, he.neg_one_pow]

/-- Unreduced Abel limit on the algebraic tower, in the convention of (D18). -/
theorem tendsto_imbalance (h : ImplementsAngular D) (l : PinPlusSpectralResponse.Lift) :
    Filter.Tendsto (fun r : ℝ ↦ ∑' n : ℕ, imbalance D l n * r ^ (n + 2))
      (𝓝[<] 1) (𝓝 ((l.firstSign : ℝ) / 4)) := by
  simp_rw [imbalance_eq D h]
  exact tendsto_radialSum l

end
end SKEFTHawking.PinPlusSpectralRealization
