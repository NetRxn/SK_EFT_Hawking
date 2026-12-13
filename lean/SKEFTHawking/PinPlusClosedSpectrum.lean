import SKEFTHawking.PinPlusRotationSum
import SKEFTHawking.SpectralResponseBridges

/-!
# Point eigenspaces and signed response of the closed round operator

The closed graph is tested against a dense polynomial core. Each possible
eigenspace in that core is finite-dimensional. Subtracting its orthogonal
projection from a weak eigenvector leaves a vector orthogonal to every
signed polynomial, hence zero. The signed dimensions therefore determine
both the Abel sum and the continued series on this round model.

No comparison with a separately defined intrinsic smooth Dirac operator,
choice of physical lift or bordism invariance is assumed or inferred.
-/

namespace SKEFTHawking.PinPlusPolynomialSpan
open PinPlusSpectralRealization PinPlusAngularOperator PinPlusSymbol PinPlusSymbol.Deck
open PinPlusSpinorRestriction MeasureTheory Module.End
noncomputable section

private def average (l : Sign) : tower →ₗ[ℂ] signedTower l :=
  let A := -(l.firstSign : ℂ) • deckOp
  ((2 : ℂ)⁻¹ • ((1 : Module.End ℂ tower) + A)).codRestrict (signedTower l) fun f ↦ by
    have he : A (A f) = f := by
      apply Subtype.ext
      funext p
      change action l (action l (f.val (antipode (antipode p)))) = f.val p
      rw [show antipode (antipode p) = p by ext <;> simp [antipode]]
      exact (action_twice l) (f.val p)
    have ha : A ((2 : ℂ)⁻¹ • (f + A f)) = (2 : ℂ)⁻¹ • (f + A f) := by
      rw [map_smul,map_add,he,add_comm]
    exact fun p ↦ congrArg (fun x : tower ↦ x.val p) ha

private theorem average_id (l : Sign) (f : signedTower l) : average l f.val = f := by
  apply Subtype.ext
  change (2 : ℂ)⁻¹ • (f.val + (-(l.firstSign : ℂ) • deckOp) f.val) = f.val
  rw [fixed (l := l) f,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]

private theorem average_commute (l : Sign) (f : tower) :
    signedAngular l (average l f) = average l (operator f) := by
  apply Subtype.ext
  let A := -(l.firstSign : ℂ) • deckOp
  change operator ((2 : ℂ)⁻¹ • (f + A f)) = (2 : ℂ)⁻¹ • (operator f + A (operator f))
  have he : operator (A f) = A (operator f) := DFunLike.congr_fun (both_signs l).2.2.2.eq f
  rw [map_smul,map_add,he]

private theorem signed_span (l : Sign) :
    (⨆ i, Module.End.eigenspace (M := ↥(signedTower l)) (signedAngular l) (frequency i)) = ⊤ := by
  apply top_unique
  intro f _
  rw [← average_id l f]
  have hm : f.val ∈ ⨆ i, LinearMap.range (embed i) := by rw [embed_span];trivial
  refine Submodule.iSup_induction (fun i ↦ LinearMap.range (embed i))
    (motive := fun g ↦ average l g ∈ ⨆ i, Module.End.eigenspace (M := ↥(signedTower l)) (signedAngular l) (frequency i))
    hm ?_ ?_ ?_
  · rintro i _ ⟨u,rfl⟩
    apply Submodule.mem_iSup_of_mem i
    have he : operator (embed i u) = frequency i • embed i u := Subtype.ext (angular_mode i u)
    rw [mem_eigenspace_iff,average_commute,he,map_smul]
  · simp
  · intro f g hf hg
    rw [map_add]; exact Submodule.add_mem _ hf hg

abbrev algebraic (l : Sign) (z : ℂ) : Submodule ℂ (signedTower l) :=
  Module.End.eigenspace (M := ↥(signedTower l)) (signedAngular l) z

theorem algebraic_map (l : Sign) (z : ℂ) :
    ((algebraic l z).map (signedTower l).subtype).map tower.subtype =
      (eigenspace operator z).map tower.subtype ⊓ invariantFields (fun _ ↦ action l) := by
  ext f
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have ha := mem_eigenspace_iff.mp (show x ∈ algebraic l z from hx)
    exact ⟨⟨x.val,mem_eigenspace_iff.mpr (congrArg Subtype.val ha),rfl⟩,x.property⟩
  · rintro ⟨⟨x,hx,rfl⟩,hf⟩
    exact ⟨x,⟨⟨x,hf⟩,mem_eigenspace_iff.mpr (Subtype.ext (mem_eigenspace_iff.mp hx)),rfl⟩,rfl⟩

theorem algebraic_finite (l : Sign) (z : ℂ) : Module.Finite ℂ (algebraic l z) := by
  let e := (signedTower l).subtype.comp (algebraic l z).subtype
  have he : ∀ x, e x ∈ eigenspace operator z := fun x ↦
    mem_eigenspace_iff.mpr (congrArg Subtype.val (mem_eigenspace_iff.mp x.property))
  have hf : Module.Finite ℂ ((eigenspace operator z).map tower.subtype) := by
    by_cases hz : z ∈ Set.range frequency
    · obtain ⟨i,rfl⟩ := hz
      rw [eigenspace_eq operator implements]
      letI := Module.Finite.of_injective _ (PinPlusSpinorTower.restrict_injective
        PinPlusSpinorRestriction.diracMatrices i.2)
      infer_instance
    · rw [no_extra hz,Submodule.map_bot]; infer_instance
  let F := (tower.subtype.comp e).codRestrict ((eigenspace operator z).map tower.subtype)
    (fun x ↦ ⟨e x,he x,rfl⟩)
  apply Module.Finite.of_injective F
  intro x y h
  have h' := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext (Subtype.ext h'))

private theorem real_frequency (i : Bool × ℕ) : starRingEnd ℂ (frequency i) = frequency i := by
  have ht : (starRingEnd ℂ) 2 = 2 := by rw [← one_add_one_eq_two, map_add, map_one]
  simp [frequency,apply_ite (starRingEnd ℂ),ht]

private theorem orth_of_freq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v x y : H} {z : ℂ} {i : Bool × ℕ} (hi : frequency i ≠ z)
    (h : inner ℂ (frequency i • v) x = inner ℂ v (z • x))
    (k : inner ℂ (frequency i • v) y = inner ℂ v (z • y)) :
    inner ℂ v (x-y) = 0 := by
  have aux (w : H) (hw : inner ℂ (frequency i • v) w = inner ℂ v (z • w)) :
      inner ℂ v w = 0 := by
    rw [inner_smul_left,inner_smul_right,real_frequency] at hw
    exact (mul_eq_zero.mp (by rw [sub_mul,hw,sub_self] :
      (frequency i - z) * inner ℂ v w = 0)).resolve_left (sub_ne_zero.mpr hi)
  rw [inner_sub_right,aux x h,aux y k,sub_self]

private theorem zero_on_dense {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : V → H} (hj : DenseRange j) (x : H) (h : ∀ v, inner ℂ (j v) x = 0) : x = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact hj.induction_on (p := fun v ↦ inner ℂ v x = 0) x
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) h

private theorem weak_exact (l : Sign) (z : ℂ) (x : sectorSpace l)
    (h : ∀ f : signedTower l, inner ℂ (includeSector l (signedAngular l f)) x =
      inner ℂ (includeSector l f) (z • x)) :
    x ∈ (algebraic l z).map (includeSector l) := by
  let K := (algebraic l z).map (includeSector l)
  letI := algebraic_finite l z
  have hfin : Module.Finite ℂ K := by unfold K; infer_instance
  let y := K.starProjection x
  have hy : y ∈ K := by
    rw [show y = _ from K.starProjection_apply x];exact Subtype.property _
  have hy' : ∀ f : signedTower l, inner ℂ (includeSector l (signedAngular l f)) y =
      inner ℂ (includeSector l f) (z • y) := by
    obtain ⟨g,hg,hyg⟩ := hy
    have he : signedAngular l g = z • g := mem_eigenspace_iff.mp hg
    intro f
    rw [← hyg,← map_smul,← he]
    exact PinPlusRotationSum.symmetric f.val g.val
  have orth : ∀ f : signedTower l, inner ℂ (includeSector l f) (x-y) = 0 := by
    intro f
    have hm : f ∈ ⨆ i, algebraic l (frequency i) := by rw [show _ = ⊤ from signed_span l];trivial
    refine Submodule.iSup_induction (fun i ↦ algebraic l (frequency i))
      (motive := fun g ↦ inner ℂ (includeSector l g) (x-y) = 0) hm ?_ ?_ ?_
    · intro i g hg
      by_cases hi : frequency i = z
      · rw [hi] at hg
        exact (K.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal (K := K) x)
          _ ⟨g,hg,rfl⟩
      have he : signedAngular l g = frequency i • g := mem_eigenspace_iff.mp hg
      apply orth_of_freq (H := ↥(sectorSpace l)) hi
      · simpa only [he,map_smul] using h g
      · simpa only [he,map_smul] using hy' g
    · simp
    · intro u v hu hv
      rw [map_add,inner_add_left,hu,hv,add_zero]
  have hz := zero_on_dense (H := ↥(sectorSpace l)) (includeSector_dense l) (x-y) orth
  rw [sub_eq_zero.mp hz]
  exact hy

/-- Pull back the graph along the map sending x to (x, z x). -/
def closedModes (l : Sign) (z : ℂ) : Submodule ℂ (sectorSpace l) :=
  (sectorOperator l).closure.graph.comap
    ((LinearMap.id : Module.End ℂ (sectorSpace l)).prod (z • LinearMap.id))

/-- Test the actual graph of the self-adjoint closure. Its eigenspace at any
complex value is exactly the included algebraic eigenspace. -/
theorem closedModes_eq (l : Sign) (z : ℂ) :
    closedModes l z = (algebraic l z).map (includeSector l) := by
  have le := (sectorOperator l).le_closure
  have core (f : signedTower l) :
      ∃ u : (sectorOperator l).closure.domain, u.val = includeSector l f ∧
        (sectorOperator l).closure u = includeSector l (signedAngular l f) := by
    obtain ⟨u,hu,he⟩ := LinearPMap.exists_of_le le
      ⟨includeSector l f, LinearMap.mem_range_self (includeSector l) f⟩
    exact ⟨u,hu.symm,he.symm.trans (sectorOperator_apply l f)⟩
  ext x
  change (x,z • x) ∈ (sectorOperator l).closure.graph ↔ _
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨v,hv,he⟩
    change v.val = x at hv
    change (sectorOperator l).closure v = z • x at he
    apply weak_exact
    intro f
    obtain ⟨u,hu,hg⟩ := core f
    have hs := LinearPMap.IsSelfAdjoint.isSymmetric (PinPlusRotationSum.sector_selfAdjoint l) u v
    rw [hu,hg,hv,he] at hs
    exact hs
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨u,hu,hg⟩ := core f
    have he : signedAngular l f = z • f := mem_eigenspace_iff.mp hf
    rw [he,map_smul] at hg
    exact ⟨u,hu,hg⟩

theorem closedModes_finite (l : Sign) (z : ℂ) : Module.Finite ℂ (closedModes l z) := by
  rw [closedModes_eq]
  letI := algebraic_finite l z
  infer_instance

theorem closedModes_rank (l : Sign) (z : ℂ) :
    Module.finrank ℂ (closedModes l z) = Module.finrank ℂ
      ((eigenspace operator z).map tower.subtype ⊓ invariantFields (fun _ ↦ action l) :
        Submodule ℂ (UnitSphere → PinPlusSpinorTower.Spinor)) := by
  rw [closedModes_eq,← algebraic_map,Submodule.finrank_map_subtype_eq,
    Submodule.finrank_map_subtype_eq]
  exact (Submodule.equivMapOfInjective (includeSector l) (includeSector_injective l)
    (algebraic l z)).finrank_eq.symm

def closedCount (l : Sign) (n : ℕ) : ℝ :=
  (Module.finrank ℂ (closedModes l (frequency (true,n))) : ℝ) -
    Module.finrank ℂ (closedModes l (frequency (false,n)))

theorem closedCount_eq (l : Sign) : closedCount l = imbalance operator l := by
  have he : invariantFields (fun _ ↦ action l) =
      eigenspace (LinearMap.funLeft ℂ PinPlusSpinorTower.Spinor antipode) (-(l.firstSign : ℂ)) := by
    ext f
    rw [mem_eigenspace_iff,funext_iff]
    change (∀ p, action l (f (antipode p)) = f p) ↔ ∀ p, f (antipode p) = -(l.firstSign : ℂ) • f p
    apply forall_congr'
    intro p
    cases l <;> simp [action,PinPlusSpectralResponse.Lift.firstSign,neg_eq_iff_eq_neg]
  funext n
  rw [closedCount,closedModes_rank,closedModes_rank,he]
  rfl

open scoped Topology

theorem closed_abel_limit (l : Sign) :
    Filter.Tendsto (fun r : ℝ ↦ ∑' n : ℕ, closedCount l n * r ^ (n + 2))
      (𝓝[<] 1) (𝓝 ((l.firstSign : ℝ) / 4)) := by
  rw [closedCount_eq]; exact abel_limit l

def closedPhase (l : Sign) : ℂ :=
  let η := Filter.limUnder (𝓝[<] (1 : ℝ))
    (fun r ↦ ∑' n : ℕ, closedCount l n * r ^ (n + 2))
  Complex.exp (-(Real.pi : ℂ) * Complex.I * (η : ℂ) / 2)

theorem closedPhase_eq (l : Sign) :
    closedPhase l = PinPlusSpectralResponse.oneFieldPhase l := by
  rw [closedPhase,closedCount_eq]; exact phase_eq l

theorem closedPhase_order (l : Sign) : orderOf (closedPhase l) = 16 := by
  rw [closedPhase_eq,PinPlusSpectralResponse.oneFieldPhase_order]

/-- Polynomial eigenvectors span a dense subspace in each signed sector. -/
theorem closedModes_dense (l : Sign) :
    Dense ((⨆ i, closedModes l (frequency i) : Submodule ℂ (sectorSpace l)) :
      Set (sectorSpace l)) := by
  apply (includeSector_dense l).mono
  rintro _ ⟨f,rfl⟩
  have hm : f ∈ ⨆ i, algebraic l (frequency i) := by rw [show _ = ⊤ from signed_span l];trivial
  have h : includeSector l f ∈ (⨆ i, algebraic l (frequency i)).map (includeSector l) :=
    ⟨f,hm,rfl⟩
  rw [Submodule.map_iSup] at h
  simp only [SetLike.mem_coe,closedModes_eq]
  exact h

theorem closedModes_no_extra (l : Sign) {z : ℂ} (hz : z ∉ Set.range frequency) :
    closedModes l z = ⊥ := by
  rw [closedModes_eq]
  apply eq_bot_iff.mpr
  rintro _ ⟨f,hf,rfl⟩
  have h : f.val ∈ eigenspace operator z := mem_eigenspace_iff.mpr
    (congrArg Subtype.val (mem_eigenspace_iff.mp hf))
  rw [no_extra hz,Submodule.mem_bot] at h
  rw [show f = 0 from Subtype.ext h,map_zero];exact Submodule.zero_mem _

open PinPlusZetaResponse PinPlusSpectralResponse SpectralResponseBridges

def closedEta (l : Sign) (s : ℂ) : ℂ := (l.firstSign : ℂ) * zetaEta s

theorem analytic_closedEta (l : Sign) : AnalyticOnNhd ℂ (closedEta l) ({2,4}ᶜ : Set ℂ) :=
  analyticOnNhd_const.mul analyticOnNhd_zetaEta

theorem hasSum_closed (l : Sign) {s : ℂ} (hs : 4 < s.re) :
    HasSum (fun n : ℕ ↦ (closedCount l n : ℂ) / (n + 2 : ℂ) ^ s)
      (closedEta l s) := by
  simp only [closedCount_eq,imbalance_eq operator implements]
  exact hasSum_signed_zeta l hs

/-- Uniqueness uses the actual closed eigenvalue counts in the convergence region. -/
theorem continued_zero (l : Sign) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F ({2,4}ᶜ : Set ℂ))
    (hsum : ∀ s : ℂ, 4 < s.re →
      HasSum (fun n : ℕ ↦ (closedCount l n : ℂ) / (n + 2 : ℂ) ^ s) (F s)) :
    F 0 = (l.firstSign : ℂ) / 4 := by
  have hfin : ({2,4} : Set ℂ).Finite := by simp
  have hc := hfin.countable.isConnected_compl_of_one_lt_rank (by simp)
  have h₅ : 5 ∈ ({2,4}ᶜ : Set ℂ) := by norm_num
  have he : Set.EqOn F (closedEta l) ({2,4}ᶜ : Set ℂ) := by
    refine hF.eqOn_of_preconnected_of_eventuallyEq (analytic_closedEta l) hc.2 h₅ ?_
    have hmem : Complex.re ⁻¹' Set.Ioi (4 : ℝ) ∈ 𝓝 (5 : ℂ) :=
      (Complex.continuous_re.isOpen_preimage (Set.Ioi (4 : ℝ)) isOpen_Ioi).mem_nhds
        (by norm_num : 4 < (5 : ℂ).re)
    exact Filter.eventually_of_mem hmem fun s hs ↦ (hsum s hs).unique (hasSum_closed l hs)
  rw [he (show (0 : ℂ) ∈ ({2,4}ᶜ : Set ℂ) by norm_num)]
  simp [closedEta,zetaEta_zero,div_eq_mul_inv]

/-- The continued signed count gives the same phase as radial damping. -/
theorem continued_phase (l : Sign) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F ({2,4}ᶜ : Set ℂ))
    (hsum : ∀ s : ℂ, 4 < s.re →
      HasSum (fun n : ℕ ↦ (closedCount l n : ℂ) / (n + 2 : ℂ) ^ s) (F s)) :
    Complex.exp (-(Real.pi : ℂ) * Complex.I * F 0 / 2) = closedPhase l := by
  rw [continued_zero l hF hsum,closedPhase_eq,oneFieldPhase,abelEta_eq]
  push_cast
  rfl

/-- The factor of one half here uses the unreduced signed series. -/
theorem closedEta_order (l : Sign) :
    orderOf (Complex.exp (-(Real.pi : ℂ) * Complex.I * closedEta l 0 / 2)) = 16 := by
  rw [continued_phase l (analytic_closedEta l) (fun _ hs ↦ hasSum_closed l hs),closedPhase_order]

end
end SKEFTHawking.PinPlusPolynomialSpan
