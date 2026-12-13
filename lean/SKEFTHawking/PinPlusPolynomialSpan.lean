import SKEFTHawking.PinPlusLowestModes

/-!
# Polynomial spanning and density of the spherical spinor modes

For homogeneous restrictions of degree n + 1 the purely spatial data and
the first coordinate times degree n give an upper bound. The new negative
frequency is disjoint from all lower bands, and radial Clifford multiplication
is an involution exchanging the two signs in each band. These supply the
matching lower bound. The proof works with actual functions on the sphere.

Stone-Weierstrass applied to scalar multipliers then gives uniform density.
The L² results use the Euclidean fibre norm and state their measure hypotheses.
Density alone says nothing about symmetry, self-adjointness, the graph norm
or the eta regularization of the intrinsic operator.
-/

namespace SKEFTHawking.PinPlusPolynomialSpan
open Module PinPlusSpectralRealization PinPlusSpinorRestriction PinPlusAngularOperator PinPlusSpinorTower
noncomputable section

private abbrev FieldSpace := UnitSphere → Spinor
private abbrev Space := Submodule ℂ FieldSpace

private def normalMul : Module.End ℂ FieldSpace where
  toFun f p := (coords p).1 • f p
  map_add' f g := by ext p i; simp [mul_add]
  map_smul' a f := by ext p i; simp [mul_left_comm]

private def radial : Module.End ℂ FieldSpace where
  toFun f := radialField f
  map_add' f g := by funext p; simp [radialField]
  map_smul' a f := by funext p; simp [radialField]

private theorem radial_sq (f : FieldSpace) : radial (radial f) = f :=
  funext fun p ↦ clifford_involutive p (f p)

def term (k : ℕ) {m : ℕ} (s : Sym (Fin 4) m) (v : Spinor) : UnitSphere → Spinor :=
  fun p ↦ ((coords p).1 ^ k * ((s : Multiset (Fin 4)).map (coords p).2).prod) • v

def homogeneous (n : ℕ) : Submodule ℂ (UnitSphere → Spinor) :=
  Submodule.span ℂ {f | ∃ k m : ℕ, ∃ s : Sym (Fin 4) m, ∃ v : Spinor,
    k + m = n ∧ term k s v = f}

private theorem hmem {n k m : ℕ} (s : Sym (Fin 4) m) (v : Spinor)
    (h : k+m=n) : term k s v ∈ homogeneous n :=
  Submodule.subset_span ⟨k,m,s,v,h,rfl⟩

private def spatial (n : ℕ) : Data n →ₗ[ℂ] FieldSpace where
  toFun d := ∑ s, term 0 s (d s)
  map_add' x y := by funext p; simp [Finset.sum_apply,term,smul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext p
    simp [Finset.sum_apply,term, Finset.smul_sum,smul_comm a]

private theorem pure_mem {n : ℕ} (s : Sym (Fin 4) n) (v : Spinor) :
    term 0 s v ∈ LinearMap.range (spatial n) := by
  refine ⟨Pi.single s v, ?_⟩
  classical
  funext p
  simp [spatial, Finset.sum_apply, term, Pi.single_apply, smul_ite]

private theorem upper (n : ℕ) : homogeneous (n+1) ≤
    LinearMap.range (spatial (n+1)) ⊔ (homogeneous n).map normalMul := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,m,s,v,h,rfl⟩
  cases k with
  | zero =>
    have hm : m = n + 1 := by omega
    subst m
    exact (le_sup_left : LinearMap.range (spatial (n+1)) ≤ _ ⊔ (homogeneous n).map normalMul) (pure_mem s v)
  | succ k =>
    apply (le_sup_right : (homogeneous n).map normalMul ≤ LinearMap.range (spatial (n+1)) ⊔ _)
    refine ⟨term k s v,hmem s v (by omega),?_⟩
    funext p
    simp [normalMul,term,pow_succ',mul_assoc,smul_smul]

private def core (n : ℕ) := LinearMap.range (sphereRestriction diracMatrices n)

private theorem startUpper : homogeneous 0 ≤ LinearMap.range (spatial 0) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,m,s,v,h,rfl⟩
  obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
  exact pure_mem s v

private instance finiteSpace (n : ℕ) : FiniteDimensional ℂ (homogeneous n) := by
  induction n with
  | zero => exact Submodule.finiteDimensional_of_le startUpper
  | succ n ih =>
    exact Submodule.finiteDimensional_of_le (upper n)

private theorem core_le (n : ℕ) : core n ≤ homogeneous n := by
  rintro _ ⟨u,rfl⟩
  let v (k : Fin (n+1)) (s : Sym (Fin 4) (n-k.val)) :=
    u.val k.val (n-k.val) ⟨Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)⟩ s
  have he : sphereRestriction diracMatrices n u =
      ∑ k : Fin (n+1), ∑ s, term k.val s (v k s) := by
    funext p
    simp [sphereRestriction, PinPlusSpinorTower.eval, Finset.sum_apply, term,coords,v]
  rw [he]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun s _ ↦
    hmem s _ (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt))

private theorem radial_le (n : ℕ) :
    (homogeneous n).map radial ≤ homogeneous (n+1) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨k,m,s,v,h,rfl⟩
  change radial (term k s v) ∈ homogeneous (n+1)
  have he : radial (term k s v) = term (k+1) s (normalGenerator v) +
      ∑ i, term k (s.cons i) (tangentGenerator i v) := by
    funext p
    simp only [radial,LinearMap.coe_mk,AddHom.coe_mk,radialField,term,Pi.add_apply,
      Finset.sum_apply, clifford_decompose, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, map_smul, LinearEquiv.coe_coe, Sym.coe_cons,
      Multiset.map_cons,Multiset.prod_cons,pow_succ',smul_add,Finset.smul_sum,smul_smul]
    congr 1
    · congr 1; ring
    apply Finset.sum_congr rfl
    intro i _
    congr 1; ring
  rw [he]
  exact Submodule.add_mem _ (hmem _ _ (by omega))
    (Submodule.sum_mem _ fun i _ ↦ hmem _ _ (by omega))

private def bands (n : ℕ) : Space :=
  ⨆ i : Bool × ℕ, ⨆ (_ : i.2 ≤ n), LinearMap.range (mode i)

private theorem core_bands (n : ℕ) : core n ≤ bands n :=
  le_iSup₂_of_le (false,n) le_rfl le_rfl

private theorem radial_bands (n : ℕ) : (bands n).map radial ≤ bands n := by
  unfold bands
  rw [Submodule.map_iSup]
  refine iSup_le fun i ↦ ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun h ↦ le_iSup₂_of_le (!i.1,i.2) h ?_
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  refine ⟨u, ?_⟩
  rcases i with ⟨b,m⟩
  cases b
  · rfl
  · exact (radial_sq (sphereRestriction diracMatrices m u)).symm

private theorem bands_tower (n : ℕ) : bands n ≤ tower :=
  iSup_le fun i ↦ iSup_le fun _ ↦ le_iSup (fun j ↦ LinearMap.range (mode j)) i

private theorem fresh (n : ℕ) : Disjoint (core (n+1)) (bands n) := by
  let a := frequency (false,n+1)
  let E := ⨆ b ∈ ({a}ᶜ : Set ℂ), operator.eigenspace b
  have hd : Disjoint (operator.eigenspace a) E :=
    operator.eigenspaces_iSupIndep.disjoint_biSup (by simp)
  have hE : bands n ≤ E.map tower.subtype := by
    refine iSup_le fun i ↦ iSup_le fun hi ↦ ?_
    have hne : frequency i ∈ ({a}ᶜ : Set ℂ) := by
      intro he
      have e := frequency_injective (show frequency i = frequency (false,n+1) from he)
      have : i.2 = n+1 := congrArg Prod.snd e
      omega
    rintro _ ⟨u,rfl⟩
    exact ⟨embed i u, (le_iSup₂_of_le (frequency i) hne le_rfl :
      operator.eigenspace (frequency i) ≤ E) (Module.End.mem_eigenspace_iff.mpr (Subtype.ext (angular_mode i u))),rfl⟩
  rw [Submodule.disjoint_def]
  rintro _ ⟨u,rfl⟩ hx
  obtain ⟨f,hf,he⟩ := hE hx
  have hh : f = embed (false,n+1) u := Subtype.ext he
  subst f
  have hz := Submodule.disjoint_def.mp hd (embed (false,n+1) u)
    (Module.End.mem_eigenspace_iff.mpr (Subtype.ext (angular_mode (false,n+1) u))) hf
  exact congrArg tower.subtype hz

private theorem core_rank (n : ℕ) :
    finrank ℂ (core n) = finrank ℂ (Data n) :=
  (LinearMap.finrank_range_of_inj (sphereRestriction_injective diracMatrices n)).trans
    (cauchyEquiv diracMatrices n).finrank_eq

private theorem radial_rank (n : ℕ) :
    finrank ℂ ((homogeneous n).map radial) = finrank ℂ (homogeneous n) := by
  let e : FieldSpace ≃ₗ[ℂ] FieldSpace :=
    { radial with invFun := radial, left_inv := radial_sq, right_inv := radial_sq }
  exact e.finrank_map_eq (homogeneous n)

private theorem base : core 0 = homogeneous 0 := by
  apply Submodule.eq_of_le_of_finrank_le (core_le 0)
  rw [core_rank]
  exact (Submodule.finrank_mono startUpper).trans (LinearMap.finrank_range_le _)

/-- The two subspaces are independent by frequency separation. Bounds by
the Cauchy data and the previous degree therefore force equality. -/
private theorem step (n : ℕ) (ih : homogeneous n ≤ bands n) :
    core (n+1) ⊔ (homogeneous n).map radial = homogeneous (n+1) := by
  have hd := (fresh n).mono_right
    ((Submodule.map_mono (f := radial) ih).trans (radial_bands n))
  haveI : FiniteDimensional ℂ (core (n+1)) := Submodule.finiteDimensional_of_le (core_le _)
  apply Submodule.eq_of_le_of_finrank_le (sup_le (core_le _) (radial_le _))
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (core (n+1)) ((homogeneous n).map radial)
  rw [disjoint_iff.mp hd, finrank_bot, add_zero, core_rank, radial_rank] at hr
  rw [hr]
  apply (Submodule.finrank_mono (upper n)).trans
  have he := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (spatial (n+1)))
    ((homogeneous n).map normalMul)
  exact (Nat.le.intro he).trans (Nat.add_le_add (LinearMap.finrank_range_le _)
    (Submodule.finrank_map_le _ _))

private theorem bounded (n : ℕ) : homogeneous n ≤ bands n := by
  induction n with
  | zero => rw [← base]; exact core_bands _
  | succ n ih =>
    rw [← step n ih]
    refine sup_le (core_bands _) ((Submodule.map_mono ih).trans ((radial_bands n).trans ?_))
    exact iSup_le fun i ↦ iSup_le fun hi ↦ le_iSup₂_of_le i (Nat.le.step hi) le_rfl

theorem homogeneous_le_tower (n : ℕ) : homogeneous n ≤ tower :=
  (bounded n).trans (bands_tower n)

/-- Exactly the finite sums of restrictions of ambient polynomial spinors. -/
theorem tower_eq : tower = ⨆ n, homogeneous n := by
  refine le_antisymm (iSup_le ?_) (iSup_le homogeneous_le_tower)
  rintro ⟨b,n⟩
  cases b with
  | false => exact (core_le n).trans (le_iSup _ n)
  | true =>
    refine le_trans ?_ (le_iSup homogeneous (n+1))
    rintro _ ⟨u,rfl⟩
    exact radial_le n ⟨_, core_le n ⟨u,rfl⟩, rfl⟩

theorem continuous_of_mem {f : UnitSphere → Spinor} (hf : f ∈ tower) : Continuous f := by
  rw [tower_eq] at hf
  refine Submodule.iSup_induction homogeneous (motive := Continuous) hf ?_
    continuous_const (fun _ _ ↦ Continuous.add)
  intro n g hg
  refine Submodule.span_induction (p := fun x _ ↦ Continuous x) ?_ continuous_const
    (fun _ _ _ _ ↦ Continuous.add) (fun _ _ _ h ↦ continuous_const.smul h) hg
  rintro _ ⟨k,m,s,v,_,rfl⟩
  have axisCont (i : Fin 4) : Continuous (fun p : UnitSphere ↦ (coords p).2 i) := by
    unfold coords; fun_prop
  have ht (l : Multiset (Fin 4)) :
      Continuous (fun p : UnitSphere ↦ (l.map (coords p).2).prod) := by
    induction l using Multiset.induction_on with
    | empty => simp; exact continuous_const
    | cons i l ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons]
      exact (axisCont i).mul ih
  exact ((show Continuous (fun p : UnitSphere ↦ (coords p).1 ^ k) by
    unfold coords; fun_prop).mul (ht s)).smul continuous_const

theorem sphere_compact : CompactSpace UnitSphere := by
  refine (isCompact_iff_compactSpace (s := {p : ℝ × (Fin 4 → ℝ) | p.1 ^ 2 + ∑ i, p.2 i ^ 2 = 1})).mp ?_
  have hd : IsCompact (Set.Icc (-1:ℝ) 1) := isCompact_Icc
  have he : IsCompact {x : Fin 4 → ℝ | ∀ i, x i ∈ Set.Icc (-1:ℝ) 1} :=
    isCompact_pi_infinite fun _ ↦ hd
  apply (hd.prod he).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  intro p hp
  change p.1^2 + ∑ i, (p.2 i)^2 = 1 at hp
  have H (x : ℝ) (h : x^2 ≤ 1) : x ∈ Set.Icc (-1:ℝ) 1 := by
    constructor <;> nlinarith
  have hsum : 0 ≤ ∑ i, (p.2 i)^2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine ⟨H _ (by linarith), fun i ↦ H _ ?_⟩
  have hi := Finset.single_le_sum (f := fun j ↦ (p.2 j)^2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  linarith [sq_nonneg p.1]

attribute [local instance] sphere_compact

private def preserves (g : C(UnitSphere, ℂ)) :=
  ∀ f ∈ tower, (fun p ↦ g p • f p) ∈ tower

private theorem pres_add {g h : C(UnitSphere, ℂ)} (hg : preserves g) (hh : preserves h) :
    preserves (g+h) := by
  intro f hf
  simpa only [ContinuousMap.add_apply,add_smul,Pi.add_def] using tower.add_mem (hg f hf) (hh f hf)

private theorem pres_mul {g h : C(UnitSphere, ℂ)} (hg : preserves g) (hh : preserves h) :
    preserves (g*h) := by
  intro f hf
  simpa only [ContinuousMap.mul_apply,mul_smul] using hg _ (hh f hf)

private def multipliers : StarSubalgebra ℂ C(UnitSphere, ℂ) where
  carrier := { g | preserves g ∧ preserves (star g) }
  mul_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    exact ⟨pres_mul hf hg, by rw [star_mul];exact pres_mul hg' hf'⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    exact ⟨pres_add hf hg, by rw [star_add];exact pres_add hf' hg'⟩
  algebraMap_mem' a := ⟨fun f h ↦ tower.smul_mem a h, fun f h ↦ tower.smul_mem (star a) h⟩
  star_mem' := by
    rintro f ⟨hf, hf'⟩
    exact ⟨hf',by rwa [star_star]⟩

private def multiply (g : C(UnitSphere, ℂ)) : Module.End ℂ FieldSpace where
  toFun f p := g p • f p
  map_add' f h := by funext p; simp [smul_add]
  map_smul' c f := by funext p; simp [smul_comm c]

private theorem pres_of_terms (g : C(UnitSphere, ℂ))
    (h : ∀ (k m : ℕ) (s : Sym (Fin 4) m) (v : Spinor), multiply g (term k s v) ∈ tower) :
    preserves g := by
  change tower ≤ tower.comap (multiply g)
  conv_lhs => rw [tower_eq]
  refine iSup_le fun n ↦ Submodule.span_le.mpr ?_
  rintro _ ⟨k,m,s,v,_,rfl⟩
  exact h k m s v

private def height : C(UnitSphere, ℂ) := ⟨fun p ↦ (coords p).1,by unfold coords; fun_prop⟩
private def axis (i : Fin 4) : C(UnitSphere, ℂ) :=
  ⟨fun p ↦ (coords p).2 i,by unfold coords; fun_prop⟩

private theorem height_mem : height ∈ multipliers := by
  have hh : preserves height := by
    apply pres_of_terms
    intro k m s v
    have he : multiply height (term k s v) = term (k+1) s v := by
      funext p
      simp [height,multiply,term,pow_succ',smul_smul,mul_assoc]
    rw [he]
    exact homogeneous_le_tower _ (hmem _ _ rfl)
  have hs : star height = height := by ext; simp [height, coords]
  exact ⟨hh, by rwa [hs]⟩

private theorem axis_mem (i : Fin 4) : axis i ∈ multipliers := by
  have hh : preserves (axis i) := by
    apply pres_of_terms
    intro k m s v
    have he : multiply (axis i) (term k s v) = term k (s.cons i) v := by
      funext p
      simp [axis,multiply,term,Sym.coe_cons,smul_smul,mul_left_comm]
    rw [he]
    exact homogeneous_le_tower _ (hmem _ _ rfl)
  have hs : star (axis i) = axis i := by ext; simp [axis, coords]
  exact ⟨hh, by rwa [hs]⟩

private theorem separates : multipliers.SeparatesPoints := by
  intro p q h
  by_contra! hn
  apply h
  apply Subtype.ext
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · exact Complex.ofReal_injective (hn height ⟨height,height_mem,rfl⟩)
  · exact Complex.ofReal_injective (hn (axis i) ⟨axis i,axis_mem i,rfl⟩)

def continuousTower : Submodule ℂ C(UnitSphere,Spinor) where
  carrier := {f | (f : UnitSphere → Spinor) ∈ tower}
  add_mem' := fun hx hy ↦ tower.add_mem hx hy
  zero_mem' := tower.zero_mem
  smul_mem' := fun c _ h ↦ tower.smul_mem c h

private theorem component_mem (g : C(UnitSphere,ℂ)) (v : Spinor) :
    g • ContinuousMap.const UnitSphere v ∈ continuousTower.topologicalClosure := by
  let F := fun a : C(UnitSphere,ℂ) ↦ a • ContinuousMap.const UnitSphere v
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : C(UnitSphere,ℂ) × UnitSphere ↦ q.1 q.2 • v)
    fun_prop
  have hg : g ∈ closure (multipliers : Set C(UnitSphere,ℂ)) := by
    change g ∈ multipliers.topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ separates]
    exact StarSubalgebra.mem_top
  apply closure_mono (s := F '' (multipliers : Set C(UnitSphere,ℂ))) _ (mem_closure_image hF.continuousAt hg)
  rintro _ ⟨a,ha,rfl⟩
  apply ha.1
  obtain ⟨u,hu⟩ := PinPlusSymbol.constant_mode v
  exact (le_iSup (fun i ↦ LinearMap.range (mode i)) (false,0)) ⟨u, funext hu⟩

/-- Uniform density in the continuous spinors on the compact sphere. -/
theorem dense : Dense (continuousTower : Set C(UnitSphere,Spinor)) := by
  intro f
  let v (i : Fin 4) : Spinor := Pi.single i 1
  let g (i : Fin 4) : C(UnitSphere,ℂ) := ⟨fun p ↦ f p i,(continuous_apply _).comp f.continuous⟩
  have he : f = ∑ i, g i • ContinuousMap.const UnitSphere (v i) := by
    ext p i
    simp [ContinuousMap.sum_apply, g,v,Finset.sum_apply,Pi.single_apply]
  change f ∈ continuousTower.topologicalClosure
  rw [he]
  exact Submodule.sum_mem _ fun i _ ↦ component_mem _ _

private def antipodalMap : C(UnitSphere,UnitSphere) :=
  ⟨antipode, by unfold antipode; fun_prop⟩

private def project (c : ℂ) (f : C(UnitSphere,Spinor)) :=
  (1/2 : ℂ) • (f + c • f.comp antipodalMap)

private theorem project_mem (c : ℂ) (hc : c*c = 1) (g : C(UnitSphere,Spinor))
    (hg : (g : UnitSphere → Spinor) ∈ tower) :
    project c g ∈ continuousTower ∧ ∀ p, c • project c g (antipode p) = project c g p := by
  refine ⟨tower.smul_mem (1/2 : ℂ) (tower.add_mem hg (tower.smul_mem c
    (PinPlusSymbol.pull_mem hg))), ?_⟩
  intro p
  have ha : antipode (antipode p) = p := by ext <;> simp [antipode]
  change c • ((1/2 : ℂ) • (g (antipode p) + c • g (antipode (antipode p)))) =
      (1/2 : ℂ) • (g p + c • g (antipode p))
  rw [ha,smul_comm,smul_add,← mul_smul,hc,one_smul,add_comm]

/-- Approximate continuously equivariant fields by tower elements of the same
sign. The sign is the fibre action, the negative of the first eigenvalue sign. -/
theorem signed_dense (c : ℂ) (hc : c*c = 1) (f : C(UnitSphere,Spinor))
    (hf : ∀ p, c • f (antipode p) = f p) :
    f ∈ closure {g : C(UnitSphere, Spinor) | (g : UnitSphere → Spinor) ∈ tower ∧
      ∀ p, c • g (antipode p) = g p} := by
  have hp : Continuous (project c) := by
    have h := ContinuousMap.continuous_precomp (Z := Spinor) antipodalMap
    unfold project
    fun_prop
  have he : project c f = f := by
    apply ContinuousMap.ext
    intro p
    change (1/2 : ℂ) • (f p + c • f (antipode p)) = _
    rw [hf]
    module
  rw [← he]
  refine closure_mono (s := project c '' (continuousTower : Set C(UnitSphere,Spinor)))
    ?_ (mem_closure_image hp.continuousAt (dense f))
  rintro _ ⟨g,hg,rfl⟩
  exact project_mem c hc g hg

open MeasureTheory

/-- Pass to the Hilbert fibre norm before taking the square-integrable completion. -/
def euclidean (f : C(UnitSphere,Spinor)) : C(UnitSphere, EuclideanSpace ℂ (Fin 4)) :=
  ⟨fun p ↦ WithLp.toLp 2 (f p),by fun_prop⟩

private theorem euclidean_dense :
    DenseRange (fun f : continuousTower ↦ euclidean f.val) := by
  have h : Continuous euclidean := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : C(UnitSphere,Spinor) × UnitSphere ↦ WithLp.toLp 2 (q.1 q.2))
    fun_prop
  intro F
  let f : C(UnitSphere,Spinor) := ⟨fun p ↦ (F p).ofLp,by fun_prop⟩
  have he : euclidean f = F := rfl
  rw [← he]
  refine closure_mono (s := euclidean '' (continuousTower : Set C(UnitSphere,Spinor)))
    ?_ (mem_closure_image h.continuousAt (dense f))
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨⟨g,hg⟩,rfl⟩

/-- Density of the realized mode span in the full square-integrable space. -/
theorem dense_L2 (μ : Measure UnitSphere) [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    DenseRange (fun f : continuousTower ↦
      ContinuousMap.toLp 2 μ ℂ (euclidean f.val)) := by
  exact (ContinuousMap.toLp_denseRange (EuclideanSpace ℂ (Fin 4)) μ ℂ
    (p := 2) (by norm_num)).comp euclidean_dense (ContinuousMap.toLp 2 μ ℂ).continuous

/-- Any L² class of fixed deck sign is approximated by exactly signed finite
mode sums whenever the antipodal map preserves the measure. -/
theorem dense_signed_L2 (μ : Measure UnitSphere) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (ha : MeasurePreserving antipode μ μ) (c : ℂ) (hc : c*c = 1)
    (f : Lp (EuclideanSpace ℂ (Fin 4)) 2 μ)
    (hf : c • Lp.compMeasurePreserving antipode ha f = f) :
    f ∈ closure {y | ∃ g : continuousTower, (∀ p, c • g.val (antipode p) = g.val p) ∧
      ContinuousMap.toLp 2 μ ℂ (euclidean g.val) = y} := by
  let P := fun g : Lp (EuclideanSpace ℂ (Fin 4)) 2 μ ↦
    (1/2 : ℂ) • (g + c • Lp.compMeasurePreserving antipode ha g)
  have hP : Continuous P := by
    have hA : Continuous (Lp.compMeasurePreserving antipode ha :
        Lp (EuclideanSpace ℂ (Fin 4)) 2 μ → _) :=
      (Lp.isometry_compMeasurePreserving ha).continuous
    unfold P
    fun_prop
  have he : P f = f := by
    unfold P
    rw [hf]
    module
  rw [← he]
  apply closure_mono _ (mem_closure_image hP.continuousAt (dense_L2 μ f))
  rintro _ ⟨_, ⟨g,rfl⟩,rfl⟩
  obtain ⟨hmem,hs⟩ := project_mem c hc g.val g.property
  refine ⟨⟨project c g.val,hmem⟩,hs,?_⟩
  · have h : euclidean (project c g.val) =
        (1/2 : ℂ) • (euclidean g.val + c • (euclidean g.val).comp antipodalMap) := rfl
    change ContinuousMap.toLp 2 μ ℂ (euclidean (project c g.val)) = _
    rw [h,map_smul,map_add,map_smul]
    rfl

end
end SKEFTHawking.PinPlusPolynomialSpan
