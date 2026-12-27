import SKEFTHawking.ADW.FiniteGrassmannSourceGenerating
import SKEFTHawking.ADW.SimplicialExchange

/-!
# Exchange of the axes in the finite Grassmann coframe model

On the periodic lattice with equal extents, exchange the four axes in two disjoint pairs, for
example `0 ↔ 3` and `1 ↔ 2`. The permutation is even, so it keeps the alternating symbol.

* `relabel_coframe`, `closedSource_exchangeable`, `printedSource_exchangeable`: with the matching
  maps of sites and links, the coframe, the cosmological term and the curvature term with either
  plaquette word are carried to themselves, for all couplings `g1`, `g2`.
* `coframeMoment_exchange`: every coframe moment of the Berezin–Haar integral is unchanged, at
  every source. This has content whether or not the partition function vanishes.
* `kernelMatrix_exchange`, `inverse_exchange`: the Fourier transform of the connected metric
  correlator, as a matrix on the ten components `h_μν`, and its matrix inverse, at the exchanged
  momentum are the original ones with the components exchanged.
* `form_exchange`, `form_axis`, `cross_time_space`, `plus_time_space`: with axis 0 as time and a
  momentum along a spatial axis `j`, each of the two transverse-traceless polarisations has the
  same diagonal element of the kernel, and of its inverse, at the momentum `k` along axis `j` and
  at the frequency `k` along axis 0. The two functions of `k` are equal, so any second-order
  coefficient extracted from them by the same rule is equal; none is defined here.

## Scope

For a momentum with both components the diagonal element is a symmetric function of the two. A
term proportional to their product is not excluded; it would change the propagation speed, so
equality of the diagonal coefficients does not by itself fix that speed.

The normalised statements are zero by convention when the partition function vanishes, and the
inverse is zero by convention when the kernel is singular; neither is excluded here. At `g2 = 0`
selection rules, not proved here, make the correlator zero at every extent, so the content is at
`g2 ≠ 0`. At extent one the only momentum is zero. For extent two or more neither a nonzero
partition function nor an invertible kernel is established.

The momenta lie along lattice axes and the extents are equal. The spatial axes are not compared
with each other, nor with a direction that is not an axis. Mixing between components is not
excluded; `kernelMatrix_exchange` carries it across with the components exchanged. The statement
is about the symmetric average in finite volume: it does not address a pole of the kernel,
reflection positivity, infinite volume, or a phase that breaks the axis symmetry.
-/

open scoped BigOperators
open Matrix MeasureTheory
open scoped SKEFTHawking.ADW.FiniteGrassmannEvaluation IsMulCommutative

namespace SKEFTHawking.ADW.FiniteGrassmannAxisExchange
open FiniteGrassmannCoframe FiniteGrassmannSourceAuxiliary FiniteGrassmannDiracBerezin
open FiniteGrassmannEvaluation SimplicialSelection
noncomputable section

/-- The periodic lattice with the same extent `n` along all four axes. -/
abbrev cubic (n : ℕ) [NeZero n] : Torus := ⟨fun _ ↦ n, fun _ ↦ Nat.pos_of_ne_zero (NeZero.ne n)⟩

/-- The three exchanges of the axes in two disjoint pairs. -/
def IsDoubleExchange (σ : Equiv.Perm (Fin 4)) : Prop :=
  σ = Equiv.swap 0 3 * Equiv.swap 1 2 ∨ σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
    σ = Equiv.swap 0 2 * Equiv.swap 1 3

variable {σ : Equiv.Perm (Fin 4)}

theorem IsDoubleExchange.invol (h : IsDoubleExchange σ) (μ : Fin 4) : σ (σ μ) = μ := by
  rcases h with rfl | rfl | rfl <;> revert μ <;> decide

/-- Twelve times the alternating symbol, as an integer. -/
private def eps (a b c d : Fin 4) : ℤ :=
  ((b : ℤ) - a) * ((c : ℤ) - a) * ((d : ℤ) - a) * ((c : ℤ) - b) * ((d : ℤ) - b) * ((d : ℤ) - c)

private theorem epsilon4_eq (a b c d : Fin 4) : epsilon4 a b c d = (eps a b c d : ℂ) / 12 := by
  unfold epsilon4 eps
  push_cast
  rfl

theorem IsDoubleExchange.epsilon (h : IsDoubleExchange σ) (a b c d : Fin 4) :
    epsilon4 (σ a) (σ b) (σ c) (σ d) = epsilon4 a b c d := by
  have key : eps (σ a) (σ b) (σ c) (σ d) = eps a b c d := by
    rcases h with rfl | rfl | rfl <;> revert a b c d <;> decide +kernel
  rw [epsilon4_eq, epsilon4_eq, key]

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem exchange_twice (h : IsDoubleExchange σ) (x : Fin 4 → ZMod n) :
    (fun μ ↦ x (σ (σ μ))) = x := by
  funext μ
  rw [h.invol]

/-- The site map `x ↦ x ∘ σ`. -/
def site (h : IsDoubleExchange σ) : Equiv.Perm (Site (cubic n)) where
  toFun x := fun μ ↦ x (σ μ)
  invFun x := fun μ ↦ x (σ μ)
  left_inv x := exchange_twice h x
  right_inv x := exchange_twice h x

theorem site_site (h : IsDoubleExchange σ) (x : Site (cubic n)) : site h (site h x) = x :=
  (site h).left_inv x

theorem site_single (h : IsDoubleExchange σ) (μ : Fin 4) :
    site h (Pi.single μ 1 : Site (cubic n)) = Pi.single (σ μ) 1 := by
  funext ν
  change (Pi.single μ (1 : ZMod n) : Fin 4 → ZMod n) (σ ν) =
    (Pi.single (σ μ) 1 : Fin 4 → ZMod n) ν
  have e : σ ν = μ ↔ ν = σ μ := ⟨fun H ↦ by rw [← H, h.invol], fun H ↦ by rw [H, h.invol]⟩
  simp only [Pi.single_apply, e]

theorem forward_site (h : IsDoubleExchange σ) (x : Site (cubic n)) (μ : Fin 4) :
    forward (cubic n) (site h x) (σ μ) = site h (forward (cubic n) x μ) := by
  unfold forward
  rw [← site_single h]
  rfl

theorem backward_site (h : IsDoubleExchange σ) (x : Site (cubic n)) (μ : Fin 4) :
    backward (cubic n) (site h x) (σ μ) = site h (backward (cubic n) x μ) := by
  unfold backward
  rw [← site_single h]
  rfl

/-- The induced map of link fields. -/
def link (h : IsDoubleExchange σ) (U : Links (cubic n)) : Links (cubic n) :=
  fun x μ ↦ U (site h x) (σ μ)

theorem link_site (h : IsDoubleExchange σ) (U : Links (cubic n)) (x : Site (cubic n))
    (μ : Fin 4) : link h U (site h x) (σ μ) = U x μ := by
  unfold link
  rw [site_site, h.invol]

theorem link_measurePreserving (h : IsDoubleExchange σ) :
    MeasurePreserving (link (n := n) h) (linkHaar (cubic n)) (linkHaar (cubic n)) := by
  unfold linkHaar
  have h1 := measurePreserving_piCongrLeft
    (fun _ : Site (cubic n) ↦ Measure.pi fun _ : Fin 4 ↦ spin4Haar) (site h).symm
  have h2 : MeasurePreserving (fun (V : Fin 4 → Spin4) μ ↦ V (σ μ))
      (Measure.pi fun _ : Fin 4 ↦ spin4Haar) (Measure.pi fun _ : Fin 4 ↦ spin4Haar) := by
    convert measurePreserving_piCongrLeft (fun _ : Fin 4 ↦ spin4Haar) σ.symm using 1
    funext V μ
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 ↦ Spin4) σ.symm V (σ μ)
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  have h3 := measurePreserving_pi
    (fun _ : Site (cubic n) ↦ Measure.pi fun _ : Fin 4 ↦ spin4Haar)
    (fun _ : Site (cubic n) ↦ Measure.pi fun _ : Fin 4 ↦ spin4Haar) (fun _ ↦ h2)
  convert h3.comp h1 using 1
  funext U x μ
  have := Equiv.piCongrLeft_apply_apply (fun _ : Site (cubic n) ↦ Fin 4 → Spin4) (site h).symm U
    (site h x)
  rw [Equiv.symm_apply_apply] at this
  exact (congrFun this (σ μ)).symm

theorem link_integral (h : IsDoubleExchange σ) (f : Links (cubic n) → ℂ)
    (hf : AEStronglyMeasurable f (linkHaar (cubic n))) :
    ∫ U, f (link h U) ∂linkHaar (cubic n) = ∫ U, f U ∂linkHaar (cubic n) := by
  have hp := link_measurePreserving (n := n) h
  rw [← hp.map_eq] at hf
  rw [← integral_map hp.measurable.aemeasurable hf, hp.map_eq]

theorem relabel_bilinear (L : Torus) (e : Equiv.Perm (Site L)) (y z : Site L)
    (A : Matrix (Fin 4) (Fin 4) ℂ) :
    relabel L e (bilinear L y z A) = bilinear L (e y) (e z) A := by
  simp only [bilinear, pair, map_sum, map_smul, map_mul, relabel_theta]

theorem relabel_coframe (h : IsDoubleExchange σ) (U : Links (cubic n)) (x : Site (cubic n))
    (μ C : Fin 4) :
    relabel (cubic n) (site h) (coframe (cubic n) U x μ C) =
      coframe (cubic n) (link h U) (site h x) (σ μ) C := by
  simp only [coframe, map_smul, map_add, map_sub, relabel_bilinear, forward_site, backward_site,
    link_site]

/-- The induced map of coframe variables at one site. -/
def rename4 (σ : Equiv.Perm (Fin 4)) : Polynomial →ₐ[ℂ] Polynomial :=
  MvPolynomial.rename fun a : D ↦ (σ a.1, a.2)

private theorem sum_four {M : Type*} [AddCommMonoid M]
    (e : Equiv.Perm (Fin 4 × Fin 4 × Fin 4 × Fin 4))
    (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ b, ∑ c, ∑ d,
      F (e (a, b, c, d)).1 (e (a, b, c, d)).2.1 (e (a, b, c, d)).2.2.1 (e (a, b, c, d)).2.2.2 := by
  have h := Equiv.sum_comp e fun p ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2
  simp only [Fintype.sum_prod_type] at h
  exact h.symm

theorem rename_cosmological (h : IsDoubleExchange σ) (g1 : ℂ) :
    rename4 σ (cosmological g1) = cosmological g1 := by
  simp only [cosmological, map_sum, map_mul, rename4, MvPolynomial.rename_C, MvPolynomial.rename_X]
  rcases h with rfl | rfl | rfl
  · rw [sum_four ⟨fun p ↦ (p.2.2.2, p.2.2.1, p.2.1, p.1), fun p ↦ (p.2.2.2, p.2.2.1, p.2.1, p.1),
      fun _ ↦ rfl, fun _ ↦ rfl⟩]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have he : epsilon4 d c b a = epsilon4 a b c d := by unfold epsilon4; ring
    change MvPolynomial.C g1 * MvPolynomial.C (epsilon4 d c b a) *
      (MvPolynomial.X (3, d) * MvPolynomial.X (2, c) *
      MvPolynomial.X (1, b) * MvPolynomial.X (0, a)) = _
    rw [he]; ring
  · rw [sum_four ⟨fun p ↦ (p.2.1, p.1, p.2.2.2, p.2.2.1), fun p ↦ (p.2.1, p.1, p.2.2.2, p.2.2.1),
      fun _ ↦ rfl, fun _ ↦ rfl⟩]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have he : epsilon4 b a d c = epsilon4 a b c d := by unfold epsilon4; ring
    change MvPolynomial.C g1 * MvPolynomial.C (epsilon4 b a d c) *
      (MvPolynomial.X (1, b) * MvPolynomial.X (0, a) *
      MvPolynomial.X (3, d) * MvPolynomial.X (2, c)) = _
    rw [he]; ring
  · rw [sum_four ⟨fun p ↦ (p.2.2.1, p.2.2.2, p.1, p.2.1), fun p ↦ (p.2.2.1, p.2.2.2, p.1, p.2.1),
      fun _ ↦ rfl, fun _ ↦ rfl⟩]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have he : epsilon4 c d a b = epsilon4 a b c d := by unfold epsilon4; ring
    change MvPolynomial.C g1 * MvPolynomial.C (epsilon4 c d a b) *
      (MvPolynomial.X (2, c) * MvPolynomial.X (3, d) *
      MvPolynomial.X (0, a) * MvPolynomial.X (1, b)) = _
    rw [he]; ring

theorem curvatureCoefficient_exchange (h : IsDoubleExchange σ) {F F' : Curvature}
    (hF : ∀ k l, F' (σ k) (σ l) = F k l) (m n C D : Fin 4) :
    curvatureCoefficient F' (σ m) (σ n) C D = curvatureCoefficient F m n C D := by
  unfold curvatureCoefficient
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [h.epsilon, hF]

theorem rename_einsteinCartan (h : IsDoubleExchange σ) {F F' : Curvature}
    (hF : ∀ k l, F' (σ k) (σ l) = F k l) (g2 : ℂ) :
    rename4 σ (einsteinCartan F g2) = einsteinCartan F' g2 := by
  unfold einsteinCartan
  rw [map_sum, ← Equiv.sum_comp σ (fun m ↦ ∑ n, ∑ C, ∑ D, _)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_sum, ← Equiv.sum_comp σ (fun n ↦ ∑ C, ∑ D, _)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [map_sum, map_mul, rename4, MvPolynomial.rename_C, MvPolynomial.rename_X,
    curvatureCoefficient_exchange h hF]

theorem plaquetteClosed_exchange (h : IsDoubleExchange σ) (U : Links (cubic n))
    (x : Site (cubic n)) (k l : Fin 4) :
    plaquetteClosed (cubic n) (link h U) (site h x) (σ k) (σ l) =
      plaquetteClosed (cubic n) U x k l := by
  simp only [plaquetteClosed, forward_site, link_site]

theorem plaquettePrinted_exchange (h : IsDoubleExchange σ) (U : Links (cubic n))
    (x : Site (cubic n)) (k l : Fin 4) :
    plaquettePrinted (cubic n) (link h U) (site h x) (σ k) (σ l) =
      plaquettePrinted (cubic n) U x k l := by
  simp only [plaquettePrinted, forward_site, link_site]

/-- A site action that is carried to itself by the exchange. -/
def Exchangeable (h : IsDoubleExchange σ)
    (S : Links (cubic n) → Site (cubic n) → Polynomial) : Prop :=
  ∀ U x, S (link h U) (site h x) = rename4 σ (S U x)

theorem closedSource_exchangeable (h : IsDoubleExchange σ) (g1 g2 : ℂ) :
    Exchangeable (n := n) h fun U x ↦ closedSource (cubic n) U x g1 g2 := fun U x ↦ by
  simp only [closedSource, source, map_add, rename_cosmological h,
    rename_einsteinCartan h (plaquetteClosed_exchange h U x)]

theorem printedSource_exchangeable (h : IsDoubleExchange σ) (g1 g2 : ℂ) :
    Exchangeable (n := n) h fun U x ↦ printedSource (cubic n) U x g1 g2 := fun U x ↦ by
  simp only [printedSource, source, map_add, rename_cosmological h,
    rename_einsteinCartan h (plaquettePrinted_exchange h U x)]

/-! ## Moments -/

/-- The induced map of coframe coordinates. -/
def aux (h : IsDoubleExchange σ) (a : Auxiliary (cubic n)) : Auxiliary (cubic n) :=
  (site h a.1, σ a.2.1, a.2.2)

theorem aux_aux (h : IsDoubleExchange σ) (a : Auxiliary (cubic n)) : aux h (aux h a) = a := by
  unfold aux
  simp only [site_site, h.invol]

def auxEquiv (h : IsDoubleExchange σ) : Equiv.Perm (Auxiliary (cubic n)) :=
  ⟨aux h, aux h, aux_aux h, aux_aux h⟩

theorem relabel_ordered (h : IsDoubleExchange σ) (U : Links (cubic n))
    (w : List (Auxiliary (cubic n))) :
    relabel (cubic n) (site h) (orderedCoframe (cubic n) U w) =
      orderedCoframe (cubic n) (link h U) (w.map (aux h)) := by
  unfold orderedCoframe
  rw [List.foldl_map]
  suffices H : ∀ B : Grassmann (cubic n), relabel (cubic n) (site h)
      (w.foldl (fun B a ↦ B * coframe (cubic n) U a.1 a.2.1 a.2.2) B) =
      w.foldl (fun B a ↦ B * coframe (cubic n) (link h U) (aux h a).1 (aux h a).2.1 (aux h a).2.2)
        (relabel (cubic n) (site h) B) by
    rw [H, map_one]
  induction w with
  | nil => intro B; rfl
  | cons a w ih =>
    intro B
    rw [List.foldl_cons, List.foldl_cons, ih, map_mul, relabel_coframe]
    rfl

theorem relabel_dirac (h : IsDoubleExchange σ) (U : Links (cubic n))
    (J : Auxiliary (cubic n) → ℂ) :
    relabel (cubic n) (site h) (diracCoframeExp (cubic n) U J) =
      diracCoframeExp (cubic n) (link h U) (J ∘ aux h) := by
  unfold diracCoframeExp
  rw [map_nilExp, globalMatrix_eq9, globalMatrix_eq9, map_sum]
  congr 1
  refine Fintype.sum_equiv (auxEquiv h) _ _ fun a ↦ ?_
  rw [map_smul, relabel_coframe]
  change _ = J (aux h (aux h a)) • coframe _ _ (aux h a).1 (aux h a).2.1 (aux h a).2.2
  rw [aux_aux]
  rfl

theorem relabel_source (h : IsDoubleExchange σ)
    {S : Links (cubic n) → Site (cubic n) → Polynomial} (hS : Exchangeable h S)
    (U : Links (cubic n)) :
    relabel (cubic n) (site h) (sourceWordExp (cubic n) U (S U)) =
      sourceWordExp (cubic n) (link h U) (S (link h U)) := by
  unfold sourceWordExp
  rw [map_nilExp, map_sum]
  congr 1
  refine Fintype.sum_equiv (site h) _ _ fun x ↦ ?_
  rw [hS U x]
  let v := (bilinearAlgebra (cubic n)).val
  have key : ((relabel (cubic n) (site h)).comp
      (v.comp (MvPolynomial.aeval (localCoframe (cubic n) U x)))) =
      (v.comp (MvPolynomial.aeval (localCoframe (cubic n) (link h U) (site h x)))).comp
        (rename4 σ) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, rename4, MvPolynomial.rename_X]
    exact relabel_coframe h U x a.1 a.2
  exact DFunLike.congr_fun key (S U x)

theorem orderedSource_exchange (h : IsDoubleExchange σ)
    {S : Links (cubic n) → Site (cubic n) → Polynomial} (hS : Exchangeable h S)
    (J : Auxiliary (cubic n) → ℂ) (w : List (Auxiliary (cubic n))) (U : Links (cubic n)) :
    orderedSourceValue (cubic n) (link h U) (S (link h U)) (J ∘ aux h) (w.map (aux h)) =
      orderedSourceValue (cubic n) U (S U) J w := by
  unfold orderedSourceValue
  rw [← relabel_ordered, ← relabel_dirac, ← relabel_source h hS, ← map_mul, ← map_mul,
    relabel_berezin]

/-- The conditions on a source under which its moments are Haar integrals of integrable
functions. Both curvature words satisfy them. -/
structure Regular (S : Links (cubic n) → Site (cubic n) → Polynomial) : Prop where
  constantCoeff : ∀ U x, (S U x).constantCoeff = 0
  continuous : ∀ x α, Continuous fun U ↦ (S U x).coeff α

theorem closedSource_regular (g1 g2 : ℂ) :
    Regular (n := n) fun U x ↦ closedSource (cubic n) U x g1 g2 :=
  ⟨fun U x ↦ closedSource_constantCoeff _ U x g1 g2,
    fun x α ↦ closed_source_coeff_continuous _ x g1 g2 α⟩

theorem printedSource_regular (g1 g2 : ℂ) :
    Regular (n := n) fun U x ↦ printedSource (cubic n) U x g1 g2 :=
  ⟨fun U x ↦ printedSource_constantCoeff _ U x g1 g2,
    fun x α ↦ printed_source_coeff_continuous _ x g1 g2 α⟩

variable {S : Links (cubic n) → Site (cubic n) → Polynomial}

/-- **Every coframe moment is unchanged by the exchange**, at every source `J`. -/
theorem coframeMoment_exchange (h : IsDoubleExchange σ) (hS : Exchangeable h S) (hR : Regular S)
    (J : Auxiliary (cubic n) → ℂ) (w : List (Auxiliary (cubic n))) :
    coframeMoment (cubic n) S (J ∘ aux h) (w.map (aux h)) = coframeMoment (cubic n) S J w := by
  unfold coframeMoment
  rw [← link_integral h _ (orderedSource_integrable (cubic n) 1 one_pos 1 (by norm_num) S
    hR.constantCoeff hR.continuous _ _).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ orderedSource_exchange h hS J w U)

theorem coframeMoment_exchange_zero (h : IsDoubleExchange σ) (hS : Exchangeable h S)
    (hR : Regular S) (w : List (Auxiliary (cubic n))) :
    coframeMoment (cubic n) S 0 (w.map (aux h)) = coframeMoment (cubic n) S 0 w :=
  coframeMoment_exchange h hS hR 0 w

/-! ## The metric correlator -/

/-- Unnormalised mean of `Σ_i e^i_μ e^i_ν` at `x`, at zero source. -/
def metricOne (S : Links (cubic n) → Site (cubic n) → Polynomial) (x : Site (cubic n))
    (μ ν : Fin 4) : ℂ :=
  ∑ i, coframeMoment (cubic n) S 0 [(x, μ, i), (x, ν, i)]

/-- Unnormalised two-point function of the composite metric at zero source. -/
def metricTwo (S : Links (cubic n) → Site (cubic n) → Polynomial) (x y : Site (cubic n))
    (μ ν ρ τ : Fin 4) : ℂ :=
  ∑ j, ∑ i, coframeMoment (cubic n) S 0 [(x, μ, i), (x, ν, i), (y, ρ, j), (y, τ, j)]

/-- The connected metric correlator, normalised by the partition function. It is the right side
of `connected_metric_eval` at zero source (`connected_eq_partial`), and zero by convention when
the partition function vanishes. -/
def connected (S : Links (cubic n) → Site (cubic n) → Polynomial) (x y : Site (cubic n))
    (μ ν ρ τ : Fin 4) : ℂ :=
  metricTwo S x y μ ν ρ τ / coframeMoment (cubic n) S 0 [] -
    metricOne S x μ ν / coframeMoment (cubic n) S 0 [] *
      (metricOne S y ρ τ / coframeMoment (cubic n) S 0 [])

open MvPolynomial in
theorem connected_eq_partial (s : ℝ) (hs : 0 < s) (v : NNReal) (hv : (v : ℝ) = s ^ 2)
    (hR : Regular S) (x y : Site (cubic n)) (μ ν ρ τ : Fin 4)
    (hz : eval 0 (sourceGeneratingPolynomial (cubic n) s hs v hv S hR.constantCoeff
      hR.continuous) ≠ 0) :
    let Z := sourceGeneratingPolynomial (cubic n) s hs v hv S hR.constantCoeff hR.continuous
    connected S x y μ ν ρ τ =
      (eval 0 Z * eval 0 (metricPartial _ y ρ τ (metricPartial _ x μ ν Z)) -
        eval 0 (metricPartial _ x μ ν Z) * eval 0 (metricPartial _ y ρ τ Z)) / eval 0 Z ^ 2 := by
  intro Z
  have e : eval 0 Z = coframeMoment (cubic n) S 0 [] :=
    sourceGenerating_ordered (cubic n) s hs v hv S hR.constantCoeff hR.continuous 0 []
  rw [connected_metric_eval (cubic n) s hs v hv S hR.constantCoeff hR.continuous 0 x y μ ν ρ τ hz]
  change _ = _ / eval 0 Z - _ / eval 0 Z * (_ / eval 0 Z)
  rw [e]
  rfl

theorem connected_exchange (h : IsDoubleExchange σ) (hS : Exchangeable h S) (hR : Regular S)
    (x y : Site (cubic n)) (μ ν ρ τ : Fin 4) :
    connected S (site h x) (site h y) (σ μ) (σ ν) (σ ρ) (σ τ) = connected S x y μ ν ρ τ := by
  have h1 : ∀ x μ ν, metricOne S (site h x) (σ μ) (σ ν) = metricOne S x μ ν := fun x μ ν ↦
    Finset.sum_congr rfl fun i _ ↦ coframeMoment_exchange_zero h hS hR [(x, μ, i), (x, ν, i)]
  have h2 : metricTwo S (site h x) (site h y) (σ μ) (σ ν) (σ ρ) (σ τ) =
      metricTwo S x y μ ν ρ τ :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      coframeMoment_exchange_zero h hS hR [(x, μ, i), (x, ν, i), (y, ρ, j), (y, τ, j)]
  unfold connected
  rw [h1, h1, h2]

/-- Fourier transform of the connected correlator at lattice momentum `p`, summed over both
sites, so that no translation invariance is presupposed. Relative to the usual transform in the
separation it carries a factor of the number of sites. -/
def kernel (S : Links (cubic n) → Site (cubic n) → Polynomial) (p : Fin 4 → ZMod n)
    (μ ν ρ τ : Fin 4) : ℂ :=
  ∑ x : Site (cubic n), ∑ y : Site (cubic n),
    ZMod.stdAddChar (∑ α, p α * ((x α : ZMod n) - (y α : ZMod n))) * connected S x y μ ν ρ τ

theorem kernel_exchange (h : IsDoubleExchange σ) (hS : Exchangeable h S) (hR : Regular S)
    (p : Fin 4 → ZMod n) (μ ν ρ τ : Fin 4) :
    kernel S (p ∘ σ) (σ μ) (σ ν) (σ ρ) (σ τ) = kernel S p μ ν ρ τ := by
  unfold kernel
  rw [← Equiv.sum_comp (site h)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Equiv.sum_comp (site h)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [connected_exchange h hS hR]
  congr 2
  exact Equiv.sum_comp σ fun α ↦ p α * ((x α : ZMod n) - (y α : ZMod n))

/-! ## The kernel as a matrix on the ten metric components -/

theorem orderedCoframe_swap (L : Torus) (U : Links L) (w₁ w₂ : List (Auxiliary L))
    (a b : Auxiliary L) :
    orderedCoframe L U (w₁ ++ a :: b :: w₂) = orderedCoframe L U (w₁ ++ b :: a :: w₂) := by
  unfold orderedCoframe
  simp only [List.foldl_append, List.foldl_cons]
  rw [mul_assoc, (coframes_commute L U a.1 b.1 a.2.1 a.2.2 b.2.1 b.2.2).eq, ← mul_assoc]

theorem coframeMoment_swap (w₁ w₂ : List (Auxiliary (cubic n))) (a b : Auxiliary (cubic n)) :
    coframeMoment (cubic n) S 0 (w₁ ++ a :: b :: w₂) =
      coframeMoment (cubic n) S 0 (w₁ ++ b :: a :: w₂) := by
  unfold coframeMoment orderedSourceValue
  simp only [orderedCoframe_swap (cubic n) _ w₁ w₂ a b]

theorem connected_symm (x y : Site (cubic n)) (μ ν ρ τ : Fin 4) :
    connected S x y μ ν ρ τ = connected S x y ν μ ρ τ ∧
      connected S x y μ ν ρ τ = connected S x y μ ν τ ρ := by
  have h1 : ∀ x μ ν, metricOne S x μ ν = metricOne S x ν μ := fun x μ ν ↦
    Finset.sum_congr rfl fun i _ ↦ coframeMoment_swap [] [] (x, μ, i) (x, ν, i)
  have h2 : metricTwo S x y μ ν ρ τ = metricTwo S x y ν μ ρ τ :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      coframeMoment_swap [] [(y, ρ, j), (y, τ, j)] (x, μ, i) (x, ν, i)
  have h3 : metricTwo S x y μ ν ρ τ = metricTwo S x y μ ν τ ρ :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      coframeMoment_swap [(x, μ, i), (x, ν, i)] [] (y, ρ, j) (y, τ, j)
  unfold connected
  exact ⟨by rw [h1 x μ ν, h2], by rw [h1 y ρ τ, h3]⟩

/-- The kernel as a matrix indexed by unordered pairs of axes. -/
def kernelMatrix (S : Links (cubic n) → Site (cubic n) → Polynomial) (p : Fin 4 → ZMod n) :
    Matrix (Sym2 (Fin 4)) (Sym2 (Fin 4)) ℂ :=
  fun a b ↦ Sym2.lift₂ ⟨fun μ ν ρ τ ↦ kernel S p μ ν ρ τ, fun μ ν ρ τ ↦ by
    unfold kernel
    constructor <;> refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    · rw [(connected_symm x y μ ν ρ τ).1]
    · rw [(connected_symm x y μ ν ρ τ).2]⟩ a b

/-- The induced permutation of unordered pairs of axes. -/
def pairPerm (h : IsDoubleExchange σ) : Equiv.Perm (Sym2 (Fin 4)) where
  toFun := Sym2.map σ
  invFun := Sym2.map σ
  left_inv a := by
    rw [Sym2.map_map]
    exact (congrArg (fun f ↦ Sym2.map f a) (funext h.invol)).trans (congrFun Sym2.map_id' a)
  right_inv a := by
    rw [Sym2.map_map]
    exact (congrArg (fun f ↦ Sym2.map f a) (funext h.invol)).trans (congrFun Sym2.map_id' a)

theorem kernelMatrix_exchange (h : IsDoubleExchange σ) (hS : Exchangeable h S) (hR : Regular S)
    (p : Fin 4 → ZMod n) :
    (kernelMatrix S (p ∘ σ)).submatrix (pairPerm h) (pairPerm h) = kernelMatrix S p := by
  ext a b
  induction a, b using Sym2.inductionOn₂ with
  | _ μ ν ρ τ => exact kernel_exchange h hS hR p μ ν ρ τ

/-- **The inverse kernel transforms the same way.** Where the kernel is singular the matrix
inverse is zero by convention and the statement has no content. -/
theorem inverse_exchange (h : IsDoubleExchange σ) (hS : Exchangeable h S) (hR : Regular S)
    (p : Fin 4 → ZMod n) :
    ((kernelMatrix S (p ∘ σ))⁻¹).submatrix (pairPerm h) (pairPerm h) = (kernelMatrix S p)⁻¹ := by
  rw [← kernelMatrix_exchange h hS hR p, Matrix.inv_submatrix_equiv]

/-! ## Time and space along an axis -/

/-- The quadratic form of a matrix on metric components. -/
def form (A : Matrix (Sym2 (Fin 4)) (Sym2 (Fin 4)) ℂ) (w : Sym2 (Fin 4) → ℂ) : ℂ := w ⬝ᵥ A *ᵥ w

private theorem form_submatrix (e : Equiv.Perm (Sym2 (Fin 4)))
    (A : Matrix (Sym2 (Fin 4)) (Sym2 (Fin 4)) ℂ) (w : Sym2 (Fin 4) → ℂ) :
    form (A.submatrix e e) (w ∘ e) = form A w := by
  unfold form
  rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  exact Equiv.sum_comp e fun a ↦ w a * (A *ᵥ w) a

/-- A component that the exchange preserves up to sign has the same kernel, and the same inverse
kernel, at a momentum and at the exchanged momentum. -/
theorem form_exchange (h : IsDoubleExchange σ) (hS : Exchangeable h S) (hR : Regular S)
    (p : Fin 4 → ZMod n) {w : Sym2 (Fin 4) → ℂ}
    (hw : w ∘ pairPerm h = w ∨ w ∘ pairPerm h = -w) :
    form (kernelMatrix S (p ∘ σ)) w = form (kernelMatrix S p) w ∧
      form (kernelMatrix S (p ∘ σ))⁻¹ w = form (kernelMatrix S p)⁻¹ w := by
  have sq : ∀ A, form A (w ∘ pairPerm h) = form A w := fun A ↦ by
    rcases hw with hw | hw <;> rw [hw]
    simp only [form, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  constructor
  · rw [← kernelMatrix_exchange h hS hR p, ← form_submatrix (pairPerm h), sq]
  · rw [← inverse_exchange h hS hR p, ← form_submatrix (pairPerm h), sq]

/-- The case of a momentum along one axis and along its partner. -/
theorem form_axis (h : IsDoubleExchange σ) (hS : Exchangeable h S) (hR : Regular S) (μ : Fin 4)
    (k : ZMod n) {w : Sym2 (Fin 4) → ℂ} (hw : w ∘ pairPerm h = w ∨ w ∘ pairPerm h = -w) :
    form (kernelMatrix S (Pi.single (σ μ) k)) w = form (kernelMatrix S (Pi.single μ k)) w ∧
      form (kernelMatrix S (Pi.single (σ μ) k))⁻¹ w =
        form (kernelMatrix S (Pi.single μ k))⁻¹ w := by
  have hp : (Pi.single (σ μ) k : Fin 4 → ZMod n) = Pi.single μ k ∘ σ := by
    funext ν
    have e : ν = σ μ ↔ σ ν = μ := ⟨fun H ↦ by rw [H, h.invol], fun H ↦ by rw [← H, h.invol]⟩
    simp only [Function.comp_apply, Pi.single_apply, e]
  rw [hp]
  exact form_exchange h hS hR (Pi.single μ k) hw

/-- The off-diagonal polarisation `h_ab`. -/
def cross (a b : Fin 4) : Sym2 (Fin 4) → ℂ := Pi.single s(a, b) 1

/-- The diagonal polarisation `h_aa − h_bb`. -/
def plus (a b : Fin 4) : Sym2 (Fin 4) → ℂ := Pi.single s(a, a) 1 - Pi.single s(b, b) 1

/-- A spatial axis `j` with the two axes transverse to it, axis 0 being time. -/
def IsTransverse (j a b : Fin 4) : Prop :=
  (j, a, b) = (3, 1, 2) ∨ (j, a, b) = (1, 2, 3) ∨ (j, a, b) = (2, 1, 3)

theorem IsTransverse.exchange {j a b : Fin 4} (t : IsTransverse j a b) :
    ∃ σ : Equiv.Perm (Fin 4), IsDoubleExchange σ ∧ σ 0 = j ∧ σ a = b ∧ σ b = a := by
  rcases t with t | t | t <;> obtain ⟨rfl, rfl, rfl⟩ := by
    simpa only [Prod.mk.injEq] using t
  · exact ⟨_, .inl rfl, by decide, by decide, by decide⟩
  · exact ⟨_, .inr (.inl rfl), by decide, by decide, by decide⟩
  · exact ⟨_, .inr (.inr rfl), by decide, by decide, by decide⟩

private theorem single_pair (h : IsDoubleExchange σ) (a : Sym2 (Fin 4)) :
    (Pi.single a 1 : Sym2 (Fin 4) → ℂ) ∘ pairPerm h = Pi.single (pairPerm h a) 1 := by
  funext c
  have e : pairPerm h c = a ↔ c = pairPerm h a :=
    ⟨fun H ↦ by rw [← H]; exact ((pairPerm h).left_inv c).symm,
      fun H ↦ by rw [H]; exact (pairPerm h).left_inv a⟩
  simp only [Function.comp_apply, Pi.single_apply, e]

/-- **Time against space, off-diagonal polarisation.** For the action with the gauge-covariant
curvature word, at every coupling. -/
theorem cross_time_space (g1 g2 : ℂ) {j a b : Fin 4} (t : IsTransverse j a b) (k : ZMod n) :
    let K := kernelMatrix fun U x ↦ closedSource (cubic n) U x g1 g2
    form (K (Pi.single j k)) (cross a b) = form (K (Pi.single 0 k)) (cross a b) ∧
      form (K (Pi.single j k))⁻¹ (cross a b) = form (K (Pi.single 0 k))⁻¹ (cross a b) := by
  obtain ⟨σ, h, rfl, ha, hb⟩ := t.exchange
  refine form_axis h (closedSource_exchangeable h g1 g2) (closedSource_regular g1 g2) 0 k (.inl ?_)
  unfold cross
  rw [single_pair]
  change (Pi.single s(σ a, σ b) 1 : Sym2 (Fin 4) → ℂ) = _
  rw [ha, hb, Sym2.eq_swap]

/-- **Time against space, diagonal polarisation.** -/
theorem plus_time_space (g1 g2 : ℂ) {j a b : Fin 4} (t : IsTransverse j a b) (k : ZMod n) :
    let K := kernelMatrix fun U x ↦ closedSource (cubic n) U x g1 g2
    form (K (Pi.single j k)) (plus a b) = form (K (Pi.single 0 k)) (plus a b) ∧
      form (K (Pi.single j k))⁻¹ (plus a b) = form (K (Pi.single 0 k))⁻¹ (plus a b) := by
  obtain ⟨σ, h, rfl, ha, hb⟩ := t.exchange
  refine form_axis h (closedSource_exchangeable h g1 g2) (closedSource_regular g1 g2) 0 k (.inr ?_)
  unfold plus
  change (Pi.single s(a, a) 1 : Sym2 (Fin 4) → ℂ) ∘ pairPerm h -
    (Pi.single s(b, b) 1 : Sym2 (Fin 4) → ℂ) ∘ pairPerm h = _
  rw [single_pair, single_pair, neg_sub]
  change (Pi.single s(σ a, σ a) 1 : Sym2 (Fin 4) → ℂ) - Pi.single s(σ b, σ b) 1 = _
  rw [ha, hb]

end
end SKEFTHawking.ADW.FiniteGrassmannAxisExchange
