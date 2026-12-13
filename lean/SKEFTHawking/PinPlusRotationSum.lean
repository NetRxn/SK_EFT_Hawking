import SKEFTHawking.PinPlusRoundRotation
import SKEFTHawking.PinPlusRoundIBP
import SKEFTHawking.PinPlusSectorDomain

/-!
# Symmetry of the round angular operator

Sum over ordered coordinate pairs. Both the half-commutator [Γᵢ, Γⱼ]/2 and the
rotation vector change sign on swapping the indices, so this counts each
plane twice. The scalar shift cancels in the difference of the pairings.
-/

namespace SKEFTHawking.PinPlusRotationSum
open PinPlusSymbol PinPlusSpectralRealization PinPlusSpinorRestriction PinPlusAngularOperator
open PinPlusPolynomialSpan PinPlusSpinorTower PinPlusSpinorDerivatives MeasureTheory
open scoped InnerProductSpace
noncomputable section

open PinPlusRoundRotation

theorem dot_unit (p : UnitSphere) (i : Fin 5) : dot p.val (unit i) = coord p i := by
  cases i using Fin.cases <;> simp [dot,unit,coord,Pi.single_apply]

def vector (i j : Fin 5) (p : UnitSphere) : R5 :=
  coord p i • unit j - coord p j • unit i

theorem vector_tangent (i j : Fin 5) (p : UnitSphere) : dot p.val (vector i j p) = 0 := by
  have lin (a : ℝ) (v : R5) : dot p.val (a • v) = a * dot p.val v := by
    simp [dot, mul_add, Finset.mul_sum, mul_left_comm]
  have sub (a b : R5) : dot p.val (a-b) = dot p.val a - dot p.val b := by
    simp [dot,mul_sub,Finset.sum_sub_distrib];ring
  rw [vector,sub,lin,lin,dot_unit,dot_unit,mul_comm,sub_self]

def gamma (i : Fin 5) : Module.End ℂ Spinor := clifford (complexify (unit i))

def gen (i j : Fin 5) : Module.End ℂ Spinor :=
  gamma i * gamma j - (dot (unit i) (unit j) : ℂ) • 1

theorem gen_swap (i j : Fin 5) (u : Spinor) : gen j i u = - gen i j u := by
  have he : (complexify (unit j)).1 * (complexify (unit i)).1 +
      ∑ k, (complexify (unit j)).2 k * (complexify (unit i)).2 k =
      (dot (unit i) (unit j) : ℂ) := by simp [complexify,dot,mul_comm]
  have hf : dot (unit j) (unit i) = dot (unit i) (unit j) := by simp [dot,mul_comm]
  simp only [gen,gamma, LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,
    Module.End.one_apply, hf]
  rw [eq_sub_of_add_eq (clifford_anticomm _ _ _), he]
  module

private def pole (i : Fin 5) : UnitSphere := ⟨unit i, by
  cases i using Fin.cases <;> simp [unit,Pi.single_apply]⟩

theorem gen_skew (i j : Fin 5) (u v : Spinor) :
    pairing (gen i j u) v + pairing u (gen i j v) = 0 := by
  have h := symbol_skew (pole i) (unit j) u v
  rw [symbol_eq,symbol_eq] at h
  exact h

def partialAt (z : Jet) (i : Fin 5) := direction z (complexify (unit i))

theorem along_vector {f : UnitSphere → Spinor} {p : UnitSphere} {z : Jet}
    (h : represents f p z) (i j : Fin 5) :
    diff f p (vector i j p) = (coord p i : ℂ) • partialAt z j - (coord p j : ℂ) • partialAt z i := by
  rw [diff,(h.2 _).deriv,tangent,vector_tangent,zero_smul,sub_zero]
  simp only [vector,partialAt,direction,complexify,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub,
    Complex.ofReal_mul,sub_smul,mul_smul,Finset.sum_sub_distrib,smul_add,Finset.smul_sum]
  abel

private theorem grad_zero (z : Jet) : partialAt z 0 = z.dt := by
  simp [partialAt,direction,complexify,unit]

private theorem grad_succ (z : Jet) (i : Fin 4) : partialAt z i.succ = z.dx i := by
  simp [partialAt,direction,complexify,unit,Pi.single_apply,ite_smul]

private theorem gamma_zero : gamma 0 = normalGenerator.toLinearMap := by
  have h : complexify (unit 0) = (1,0) := by ext <;> simp [complexify, unit]
  rw [gamma,h];rfl

private theorem gamma_succ (i : Fin 4) : gamma i.succ = tangentGenerator i := by
  have h : complexify (unit i.succ) = (0,Pi.single i 1) := by
    ext <;> simp [complexify, unit, Pi.single_apply, apply_ite Complex.ofReal]
  rw [gamma,h];rfl

private theorem sum_gamma (p : UnitSphere) (v : Spinor) :
    ∑ i, (coord p i : ℂ) • gamma i v = clifford (coords p) v := by
  rw [Fin.sum_univ_succ,clifford_decompose]
  simp [gamma_zero,gamma_succ,coord,coords]

private theorem sum_flat (z : Jet) :
    ∑ i, gamma i (partialAt z i) = z.flat := by
  rw [Fin.sum_univ_succ]
  simp [grad_zero,grad_succ,gamma_zero,gamma_succ,Jet.flat]

private theorem sum_euler (p : UnitSphere) (z : Jet) :
    ∑ i, (coord p i : ℂ) • partialAt z i = z.euler (coords p) := by
  rw [Fin.sum_univ_succ]
  simp [grad_zero,grad_succ,coord,coords,Jet.euler]

private theorem sum_gen (p : UnitSphere) (z : Jet) :
    ∑ i, ∑ j, gen i j ((coord p i : ℂ) • partialAt z j) =
      clifford (coords p) z.flat - z.euler (coords p) := by
  have dd (i j : Fin 5) : (dot (unit i) (unit j) : ℂ) = if i=j then 1 else 0 := by
    rw [show dot (unit i) (unit j) = coord (pole i) j from dot_unit (pole i) j]
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [coord,pole,unit,Pi.single_apply,eq_comm,apply_ite Complex.ofReal]
  simp only [gen,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,
    Module.End.one_apply, Finset.sum_sub_distrib]
  simp only [dd,ite_smul,one_smul,zero_smul]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,map_smul,← Finset.smul_sum,
    ← map_sum,sum_flat,sum_gamma,sum_euler]

theorem rotation_sum (f : tower) (p : UnitSphere) :
    ∑ i, ∑ j, gen i j (diff f.val p (vector i j p)) =
      (2 : ℂ) • (angular f.val p + (2 : ℂ) • f.val p) := by
  obtain ⟨z,h⟩ := tower_rep f.property p
  have hswap : ∑ i, ∑ j, gen i j ((coord p j : ℂ) • partialAt z i) =
      -(∑ i, ∑ j, gen i j ((coord p i : ℂ) • partialAt z j)) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ gen_swap i j _
  simp only [along_vector h, map_sub, Finset.sum_sub_distrib]
  rw [hswap, sum_gen, angular_eq h, Jet.angular, h.1]
  module

def integrand (f g : tower) (i j : Fin 5) (p : UnitSphere) : ℂ :=
  pairing (gen i j (diff f.val p (vector i j p))) (g.val p) +
    pairing (gen i j (f.val p)) (diff g.val p (vector i j p))

private theorem sum_left (u : Fin 5 → Spinor) (v : Spinor) :
    ∑ i, pairing (u i) v = pairing (∑ i, u i) v := by
  simp only [pairing,Finset.sum_apply,star_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem sum_right (u : Spinor) (v : Fin 5 → Spinor) :
    ∑ i, pairing u (v i) = pairing u (∑ i, v i) := by
  simp only [pairing,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem sum_integrand (f g : tower) (p : UnitSphere) :
    ∑ i, ∑ j, integrand f g i j p =
      2 * (pairing ((operator f).val p) (g.val p) -
        pairing (f.val p) ((operator g).val p)) := by
  have hs (i j : Fin 5) : integrand f g i j p =
      pairing (gen i j (diff f.val p (vector i j p))) (g.val p) -
        pairing (f.val p) (gen i j (diff g.val p (vector i j p))) := by
    rw [integrand, sub_eq_add_neg, eq_neg_of_add_eq_zero_left (gen_skew i j (f.val p) _)]
  simp only [hs,Finset.sum_sub_distrib,sum_left,sum_right,rotation_sum]
  change _ = 2 * (pairing (angular f.val p) (g.val p) - pairing (f.val p) (angular g.val p))
  simp [pairing,mul_sub,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

attribute [local instance] sphere_compact

theorem inner_include (f g : tower) :
    inner ℂ (includeMode f) (includeMode g) = ∫ p, pairing (f.val p) (g.val p) ∂surface := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have h (u : tower) := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) surface
    (euclidean ⟨u.val, continuous_of_mem u.property⟩)
  filter_upwards [h f,h g] with p hp hq
  change includeMode f p = _ at hp
  change includeMode g p = _ at hq
  rw [hp,hq,EuclideanSpace.inner_eq_star_dotProduct]
  simp [euclidean, pairing, dotProduct, mul_comm]

private theorem integrable_pairing (f g : tower) :
    Integrable (fun p ↦ pairing (f.val p) (g.val p)) surface := by
  have hf := continuous_of_mem f.property
  have hg := continuous_of_mem g.property
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  unfold pairing
  fun_prop

private theorem ibp (f g : tower) (i j : Fin 5) :
    Integrable (integrand f g i j) surface ∧ (∫ p, integrand f g i j p ∂surface) = 0 := by
  by_cases hij : i = j
  · subst j
    have h (u : Spinor) : gen i i u = 0 := by
      have he : (2 : ℂ) • gen i i u = 0 := by
        rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp (gen_swap i i u)
      exact (smul_eq_zero.mp he).resolve_left (by norm_num)
    have hz : integrand f g i i = 0 := by funext p; simp [integrand,h,pairing]
    rw [hz]
    simp
  obtain ⟨r,v,h0,hpres,hr,hv,hd,ht⟩ := exists_rotation i j hij
  have he : v 0 = vector i j := funext ht
  have ht' : ∀ p, dot p.val (v 0 p) = 0 := by rw [he]; exact vector_tangent i j
  have h := surface_ibp r v h0 hpres hr hv hd ht' f g (gen i j)
  rw [he] at h
  exact h

/-- Formal symmetry on the dense polynomial domain in the actual round measure. -/
theorem symmetric (f g : tower) :
    inner ℂ (includeMode (operator f)) (includeMode g) =
      inner ℂ (includeMode f) (includeMode (operator g)) := by
  have hs (i : Fin 5) := integrable_finsetSum Finset.univ (f := integrand f g i)
    (fun j _ ↦ (ibp f g i j).1)
  have hz : (∫ p, ∑ i, ∑ j, integrand f g i j p ∂surface) = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ hs i)]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_finsetSum _ (fun j _ ↦ (ibp f g i j).1)]
    exact Finset.sum_eq_zero (fun j _ ↦ (ibp f g i j).2)
  simp only [sum_integrand, integral_const_mul, integral_sub (integrable_pairing _ _)
    (integrable_pairing _ _)] at hz
  rw [inner_include,inner_include]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by norm_num))

/-- The round cover operator is essentially self-adjoint on the polynomial tower. -/
theorem cover_selfAdjoint : IsSelfAdjoint coverOperator.closure :=
  coverOperator_closure_selfAdjoint symmetric

/-- For either deck sign, the projected angular operator on the signed polynomial
domain has self-adjoint graph closure. This does not identify the physical lift
or evaluate a regularized eta invariant. -/
theorem sector_selfAdjoint (l : PinPlusSymbol.Deck.Sign) :
    IsSelfAdjoint (sectorOperator l).closure :=
  sectorOperator_closure_selfAdjoint l symmetric

end
end SKEFTHawking.PinPlusRotationSum
