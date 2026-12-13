import Mathlib.Analysis.ODE.Gronwall
import SKEFTHawking.PinPlusClosedSpectrum
import SKEFTHawking.PinPlusGaussDeck
import SKEFTHawking.ADW.FiniteGrassmannCoframe

/-!
# An antipodal parallel transport test for the round signed quotient

Along a great semicircle the tangent return fixes the direction of travel and
negates all three transverse axes. The two signed spinor returns have the
same square. They differ on every nonzero initial vector. On axis 3 the
actual ADW gamma matrices give a test for which signed return has the
Ising phase in the closed spectral model.

The connection here is the restricted ambient one in PinPlusGaussConnection.
No physical choice of lift, comparison with an independent intrinsic bundle
or bordism invariance follows from this loop calculation.
-/

namespace SKEFTHawking.PinPlusSymbol.Semicircle
open PinPlusSpectralRealization PinPlusSpinorRestriction PinPlusSpinorTower
open PinPlusAngularOperator ADW.FiniteGrassmannCoframe Matrix
noncomputable section

def path (i : Fin 4) (t : ℝ) : UnitSphere :=
  ⟨(Real.cos t, Pi.single i (Real.sin t)), by
    simp [Pi.single_apply,ite_pow,Real.cos_sq_add_sin_sq]⟩

def speed (i : Fin 4) (t : ℝ) : R5 := (-Real.sin t, Pi.single i (Real.cos t))

theorem velocity (i : Fin 4) (t : ℝ) :
    HasDerivAt (fun s ↦ (path i s).val) (speed i t) t := by
  refine (Real.hasDerivAt_cos t).prodMk ?_
  apply hasDerivAt_pi.mpr
  intro j
  by_cases h : i = j
  · subst j
    simpa using Real.hasDerivAt_sin t
  · simpa [Ne.symm h] using hasDerivAt_const t (0 : ℝ)

theorem orthogonal (i : Fin 4) (t : ℝ) : dot (path i t).val (speed i t) = 0 := by
  simp [dot,path,speed,Pi.single_apply]
  ring

/-- Along the meridian the longitudinal tangent rotates with the path.
The other three coordinate vectors stay fixed in the ambient space. -/
def frame (i j : Fin 4) (t : ℝ) : R5 :=
  if j = i then speed i t else (0, Pi.single j 1)

theorem frame_tangent (i j : Fin 4) (t : ℝ) :
    dot (path i t).val (frame i j t) = 0 := by
  unfold frame
  split
  · exact orthogonal i t
  · rename_i h
    simp [dot,path,Pi.single_apply,h]

theorem frame_parallel (i j : Fin 4) (t : ℝ) :
    DifferentiableAt ℝ (frame i j) t ∧
    tangent (path i t) (deriv (frame i j) t) = 0 := by
  by_cases h : j = i
  · subst j
    have d : HasDerivAt (frame i i) (-(path i t).val) t := by
      unfold frame
      simp only [if_true]
      refine (Real.hasDerivAt_sin t).neg.prodMk ?_
      apply hasDerivAt_pi.mpr
      intro k
      by_cases hk : k = i
      · subst k
        simpa [path] using Real.hasDerivAt_cos t
      · simpa [path,hk] using hasDerivAt_const t (0 : ℝ)
    refine ⟨d.differentiableAt, ?_⟩
    have he : dot (path i t).val (-(path i t).val) = -1 := by
      simpa [dot,add_comm] using congrArg Neg.neg (dot_self (path i t))
    rw [d.deriv,tangent,he,neg_one_smul,sub_self]
  · unfold frame
    simp [h,tangent,dot]

/-- The differential of the deck map negates the ambient endpoint vector. -/
theorem frame_return (i j : Fin 4) :
    -frame i j Real.pi = if j = i then frame i j 0 else -frame i j 0 := by
  by_cases h : j = i
  · ext <;> simp [frame,h,speed,Pi.single_apply]
    split <;> simp
  · simp [frame,h]

theorem fixed_symbol (i : Fin 4) (t : ℝ) (v : Spinor) :
    symbol (path i t) (speed i t) v = C i v := by
  let a : C5 := (1,0)
  let b : C5 := (0, Pi.single i 1)
  let c : ℂ := Real.cos t
  let s : ℂ := Real.sin t
  have hab := clifford_anticomm b a v
  simp [a,b] at hab
  have ha : coords (path i t) = c • a + s • b := by
    ext <;> simp [coords,path,c,s,a,b,Pi.single_apply,apply_ite Complex.ofReal]
  have hb : complexify (speed i t) = (-s) • a + c • b := by
    ext <;> simp [complexify,speed,c,s,a,b,Pi.single_apply,apply_ite Complex.ofReal]
  have ha2 : clifford a (clifford a v) = v := by rw [clifford_square];simp [a]
  have hb2 : clifford b (clifford b v) = v := by
    rw [clifford_square];simp [b,Pi.single_apply,ite_pow]
  have hba : clifford b (clifford a v) = -(clifford a (clifford b v)) :=
    eq_neg_of_add_eq_zero_left hab
  have hcs : c^2 + s^2 = 1 := by
    dsimp [c,s]
    exact_mod_cast Real.cos_sq_add_sin_sq t
  rw [symbol_eq,orthogonal,Complex.ofReal_zero,zero_smul,sub_zero,ha,hb]
  change _ = clifford a (clifford b v)
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,ha2,hb2,hba]
  linear_combination (norm := module) hcs • (clifford a (clifford b v))

theorem C_square (i : Fin 4) (v : Spinor) : C i (C i v) = -v := by
  have h := symbol_square (path i 0) (speed i 0) v
  rw [fixed_symbol, fixed_symbol,orthogonal] at h
  simpa [dot,speed,Pi.single_apply] using h

def meridianSpinor (i : Fin 4) (v : Spinor) (t : ℝ) : Spinor :=
  (Real.cos (t/2) : ℂ) • v - (Real.sin (t/2) : ℂ) • C i v

/-- In the restricted ambient trivialization the connection adds half the symbol. -/
theorem parallel (i : Fin 4) (v : Spinor) (t : ℝ) :
    HasDerivAt (meridianSpinor i v)
      (-(1/2 : ℂ) • symbol (path i t) (speed i t) (meridianSpinor i v t)) t := by
  have d := (hasDerivAt_id' t).div_const 2
  refine (((d.cos.ofReal_comp.smul_const v).sub
    (d.sin.ofReal_comp.smul_const (C i v))).congr_deriv ?_)
  rw [fixed_symbol,meridianSpinor,map_sub,map_smul,map_smul,C_square]
  push_cast
  module

theorem start (i : Fin 4) (v : Spinor) : meridianSpinor i v 0 = v := by
  simp [meridianSpinor]

/-- Solutions on the closed semicircle need only a right derivative before the endpoint. -/
theorem unique (i : Fin 4) (v : Spinor) {u : ℝ → Spinor}
    (h₀ : u 0 = v) (hc : ContinuousOn u (Set.Icc 0 Real.pi))
    (hd : ∀ t ∈ Set.Ico 0 Real.pi, HasDerivWithinAt u
      (-(correction (path i t) (speed i t) (u t))) (Set.Ici t) t) :
    Set.EqOn u (meridianSpinor i v) (Set.Icc 0 Real.pi) := by
  let A := LinearMap.toContinuousLinearMap ((-(1/2 : ℂ)) • C i)
  have hd' (t) (ht : t ∈ Set.Ico 0 Real.pi) :
      HasDerivWithinAt u (A (u t)) (Set.Ici t) t := by
    change HasDerivWithinAt u ((-(1/2 : ℂ)) • C i (u t)) _ _
    simpa only [correction_apply,fixed_symbol,neg_smul] using hd t ht
  have hp (t) : HasDerivAt (meridianSpinor i v) (A (meridianSpinor i v t)) t := by
    change HasDerivAt _ ((-(1/2 : ℂ)) • C i (meridianSpinor i v t)) _
    rw [← fixed_symbol i t]
    exact parallel i v t
  have he := dist_le_of_trajectories_ODE (v := fun _ ↦ A)
    (δ := 0) (fun _ ↦ A.lipschitz) hc hd'
    (continuous_iff_continuousAt.mpr fun t ↦ (hp t).continuousAt).continuousOn
    (fun t _ ↦ (hp t).hasDerivWithinAt) (by simp [h₀,start])
  intro t ht
  exact dist_le_zero.mp (by simpa using he t ht)

theorem finish (i : Fin 4) (v : Spinor) : meridianSpinor i v Real.pi = -C i v := by
  simp [meridianSpinor, Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem endpoints (i : Fin 4) : path i Real.pi = antipode (path i 0) := by
  ext <;> simp [path,antipode]

def returned (l : Deck.Sign) (i : Fin 4) (v : Spinor) :=
  Deck.action l (meridianSpinor i v Real.pi)

theorem return_formula (l : Deck.Sign) (i : Fin 4) (v : Spinor) :
    returned l i v = (l.firstSign : ℂ) • C i v := by
  simp [returned,finish,Deck.action]

theorem twice (l : Deck.Sign) (i : Fin 4) (v : Spinor) :
    returned l i (returned l i v) = -v := by
  rw [return_formula,return_formula,map_smul,C_square]
  simpa [Deck.action] using Deck.action_twice l (-v)

private def embed := Matrix.reindexAlgEquiv ℂ ℂ diracIndex

private theorem gamma3 : gamma 3 = embed (Matrix.fromBlocks 0 1 1 0) := by
  change embed (Matrix.fromBlocks 0 (q 3) (q 3)ᴴ 0) = _
  rw [show q 3 = 1 from rfl, Matrix.conjTranspose_one]

private theorem gamma3_sq : gamma 3 * gamma 3 = 1 := by
  rw [gamma3,← map_mul]
  simp [Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]

/-- The ADW chirality convention fixes the order and sign of this product. -/
theorem triple (v : Spinor) :
    C 3 v = (gamma 0 * gamma 1 * gamma 2) *ᵥ v := by
  have h : gamma 0 * gamma 1 * gamma 2 = gamma5 * gamma 3 := by
    rw [← gamma_order_chirality, Matrix.mul_assoc _ (gamma 3) (gamma 3),gamma3_sq,mul_one]
  rw [h]
  rw [gamma3, show gamma5 = embed (Matrix.fromBlocks 1 0 0 (-1)) from rfl, ← map_mul]
  simp only [Matrix.fromBlocks_multiply,zero_mul,mul_zero,zero_add,add_zero,one_mul,neg_mul]
  let act (t a b c d : ℂ) (u : Spinor) : Spinor :=
    ![t * u 0 + a * u 2 + b * u 3, t * u 1 + c * u 2 + d * u 3,
      d * u 0 - b * u 1 - t * u 2, a * u 1 - c * u 0 - t * u 3]
  have hc (z : C5) (u : Spinor) : clifford z u = act z.1
      (z.2 3 - Complex.I * z.2 2) (-z.2 1 - Complex.I * z.2 0)
      (z.2 1 - Complex.I * z.2 0) (z.2 3 + Complex.I * z.2 2) u := rfl
  change clifford (1,0) (clifford (0, Pi.single 3 1) v) = _
  rw [hc,hc]
  have m : embed (fromBlocks 0 1 (-1) 0) =
      !![0,0,1,0; 0,0,0,1; -1,0,0,0; 0,-1,0,0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> first | rfl | exact (neg_zero : -(0 : ℂ) = 0)
  rw [m]
  funext j
  fin_cases j <;> simp +decide [act,Matrix.cons_val,Matrix.cons_val',Matrix.mulVec,dotProduct,Fin.sum_univ_four]

open SymTFT

def pole (i : Fin 4) := Deck.splitSphere.symm (path i 0)

def lift (i : Fin 4) : Deck.Sheet (S4.toRP4 (pole i)) := ⟨pole i, rfl⟩

theorem other_end (i : Fin 4) :
    Deck.splitSphere (Deck.swap (lift i)).val = path i Real.pi := by
  rw [endpoints]
  change Deck.splitSphere (-(Deck.splitSphere.symm _)) = _
  rw [Deck.split_neg,Equiv.apply_symm_apply]

theorem closed_return (l : Deck.Sign) (v : Spinor) :
    Deck.place l (Deck.swap (lift 3)) (meridianSpinor 3 v Real.pi) =
      Deck.place l (lift 3) ((l.firstSign : ℂ) • ((gamma 0 * gamma 1 * gamma 2) *ᵥ v)) := by
  rw [← triple, ← return_formula, ← Deck.place_swap (l := l) (lift 3) (returned l 3 v)]
  unfold returned
  rw [Deck.action_twice]

open PinPlusPolynomialSpan PinPlusSpectralResponse

theorem phase_iff (l : Deck.Sign) {v : Spinor} (hv : v ≠ 0) :
    Complex.exp (-(Real.pi : ℂ) * Complex.I * closedEta l 0 / 2) = AnomalyPhase.isingPhase ↔
    Deck.place l (Deck.swap (lift 3)) (meridianSpinor 3 v Real.pi) =
      Deck.place l (lift 3) (-((gamma 0 * gamma 1 * gamma 2) *ᵥ v)) := by
  rw [continued_phase l (analytic_closedEta l) (fun _ hs ↦ hasSum_closed l hs),
    closedPhase_eq, oneFieldPhase_eq_isingPhase_iff,closed_return,
    (Deck.place_bijective l (lift 3)).injective.eq_iff,← triple]
  have hn : C 3 v ≠ -C 3 v := by
    intro h
    have hh := congrArg (C 3) h
    rw [map_neg,C_square,neg_neg] at hh
    apply hv
    funext j
    exact CharZero.neg_eq_self_iff.mp (congrFun hh j)
  cases l <;> simp [Lift.firstSign,hn]

/-- One nonzero initial value suffices to discriminate the two signed returns. -/
theorem phase_iff_parallel_return (l : Deck.Sign) {v : Spinor} (hv : v ≠ 0) {u : ℝ → Spinor}
    (h₀ : u 0 = v) (hc : ContinuousOn u (Set.Icc 0 Real.pi))
    (hd : ∀ t ∈ Set.Ico 0 Real.pi, HasDerivWithinAt u
      (-(correction (path 3 t) (speed 3 t) (u t))) (Set.Ici t) t) :
    Complex.exp (-(Real.pi : ℂ) * Complex.I * closedEta l 0 / 2) = AnomalyPhase.isingPhase ↔
    Deck.place l (Deck.swap (lift 3)) (u Real.pi) =
      Deck.place l (lift 3) (-((gamma 0 * gamma 1 * gamma 2) *ᵥ v)) := by
  rw [unique 3 v h₀ hc hd (Set.right_mem_Icc.mpr Real.pi_pos.le)]
  exact phase_iff l hv

end
end SKEFTHawking.PinPlusSymbol.Semicircle
