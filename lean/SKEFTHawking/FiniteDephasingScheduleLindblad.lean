import SKEFTHawking.FiniteGibbsBlockRelaxation
import SKEFTHawking.FiniteDephasingSchedule

/-! The reset and dephasing schedule as time evolution. The block expectation of a finite
signature is a compatible dephasing map for every faithful state whose square root it
fixes, in particular for every diagonal faithful state. For a diagonal faithful state the
state action of a slice is the propagator of the reset and block-dephasing generator at
the slice's rates and duration, a schedule is the composition of the propagators of its
slices, and its Heisenberg action is their trace dual. For a signature separating the
basis the block expectation is the diagonal part. -/

noncomputable section
open Matrix
open scoped ComplexOrder

namespace SKEFTHawking.FiniteDephasingSchedule
open FinitePositiveKernel FiniteKMSGeometry FiniteKMSSectors
open QuantumNetwork OpenSystems GibbsObservable DiagonalLindblad BlockConditionalExpectation
open GibbsBlockRelaxation

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] (ell : κ → n → ℝ)

/-- The block expectation of a signature is a compatible dephasing map for every faithful
state whose square root it fixes. -/
def blockDephasing (S : Root n) (hR : blockExpectation ell S.R = S.R) : Dephasing S where
  D := blockMap ell
  pair :=
    ⟨fun A X => by
        rw [blockMap_apply, blockMap_apply, ← blockKraus_heisenberg, Channel.trace_duality,
          blockKraus_action],
      fun A => by
        rw [Root.Gamma_apply, Root.Gamma_apply, blockMap_apply, blockMap_apply]
        exact expectation_bimodule ell _ A _ hR hR,
      fun A => by
        rw [blockMap_apply, blockMap_apply]
        exact (expectation_star ell A).symm⟩
  idem A := by rw [blockMap_apply, blockMap_apply, blockExpectation_idempotent]
  map_one := by
    rw [blockMap_apply]
    exact BlockConditionalExpectation.expectation_one ell
  posSemidef X hX := by
    rw [blockMap_apply, ← blockKraus_action]
    exact krausMap_posSemidef _ hX

theorem blockDephasing_D (S : Root n) (hR : blockExpectation ell S.R = S.R)
    (X : Matrix n n ℂ) : (blockDephasing ell S hR).D X = blockExpectation ell X :=
  blockMap_apply ell X

omit [Fintype n] in
/-- For a signature separating the basis the block expectation is the diagonal part. -/
theorem blockExpectation_eq_diagonalPart (hell : ∀ i j, rate ell i j = 0 → i = j)
    (X : Matrix n n ℂ) : blockExpectation ell X = diagonalPart X := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [blockExpectation, diagonalPart_apply]
  · have hr : rate ell i j ≠ 0 := fun e => h (hell i j e)
    simp [blockExpectation, diagonalPart_apply, h, hr]

variable (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)

/-- The block expectation as a dephasing map for a diagonal faithful state. -/
def diagonalBlockDephasing : Dephasing (Root.ofWeights w hw hsum) :=
  blockDephasing ell _ (by rw [Root.ofWeights_R]; exact block_diagonal ell _)

/-- For a diagonal faithful state the state action of one slice is the propagator of the reset and
block-dephasing generator at the slice's rates, for the slice's duration. -/
theorem scheduleState_singleton (h : Slice) (X : Matrix n n ℂ) :
    scheduleState (diagonalBlockDephasing ell w hw hsum) [h] X =
      lindbladPropagatorAction 0 (jumps ell w h.gamma h.eta) h.duration X := by
  rw [propagator_state ell w (fun i => (hw i).le) hsum _ _ _ h.gamma_nonneg h.eta_nonneg,
    scheduleState, Dephasing.state_apply, alpha_singleton, beta_singleton,
    Root.ofWeights_rho, diagonalBlockDephasing, blockDephasing_D]
  rfl

/-- Evolution through the slices of a schedule in order, head first. -/
def evolve (s : Schedule) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  s.foldl (fun Y h => lindbladPropagatorAction 0 (jumps ell w h.gamma h.eta) h.duration Y) X

/-- For a diagonal faithful state the state action of a schedule is the composition of the
propagators of its slices. -/
theorem scheduleState_eq_evolve (s : Schedule) (X : Matrix n n ℂ) :
    scheduleState (diagonalBlockDephasing ell w hw hsum) s X = evolve ell w s X := by
  induction s generalizing X with
  | nil => exact scheduleState_nil _ X
  | cons h t ih =>
    change scheduleState _ ([h] ++ t) X = _
    rw [scheduleState_append, scheduleState_singleton, ih]
    rfl

/-- For a diagonal faithful state the Heisenberg action of a schedule is the trace dual of the
evolution through its slices. -/
theorem trace_mul_evolve (s : Schedule) (A X : Matrix n n ℂ) :
    (A * evolve ell w s X).trace =
      (observable (diagonalBlockDephasing ell w hw hsum) s A * X).trace := by
  rw [← scheduleState_eq_evolve ell w hw hsum]
  exact (schedulePair _ s).dual A X

end SKEFTHawking.FiniteDephasingSchedule
