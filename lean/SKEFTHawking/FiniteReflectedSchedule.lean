import SKEFTHawking.FiniteReflectedProcess
import SKEFTHawking.FiniteDephasingScheduleLindblad

/-! Reflected intervention processes with reset and block-dephasing gaps at a diagonal
faithful state. Each gap is one slice of a schedule, realized by the Kraus channel of the
reset and block-dephasing propagator at the slice's rates and duration. With any instrument
whose branches are reversible at the state, these steps form a realization. For every
central slice the chronological weights of the reflected process are the schedule kernel of
the history effects, hence positive semidefinite. When the central slice has the same rates
as a slice and twice its duration, they are the form kernel of the history effects under the
Heisenberg action of that slice, and the reconstructed space has the full dimension when the
single-intervention effects span all observables. A whole schedule acts on observables and
on states as the one slice of unit duration that carries its accumulated doses. -/

noncomputable section
open scoped ComplexOrder

namespace SKEFTHawking.FiniteDephasingSchedule
open FiniteKMSGeometry

/-- Two dephasing maps of a state with the same map are equal. -/
theorem Dephasing.ext_D {n : Type*} [Fintype n] [DecidableEq n] {S : Root n}
    {T T' : Dephasing S} (h : T.D = T'.D) : T = T' := by
  cases T
  cases T'
  cases h
  rfl

/-- The slice with the same rates and twice the duration. -/
def Slice.twice (h : Slice) : Slice where
  gamma := h.gamma
  eta := h.eta
  duration := 2 * h.duration
  gamma_nonneg := h.gamma_nonneg
  eta_nonneg := h.eta_nonneg
  duration_nonneg := mul_nonneg zero_le_two h.duration_nonneg

/-- The Heisenberg action of the slice with the same rates and twice the duration is the
action of the slice applied twice. -/
theorem observable_twice {n : Type*} [Fintype n] [DecidableEq n] {S : Root n}
    (T : Dephasing S) (h : Slice) (A : Matrix n n ℂ) :
    observable T [h.twice] A = observable T [h] (observable T [h] A) := by
  rw [← observable_append, observable, observable, alpha_append, beta_append,
    alpha_singleton, beta_singleton, alpha_singleton, beta_singleton, ← Real.exp_add,
    ← Real.exp_add]
  congr 3 <;> simp only [Slice.twice] <;> ring

/-- The Heisenberg action of every schedule is surjective. -/
theorem observable_surjective {n : Type*} [Fintype n] [DecidableEq n] {S : Root n}
    (T : Dephasing S) (s : Schedule) : Function.Surjective (observable T s) :=
  T.heisenberg_surjective (alpha_pos s).ne' (beta_pos s).ne'

/-- The one slice of unit duration that carries the accumulated reset and dephasing doses
of a schedule. -/
def mergedSlice (s : Schedule) : Slice where
  gamma := resetDose s
  eta := dephasingDose s
  duration := 1
  gamma_nonneg := resetDose_nonneg s
  eta_nonneg := dephasingDose_nonneg s
  duration_nonneg := zero_le_one

/-- The merged slice has the scalar of the schedule on the centered retained sector. -/
theorem alpha_mergedSlice (s : Schedule) : alpha [mergedSlice s] = alpha s := by
  rw [alpha_singleton, alpha]
  simp [mergedSlice]

/-- The merged slice has the scalar of the schedule on the dephased sector. -/
theorem beta_mergedSlice (s : Schedule) : beta [mergedSlice s] = beta s := by
  rw [beta_singleton, beta]
  simp [mergedSlice]

/-- The merged slice acts on observables as the schedule. -/
theorem observable_mergedSlice {n : Type*} [Fintype n] [DecidableEq n] {S : Root n}
    (T : Dephasing S) (s : Schedule) : observable T [mergedSlice s] = observable T s := by
  rw [observable, observable, alpha_mergedSlice, beta_mergedSlice]

/-- The merged slice acts on states as the schedule. -/
theorem scheduleState_mergedSlice {n : Type*} [Fintype n] [DecidableEq n] {S : Root n}
    (T : Dephasing S) (s : Schedule) : scheduleState T [mergedSlice s] = scheduleState T s := by
  rw [scheduleState, scheduleState, alpha_mergedSlice, beta_mergedSlice]

end SKEFTHawking.FiniteDephasingSchedule

namespace SKEFTHawking.FiniteReflectedProcess
open FinitePositiveKernel FiniteKMSGeometry FiniteDephasingSchedule
open QuantumNetwork GibbsBlockRelaxation

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] (ell : κ → n → ℝ)
variable (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) {o : ℕ}

/-- The Kraus map of the operators of a slice is the state action of the slice. -/
theorem krausMap_timeKraus (c : Slice) (X : Matrix n n ℂ) :
    krausMap (timeKraus ell w c.gamma c.eta c.duration) X =
      scheduleState (diagonalBlockDephasing ell w hw hsum) [c] X := by
  rw [scheduleState_singleton, time_state_eq_propagator ell w (fun i => (hw i).le) hsum
    _ _ _ c.gamma_nonneg c.eta_nonneg c.duration_nonneg]

variable (I : FiniteInstrument n o) (Φ J : Fin o → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
variable (hJ : ∀ k, (Root.ofWeights w hw hsum).ReversiblePair (Φ k) (J k))
variable (hI : ∀ a X, I.branch a X = Φ a X)

/-- The realization of an instrument with reversible branches at a diagonal faithful
state, with one slice of reset and block dephasing as each gap. -/
def sliceRealization : Realization (Root.ofWeights w hw hsum) o Slice :=
  Realization.ofKraus I Φ J hJ hI _
    (fun h => timeKraus ell w h.gamma h.eta h.duration)
    (fun h => time_normalized ell w (fun i => (hw i).le) hsum _ _ _ h.gamma_nonneg
      h.eta_nonneg h.duration_nonneg)
    (fun h => scheduleState (diagonalBlockDephasing ell w hw hsum) [h])
    (fun h => observable (diagonalBlockDephasing ell w hw hsum) [h])
    (fun h => schedulePair _ [h])
    (krausMap_timeKraus ell w hw hsum)

/-- The Heisenberg branches of the slice realization are the given ones. -/
theorem sliceRealization_branch (k : Fin o) :
    (sliceRealization ell w hw hsum I Φ J hJ hI).branch k = J k := rfl

/-- The Heisenberg gap of a slice is its schedule action. -/
theorem sliceRealization_gap (h : Slice) :
    (sliceRealization ell w hw hsum I Φ J hJ hI).gap h =
      observable (diagonalBlockDephasing ell w hw hsum) [h] := rfl

/-- For every central slice the chronological weights of the reflected process are the
schedule kernel of the history effects for the one-slice schedule of that slice. -/
theorem sliceRealization_kernel (c : Slice) (rs : List Slice) :
    (sliceRealization ell w hw hsum I Φ J hJ hI).kernel c rs =
      FiniteDephasingSchedule.kernel (diagonalBlockDephasing ell w hw hsum)
        ((sliceRealization ell w hw hsum I Φ J hJ hI).effect rs) [c] :=
  Realization.kernel_eq_insertedKernel _ c rs

/-- For every central slice the chronological weights of the reflected process are
positive semidefinite. -/
theorem sliceRealization_kernel_posSemidef (c : Slice) (rs : List Slice) :
    ((sliceRealization ell w hw hsum I Φ J hJ hI).kernel c rs).PosSemidef := by
  rw [sliceRealization_kernel]
  exact FiniteDephasingSchedule.kernel_posSemidef _ _ _

/-- With a central slice of the same rates as a slice and twice its duration, the
chronological weights of the reflected process are the form kernel of the history effects
under the Heisenberg action of that slice. -/
theorem sliceRealization_kernel_twice (h : Slice) (rs : List Slice) :
    (sliceRealization ell w hw hsum I Φ J hJ hI).kernel h.twice rs =
      (Root.ofWeights w hw hsum).formKernel fun u =>
        observable (diagonalBlockDephasing ell w hw hsum) [h]
          ((sliceRealization ell w hw hsum I Φ J hJ hI).effect rs u) :=
  Realization.kernel_eq_formKernel _ _ _ (schedulePair _ [h]).form_symm (observable_twice _ h)

/-- When the single-intervention effects span all observables, the space reconstructed
from the chronological weights with a central slice of the same rates as a slice and twice
its duration has the full dimension. -/
theorem finrank_sliceRealization (h : Slice) (rs : List Slice)
    (hspan : Submodule.span ℂ (Set.range fun k => J k 1) = ⊤) :
    Module.finrank ℂ (Space ((sliceRealization ell w hw hsum I Φ J hJ hI).kernel h.twice rs)
      (sliceRealization_kernel_posSemidef ell w hw hsum I Φ J hJ hI h.twice rs)) =
      Fintype.card n * Fintype.card n :=
  Realization.finrank_kernel _ _ _ (schedulePair _ [h]).form_symm (observable_twice _ h)
    hspan (observable_surjective _ [h])

end SKEFTHawking.FiniteReflectedProcess
