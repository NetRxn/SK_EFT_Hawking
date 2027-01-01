/-
# The Gallavotti-Cohen symmetry for entropy production

A rate function `I : ℝ → ℝ` for the entropy production per unit time satisfies the
Gallavotti-Cohen symmetry if

    I(-s) - I(s) = s        for all  s ∈ ℝ.

With `P(s) ∼ exp(-T · I(s))` one has `P(s) / P(-s) = exp(T · (I(-s) - I(s)))`, so the condition is
`P(s) / P(-s) ∼ exp(T · s)`, the long-time form of the fluctuation theorem. The sign is not a
convention. At a zero `s` of a nonnegative `I` the symmetry gives `I(-s) = s`, hence `0 ≤ s`: the
typical entropy production is not negative. With the opposite sign it would not be positive.

This file holds the algebra of the symmetry for real functions. The measures, the large deviation
principle and the derivation of the symmetry are in
`SKEFTHawking.CrooksAnalogHawking.EntropyProductionSign`, from `HasLDP.gallavottiCohen` at `β = 1`.
The form for work, `I(W) - I(-W) = -β W`, is `WFormGallavottiCohen` in `SKEFTGallavottiCohen.lean`.

References (cited from memory):
- G. Gallavotti and E. G. D. Cohen, Phys. Rev. Lett. 74, 2694 (1995)
- J. Kurchan, J. Phys. A 31, 3719 (1998)
- J. L. Lebowitz and H. Spohn, J. Stat. Phys. 95, 333 (1999), arXiv:cond-mat/9811220
- G. E. Crooks, Phys. Rev. E 60, 2721 (1999)
-/
import SKEFTHawking.CrooksAnalogHawking.HorizonDetailedBalance

namespace SKEFTHawking.CrooksAnalogHawking

/--
**Gallavotti-Cohen symmetry of a rate function for entropy production**:
`I(-s) - I(s) = s` for all `s`. With `P(s) ∼ exp(-T · I(s))` this is `P(s) / P(-s) ∼ exp(T · s)`.

The predicate is algebraic. It does not say that `I` is a rate function; for that see
`SKEFTHawking.LDP.HasLDP`. -/
def GallavottiCohenSymmetry (I : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, I (-s) - I s = s

/-- The linear function `-s / 2` satisfies the symmetry. It takes negative values, so it is not a
rate function; `gallavottiCohen_max_witness` is a nonnegative example. -/
theorem gallavottiCohen_linear_witness :
    GallavottiCohenSymmetry (fun s => -s / 2) := by
  intro s
  ring

/-- The nonnegative function `max (-s) 0` satisfies the symmetry. It vanishes for `s ≥ 0` and has
the smallest values allowed by `GallavottiCohenSymmetry.neg_le`. -/
theorem gallavottiCohen_max_witness :
    GallavottiCohenSymmetry (fun s => max (-s) 0) := by
  intro s
  rcases le_total s 0 with h | h
  · simp only [neg_neg]
    rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · simp only [neg_neg]
    rw [max_eq_left h, max_eq_right (by linarith)]
    ring

/-- The symmetry constrains only the difference `I(-s) - I(s)`, so it is preserved when a constant
is added to `I`. -/
theorem GallavottiCohenSymmetry.shift_invariant {I : ℝ → ℝ}
    (h : GallavottiCohenSymmetry I) (c : ℝ) :
    GallavottiCohenSymmetry (fun s => I s + c) := by
  intro s
  have := h s
  linarith

/-- **Zeros lie at nonnegative entropy production.** If a nonnegative function with the symmetry
vanishes at `s`, then `0 ≤ s`. -/
theorem GallavottiCohenSymmetry.nonneg_of_eq_zero {I : ℝ → ℝ} (h : GallavottiCohenSymmetry I)
    (hI : ∀ s, 0 ≤ I s) {s : ℝ} (h₀ : I s = 0) : 0 ≤ s := by
  linarith [h s, hI (-s)]

/-- **Negative entropy production has a cost.** A nonnegative function with the symmetry satisfies
`-s ≤ I(s)`. The bound says something for `s < 0`. -/
theorem GallavottiCohenSymmetry.neg_le {I : ℝ → ℝ} (h : GallavottiCohenSymmetry I)
    (hI : ∀ s, 0 ≤ I s) (s : ℝ) : -s ≤ I s := by
  linarith [h s, hI (-s)]

end SKEFTHawking.CrooksAnalogHawking
