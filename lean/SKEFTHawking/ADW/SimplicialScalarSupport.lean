import SKEFTHawking.ADW.SimplicialSelection

/-!
# Scalar-source support for ordered simplicial terms

At fixed links the Berezin integral selects top degree, and a charge exchange
preserving that integral excludes odd powers of the curvature word. The seven-site
result also requires cancellation under exchange of the suspension tips after
link aggregation. No tip symmetry at a given link assignment is assumed.
-/

namespace SKEFTHawking.ADW.SimplicialScalarSupport

open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin FiniteGrassmannEvaluation

variable {L : Torus} {a b k : ℕ}

section FixedLinks

variable {E Q B : Grassmann L}

/-- Exact degree constraint for an ordered product of volume, curvature and source powers. -/
theorem saturation (he : E ∈ grade L 8) (hq : Q ∈ grade L 4) (hb : B ∈ grade L 2)
    (hn : berezin L (E ^ a * Q ^ b * B ^ k) ≠ 0) :
    8 * a + 4 * b + 2 * k = 8 * volume L := by
  have hg := SetLike.mul_mem_graded
    (SetLike.mul_mem_graded (SetLike.pow_mem_graded a he) (SetLike.pow_mem_graded b hq))
    (SetLike.pow_mem_graded k hb)
  by_contra h
  apply hn
  apply berezin_grade_zero L hg
  simp only [smul_eq_mul]
  omega

/-- Charge exchange and saturation constrain the powers without permuting the factors. -/
theorem fixed_support (he : E ∈ grade L 8) (hq : Q ∈ grade L 4) (hb : B ∈ grade L 2)
    (charge : Grassmann L →ₐ[ℂ] Grassmann L)
    (hcharge : ∀ X, berezin L (charge X) = berezin L X)
    (hE : charge E = E) (hQ : charge Q = -Q) (hB : charge B = B)
    (hn : berezin L (E ^ a * Q ^ b * B ^ k) ≠ 0) :
    Even b ∧ 4 ∣ k ∧ a + b / 2 + k / 4 = volume L := by
  have hEven : Even b := by
    by_contra h
    have hs := hcharge (E ^ a * Q ^ b * B ^ k)
    rw [map_mul charge, map_mul charge, map_pow charge, map_pow charge, map_pow charge, hE, hQ, hB,
      (Nat.not_even_iff_odd.mp h).neg_pow, mul_neg, neg_mul, map_neg] at hs
    exact hn (CharZero.neg_eq_self_iff.mp hs)
  refine ⟨hEven, ?_⟩
  have hd := saturation he hq hb hn
  rw [Nat.even_iff] at hEven
  omega

end FixedLinks

/-- For seven sites, an integrated coefficient can survive only at odd total degree
in `z = h⁴` and `w = g²`. Here `r` is the exponent of `z` and `j` that of `w`.
The cancellation hypothesis concerns the aggregate and is separate from charge exchange. -/
theorem integrated_support {Ω : Type} {E Q B : Ω → Grassmann L} (hV : volume L = 7)
    (he : ∀ t, E t ∈ grade L 8) (hq : ∀ t, Q t ∈ grade L 4) (hb : ∀ t, B t ∈ grade L 2)
    (charge : Grassmann L →ₐ[ℂ] Grassmann L)
    (hcharge : ∀ X, berezin L (charge X) = berezin L X)
    (hE : ∀ t, charge (E t) = E t) (hQ : ∀ t, charge (Q t) = -Q t)
    (hB : ∀ t, charge (B t) = B t)
    (agg : (Ω → ℂ) → ℂ) (hzero : agg 0 = 0)
    (htip : Odd (a + b) → agg (fun t ↦ berezin L (E t ^ a * Q t ^ b * B t ^ k)) = 0)
    (hn : agg (fun t ↦ berezin L (E t ^ a * Q t ^ b * B t ^ k)) ≠ 0) :
    ∃ j r : ℕ, b = 2 * j ∧ k = 4 * r ∧ a + j + r = 7 ∧ Odd (j + r) ∧ j + r ≤ 7 := by
  have hex : ∃ t, berezin L (E t ^ a * Q t ^ b * B t ^ k) ≠ 0 := by
    by_contra! hz
    exact hn ((congrArg agg (funext hz)).trans hzero)
  obtain ⟨t, ht⟩ := hex
  obtain ⟨hev, hdiv, hd⟩ :=
    fixed_support (he t) (hq t) (hb t) charge hcharge (hE t) (hQ t) (hB t) ht
  have hab : ¬ Odd (a + b) := fun ho ↦ hn (htip ho)
  refine ⟨b / 2, k / 4, ?_⟩
  rw [Nat.even_iff] at hev
  rw [Nat.odd_iff] at hab ⊢
  omega

end SKEFTHawking.ADW.SimplicialScalarSupport
