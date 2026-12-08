import Mathlib

/-!
# Acoustic Cartan curvature coefficients

Use normalized parameters `a = A/c`, `b = B/c`, and inverse radius `w = 1/r`.
The model gives the two sparse frame-commutator coefficient tables, the
Koszul connection, and the frame curvature including the commutator term.
The ordered Weyl matrix and Ricci scalar are evaluated over the reals.

`AcousticChartFrame` identifies the tables with the explicit chart brackets.
Identification with a geometric curvature operator and the Weyl-spinor
interpretation are separate steps.
-/

noncomputable section

namespace SKEFTHawking.DoubleCopy.AcousticCartanCurvature

open scoped BigOperators

abbrev F := Fin 4

def frameSign (i : F) : ℝ := if i = 0 then -1 else 1

/-- Coefficient of the inverse radius in the frame commutator. -/
def cOne (k i j : F) : ℝ :=
  if k = 2 ∧ i = 1 ∧ j = 2 then -1 else
  if k = 2 ∧ i = 2 ∧ j = 1 then 1 else 0

/-- Coefficient of the squared inverse radius in the frame commutator. -/
def cTwo (a b : ℝ) (k i j : F) : ℝ :=
  (if k = 1 ∧ i = 0 ∧ j = 1 then a else 0) +
  (if k = 1 ∧ i = 1 ∧ j = 0 then -a else 0) +
  (if k = 2 ∧ i = 0 ∧ j = 1 then 2*b else 0) +
  (if k = 2 ∧ i = 1 ∧ j = 0 then -2*b else 0) +
  (if k = 2 ∧ i = 0 ∧ j = 2 then -a else 0) +
  (if k = 2 ∧ i = 2 ∧ j = 0 then a else 0)

/-- Koszul contraction for `g = diag(−1, 1, 1, 1)`. The bracket coefficient
`C k i j` is the `k`th coefficient of `[Eᵢ,Eⱼ]`. -/
def koszul (C : F → F → F → ℝ) (k i j : F) : ℝ :=
  frameSign k * (frameSign k*C k i j - frameSign i*C i j k + frameSign j*C j k i) / 2

/-- Coefficient along `Eₖ` of the connection acting on `Eⱼ` in direction `Eᵢ`. -/
def gamma (a b s : ℝ) (k i j : F) : ℝ :=
  s*koszul cOne k i j + s^2*koszul (cTwo a b) k i j

/-- Frame derivative used in the Cartan calculation. The radial rates of
`E₀` and `E₁` are `a s` and `1`, and the radial derivative of `s = 1/r`
is `−s²`. -/
def gammaDeriv (a b s : ℝ) (i k j l : F) : ℝ :=
  (if i = 0 then a*s else if i = 1 then 1 else 0) *
  (-(s^2*koszul cOne k j l) - 2*s^3*koszul (cTwo a b) k j l)

/-- Frame curvature coefficient `Rᵏₗᵢⱼ` with sign convention
`R(Eᵢ,Eⱼ)Eₗ = ∇ᵢ∇ⱼ Eₗ − ∇ⱼ∇ᵢ Eₗ − ∇_[Eᵢ,Eⱼ] Eₗ`. -/
def curvature (a b s : ℝ) (k l i j : F) : ℝ :=
  gammaDeriv a b s i k j l - gammaDeriv a b s j k i l +
  ∑ m : F, (gamma a b s k i m * gamma a b s m j l -
    gamma a b s k j m * gamma a b s m i l -
    (s*cOne m i j + s^2*cTwo a b m i j) * gamma a b s k m l)

def ricci (a b s : ℝ) (i j : F) : ℝ := ∑ k : F, curvature a b s k i k j
def scalar (a b s : ℝ) : ℝ := ∑ i : F, frameSign i * ricci a b s i i
def metric (i j : F) : ℝ := if i = j then frameSign i else 0

/-- Lower the first curvature index and subtract the Ricci traces in dimension four. -/
def weyl (a b s : ℝ) (k l i j : F) : ℝ :=
  frameSign k * curvature a b s k l i j -
  (metric k i * ricci a b s l j - metric k j * ricci a b s l i -
     metric l i * ricci a b s k j + metric l j * ricci a b s k i) / 2 +
  scalar a b s * (metric k i * metric l j - metric k j * metric l i) / 6

def gOne (k i j : F) : ℝ :=
  (if k = 1 ∧ i = 2 ∧ j = 2 then -1 else 0) +
  (if k = 2 ∧ i = 2 ∧ j = 1 then 1 else 0)

def gTwo (a b : ℝ) (k i j : F) : ℝ :=
  (if k = 0 ∧ i = 1 ∧ j = 1 then -a else 0) +
  (if k = 0 ∧ i = 1 ∧ j = 2 then -b else 0) +
  (if k = 0 ∧ i = 2 ∧ j = 1 then -b else 0) +
  (if k = 0 ∧ i = 2 ∧ j = 2 then a else 0) +
  (if k = 1 ∧ i = 0 ∧ j = 2 then -b else 0) +
  (if k = 1 ∧ i = 1 ∧ j = 0 then -a else 0) +
  (if k = 1 ∧ i = 2 ∧ j = 0 then -b else 0) +
  (if k = 2 ∧ i = 0 ∧ j = 1 then b else 0) +
  (if k = 2 ∧ i = 1 ∧ j = 0 then -b else 0) +
  (if k = 2 ∧ i = 2 ∧ j = 0 then a else 0)

private theorem koszul_one_0 (i j : F) :
    koszul cOne 0 i j = gOne 0 i j := by
  fin_cases i <;> fin_cases j <;> simp (config := { decide := true }) [koszul, cOne, gOne, frameSign]

private theorem koszul_two_0 (a b : ℝ) (i j : F) :
    koszul (cTwo a b) 0 i j = gTwo a b 0 i j := by
  fin_cases i <;> fin_cases j <;> simp (config := { decide := true }) [koszul, cTwo, gTwo, frameSign] <;> ring

private theorem koszul_one_1 (i j : F) :
    koszul cOne 1 i j = gOne 1 i j := by
  fin_cases i <;> fin_cases j <;> simp (config := { decide := true }) [koszul, cOne, gOne, frameSign]

private theorem koszul_two_1 (a b : ℝ) (i j : F) :
    koszul (cTwo a b) 1 i j = gTwo a b 1 i j := by
  fin_cases i <;> fin_cases j <;> simp (config := { decide := true }) [koszul, cTwo, gTwo, frameSign] <;> ring

private theorem koszul_one_2 (i j : F) :
    koszul cOne 2 i j = gOne 2 i j := by
  fin_cases i <;> fin_cases j <;> simp (config := { decide := true }) [koszul, cOne, gOne, frameSign]

private theorem koszul_two_2 (a b : ℝ) (i j : F) :
    koszul (cTwo a b) 2 i j = gTwo a b 2 i j := by
  fin_cases i <;> fin_cases j <;> simp (config := { decide := true }) [koszul, cTwo, gTwo, frameSign]
  ring

private theorem koszul_one_3 (i j : F) :
    koszul cOne 3 i j = gOne 3 i j := by
  fin_cases i <;> fin_cases j <;> simp (config := { decide := true }) [koszul, cOne, gOne, frameSign]

private theorem koszul_two_3 (a b : ℝ) (i j : F) :
    koszul (cTwo a b) 3 i j = gTwo a b 3 i j := by
  fin_cases i <;> fin_cases j <;> simp (config := { decide := true }) [koszul, cTwo, gTwo, frameSign]

theorem koszul_one_eq (k i j : F) : koszul cOne k i j = gOne k i j := by
  fin_cases k <;> solve
    | exact koszul_one_0 i j
    | exact koszul_one_1 i j
    | exact koszul_one_2 i j
    | exact koszul_one_3 i j

theorem koszul_two_eq (a b : ℝ) (k i j : F) :
    koszul (cTwo a b) k i j = gTwo a b k i j := by
  fin_cases k <;> solve
    | exact koszul_two_0 a b i j
    | exact koszul_two_1 a b i j
    | exact koszul_two_2 a b i j
    | exact koszul_two_3 a b i j


def ricciExpected (a b w : ℝ) (i j : F) : ℝ :=
  if i = j ∧ i ≠ 3 then (if i = 1 then 2 else -2)*(a^2+b^2)*w^4 else 0

private theorem ricci_eq_0 (a b w : ℝ) (j : F) :
    ricci a b w 0 j = ricciExpected a b w 0 j := by
  fin_cases j <;> (simp only [ricci, curvature, gammaDeriv, gamma, koszul_one_eq, koszul_two_eq, Fin.sum_univ_four]; simp (config := { decide := true }) [gOne, gTwo, cOne, cTwo, ricciExpected] <;> ring)

private theorem ricci_eq_1 (a b w : ℝ) (j : F) :
    ricci a b w 1 j = ricciExpected a b w 1 j := by
  fin_cases j <;> (simp only [ricci, curvature, gammaDeriv, gamma, koszul_one_eq, koszul_two_eq, Fin.sum_univ_four]; simp (config := { decide := true }) [gOne, gTwo, cOne, cTwo, ricciExpected] <;> ring)

private theorem ricci_eq_2 (a b w : ℝ) (j : F) :
    ricci a b w 2 j = ricciExpected a b w 2 j := by
  fin_cases j <;> (simp only [ricci, curvature, gammaDeriv, gamma, koszul_one_eq, koszul_two_eq, Fin.sum_univ_four]; simp (config := { decide := true }) [gOne, gTwo, cOne, cTwo, ricciExpected] <;> ring)

private theorem ricci_eq_3 (a b w : ℝ) (j : F) :
    ricci a b w 3 j = ricciExpected a b w 3 j := by
  fin_cases j <;> (simp only [ricci, curvature, gammaDeriv, gamma, koszul_one_eq, koszul_two_eq, Fin.sum_univ_four]; simp (config := { decide := true }) [gOne, gTwo, cOne, cTwo, ricciExpected])

/-- All Ricci components in the ordered frame. -/
theorem ricci_eq (a b w : ℝ) (i j : F) : ricci a b w i j = ricciExpected a b w i j := by
  fin_cases i
  · exact ricci_eq_0 a b w j
  · exact ricci_eq_1 a b w j
  · exact ricci_eq_2 a b w j
  · exact ricci_eq_3 a b w j

/-- The scalar curvature of the normalized Cartan model. -/
theorem scalar_eq (a b w : ℝ) : scalar a b w = 2*(a^2+b^2)*w^4 := by
  simp only [scalar, Fin.sum_univ_four, ricci_eq]
  simp (config := { decide := true }) [ricciExpected, frameSign]

/-- The signed time–radial Weyl coefficient. -/
theorem weyl_time_radial_eq (a b w : ℝ) :
    weyl a b w 0 1 0 1 = -(4/3)*(a^2+b^2)*w^4 := by
  simp only [weyl, scalar_eq, ricci_eq, curvature, gammaDeriv, gamma,
    koszul_one_eq, koszul_two_eq, Fin.sum_univ_four]
  simp (config := { decide := true }) [metric, frameSign, ricciExpected, gOne, gTwo, cOne, cTwo]
  ring

/-- Increasing frame pairs in order `01, 02, 03, 12, 13, 23`. -/
def orderedPair (p : Fin 6) : F × F :=
  match p.val with
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (1,2)
  | 4 => (1,3)
  | _ => (2,3)

def orderedWeight (p : Fin 6) : ℝ :=
  match p.val with
  | 0 => -2
  | 1 => 1
  | 2 => 1
  | 3 => -1
  | 4 => -1
  | _ => 2

def orderedWeyl (a b w : ℝ) (p q : Fin 6) : ℝ :=
  weyl a b w (orderedPair p).1 (orderedPair p).2 (orderedPair q).1 (orderedPair q).2

def orderedWeylExpected (a b w : ℝ) (p q : Fin 6) : ℝ :=
  if p = q then orderedWeight p * (2*(a^2+b^2)*w^4/3) else 0

private theorem weyl_ordered_eq_0 (a b w : ℝ) (q : Fin 6) :
    orderedWeyl a b w 0 q = orderedWeylExpected a b w 0 q := by
  fin_cases q <;>
    (simp only [orderedWeyl, weyl, scalar_eq, ricci_eq, curvature, gammaDeriv, gamma,
       koszul_one_eq, koszul_two_eq, Fin.sum_univ_four];
     simp (config := { decide := true })
       [orderedWeylExpected, orderedWeight, ricciExpected, metric, frameSign,
        gOne, gTwo, cOne, cTwo] <;> ring)

private theorem weyl_ordered_eq_1 (a b w : ℝ) (q : Fin 6) :
    orderedWeyl a b w 1 q = orderedWeylExpected a b w 1 q := by
  fin_cases q <;>
    (simp only [orderedWeyl, weyl, scalar_eq, ricci_eq, curvature, gammaDeriv, gamma,
       koszul_one_eq, koszul_two_eq, Fin.sum_univ_four];
     simp (config := { decide := true })
       [orderedWeylExpected, orderedWeight, ricciExpected, metric, frameSign,
        gOne, gTwo, cOne, cTwo] <;> ring)

private theorem weyl_ordered_eq_2 (a b w : ℝ) (q : Fin 6) :
    orderedWeyl a b w 2 q = orderedWeylExpected a b w 2 q := by
  fin_cases q <;>
    (simp only [orderedWeyl, weyl, scalar_eq, ricci_eq, curvature, gammaDeriv, gamma,
       koszul_one_eq, koszul_two_eq, Fin.sum_univ_four];
     simp (config := { decide := true })
       [orderedWeylExpected, orderedWeight, ricciExpected, metric, frameSign,
        gOne, gTwo, cOne, cTwo] <;> ring)

private theorem weyl_ordered_eq_3 (a b w : ℝ) (q : Fin 6) :
    orderedWeyl a b w 3 q = orderedWeylExpected a b w 3 q := by
  fin_cases q <;>
    (simp only [orderedWeyl, weyl, scalar_eq, ricci_eq, curvature, gammaDeriv, gamma,
       koszul_one_eq, koszul_two_eq, Fin.sum_univ_four];
     simp (config := { decide := true })
       [orderedWeylExpected, orderedWeight, ricciExpected, metric, frameSign,
        gOne, gTwo, cOne, cTwo] <;> ring)

private theorem weyl_ordered_eq_4 (a b w : ℝ) (q : Fin 6) :
    orderedWeyl a b w 4 q = orderedWeylExpected a b w 4 q := by
  fin_cases q <;>
    (simp only [orderedWeyl, weyl, scalar_eq, ricci_eq, curvature, gammaDeriv, gamma,
       koszul_one_eq, koszul_two_eq, Fin.sum_univ_four];
     simp (config := { decide := true })
       [orderedWeylExpected, orderedWeight, ricciExpected, metric, frameSign,
        gOne, gTwo, cOne, cTwo] <;> ring)

private theorem weyl_ordered_eq_5 (a b w : ℝ) (q : Fin 6) :
    orderedWeyl a b w 5 q = orderedWeylExpected a b w 5 q := by
  fin_cases q <;>
    (simp only [orderedWeyl, weyl, scalar_eq, ricci_eq, curvature, gammaDeriv, gamma,
       koszul_one_eq, koszul_two_eq, Fin.sum_univ_four];
     simp (config := { decide := true })
       [orderedWeylExpected, orderedWeight, ricciExpected, metric, frameSign,
        gOne, gTwo, cOne, cTwo] <;> ring)

/-- All 36 coefficients on increasing pairs give a diagonal matrix with
weights `(−2, 1, 1, −1, −1, 2)` times `2(a²+b²)w⁴/3`. -/
theorem weyl_ordered_eq (a b w : ℝ) (p q : Fin 6) :
    orderedWeyl a b w p q = orderedWeylExpected a b w p q := by
  fin_cases p
  · exact weyl_ordered_eq_0 a b w q
  · exact weyl_ordered_eq_1 a b w q
  · exact weyl_ordered_eq_2 a b w q
  · exact weyl_ordered_eq_3 a b w q
  · exact weyl_ordered_eq_4 a b w q
  · exact weyl_ordered_eq_5 a b w q

end SKEFTHawking.DoubleCopy.AcousticCartanCurvature
