import SKEFTHawking.QuantumNetwork.DiamondCertificate
import SKEFTHawking.QuantumNetwork.NamedChannels

/-!
# Worked certified bounds on the diamond distance

Two channel pairs run through the certificate checker of `DiamondCertificate.lean`. Neither pair is
a dephasing or depolarizing channel against the identity, and neither is covariant.

The first channel is **amplitude damping at `γ = 16/25` applied after the phase gate
`diag(1, (3 + 4i)/5)`**: a coherent error followed by an incoherent one. Its Kraus operators are
Gaussian rationals with denominator `25`.

* `diamondDist_dampedPhase_id` : against the identity channel the diamond distance is exactly
  `2/3`. The primal and dual certificates meet, so the enclosure collapses to a value.
* `diamondDist_dampedPhase_ampDamp_mem_Icc` : against amplitude damping at `γ = 9/25` the diamond
  distance lies in `[20737416262563/50000000000000, 518437/1250000]`, an interval of width below
  `1.3 · 10⁻⁶` around `0.414749`. The witnesses are a numerical solution of the semidefinite
  program rounded to rationals and moved into the interior of the feasible sets.

Every certificate identity is evaluated by the kernel on Gaussian integers (`decide +kernel`).

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder

/-! ## The channels -/

/-- The phase gate `diag(1, (3 + 4i)/5)`; the phase has modulus one. -/
noncomputable def rationalPhaseGate : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, (3 + 4 * Complex.I) / 5]

/-- Amplitude damping at `γ = 16/25` after the phase gate `diag(1, (3 + 4i)/5)`:
Kraus operators `Aₐ · U`. -/
noncomputable def dampedPhaseKraus : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun a => ampDampKraus (16 / 25) a * rationalPhaseGate

/-- Integer numerators of `dampedPhaseKraus` over the denominator `25`. -/
def dampedPhaseInt : Fin 2 → Matrix (Fin 2) (Fin 2) GaussianInt :=
  ![!![⟨25, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨9, 12⟩], !![⟨0, 0⟩, ⟨12, 16⟩; ⟨0, 0⟩, ⟨0, 0⟩]]

/-- Integer numerators of the identity channel padded to two Kraus operators. -/
def idPadInt : Fin 2 → Matrix (Fin 2) (Fin 2) GaussianInt :=
  ![!![⟨1, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩], !![⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩]]

/-- Integer numerators of amplitude damping at `γ = 9/25` over the denominator `5`. -/
def ampDampNineInt : Fin 2 → Matrix (Fin 2) (Fin 2) GaussianInt :=
  ![!![⟨5, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨4, 0⟩], !![⟨0, 0⟩, ⟨3, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩]]

theorem sqrt_nine_div_twentyfive : Real.sqrt (1 - 16 / 25) = 3 / 5 := by
  rw [show (1 : ℝ) - 16 / 25 = (3 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_sixteen_div_twentyfive : Real.sqrt (16 / 25) = 4 / 5 := by
  rw [show (16 : ℝ) / 25 = (4 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_sixteen_div_twentyfive' : Real.sqrt (1 - 9 / 25) = 4 / 5 := by
  rw [show (1 : ℝ) - 9 / 25 = (4 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_nine_div_twentyfive' : Real.sqrt (9 / 25) = 3 / 5 := by
  rw [show (9 : ℝ) / 25 = (3 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem dampedPhaseKraus_eq_ratKraus : dampedPhaseKraus = ratKraus 25 dampedPhaseInt := by
  funext a
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [dampedPhaseKraus, ampDampKraus, sqrt_nine_div_twentyfive,
      sqrt_sixteen_div_twentyfive] <;>
    simp [rationalPhaseGate, ratKraus, dampedPhaseInt, Matrix.mul_apply, Fin.sum_univ_two,
      GaussianInt.toComplex_def] <;>
    ring

theorem idKrausPad_eq_ratKraus : idKrausPad 1 2 = ratKraus 1 idPadInt := by
  funext a
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [idKrausPad, ratKraus, idPadInt, GaussianInt.toComplex_def]

theorem ampDampKraus_nine_eq_ratKraus : ampDampKraus (9 / 25) = ratKraus 5 ampDampNineInt := by
  funext a
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [ampDampKraus, sqrt_sixteen_div_twentyfive', sqrt_nine_div_twentyfive'] <;>
    simp [ratKraus, ampDampNineInt, GaussianInt.toComplex_def] <;>
    ring

/-! ## Damped phase gate against the identity: the value `2/3` -/

def exW : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) GaussianInt := ofFlat
    !![⟨50, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-8, -6⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨48, 0⟩, ⟨0, 0⟩;
      ⟨-8, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩]

def exW_psd : PSDCert (Fin 2 × Fin 2) where
  scale := 625
  factor := ofFlat
    !![⟨25, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, -3⟩;
      ⟨0, 0⟩, ⟨25, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨25, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨25, 0⟩]
  weight := fun p => ![50, 0, 48, 0] (finProdFinEquiv p)

def exDom_psd : PSDCert (Fin 2 × Fin 2) where
  scale := 25
  factor := ofFlat
    !![⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 3⟩;
      ⟨0, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩]
  weight := fun p => ![31250, 0, 0, 0] (finProdFinEquiv p)

def exBound_psd : PSDCert (Fin 2) where
  scale := 1
  factor :=
    !![⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩]
  weight := ![0, 0]

def exX : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) GaussianInt := ofFlat
    !![⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, -3⟩;
      ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨30, 0⟩, ⟨0, 0⟩;
      ⟨-4, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩]

def exX_psd : PSDCert (Fin 2 × Fin 2) where
  scale := 25
  factor := ofFlat
    !![⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, -3⟩;
      ⟨0, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩]
  weight := fun p => ![5, 3, 30, 0] (finProdFinEquiv p)

def exS_psd : PSDCert (Fin 2) where
  scale := 1
  factor :=
    !![⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩]
  weight := ![1, 5]

def exSlack_psd : PSDCert (Fin 2 × Fin 2) where
  scale := 1
  factor := ofFlat
    !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 3⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]
  weight := fun p => ![6, 18, 0, 0] (finProdFinEquiv p)


/-- The dual certificate: `W = exW / 75`, bound `2/3`. -/
def exDual : DualCert 2 where
  witness := exW
  den := 75
  boundNum := 2
  boundDen := 3
  psdWitness := exW_psd
  psdDominates := exDom_psd
  psdBound := exBound_psd

/-- The primal certificate: `X = exX / 36`, `σ = diag(1, 5) / 6`. -/
def exPrimal : PrimalCert 2 where
  point := exX
  pointDen := 36
  state := !![⟨1, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨5, 0⟩]
  stateDen := 6
  psdPoint := exX_psd
  psdState := exS_psd
  psdSlack := exSlack_psd

/-- **Exact diamond distance of the damped phase gate from the identity:** `2/3`. The value
exceeds the `16/25` of amplitude damping alone (`diamondDist_ampDamp_eq`): the coherent phase
error adds to the worst-case distinguishability. Both bounds come from checked certificates. -/
theorem diamondDist_dampedPhase_id :
    diamondDist dampedPhaseKraus (idKrausPad 1 2) = 2 / 3 := by
  rw [dampedPhaseKraus_eq_ratKraus, idKrausPad_eq_ratKraus]
  have h := diamondDist_ratKraus_mem_Icc (n := 2) (d₁ := 25) (d₂ := 1) (by decide) (by decide)
    (K₁ := dampedPhaseInt) (K₂ := idPadInt) (by decide +kernel) (by decide +kernel)
    (P := exPrimal) (by decide +kernel) (D := exDual) (by decide +kernel)
  have hl : exPrimal.lower (25 ^ 2 * 1 ^ 2) (gaussNat (1 ^ 2) • choiInt dampedPhaseInt
      - gaussNat (25 ^ 2) • choiInt idPadInt) = 2 / 3 := by decide +kernel
  have hu : exDual.upper = 2 / 3 := by decide +kernel
  rw [hl, hu] at h
  have h1 := h.1
  have h2 := h.2
  push_cast at h1 h2
  exact le_antisymm h2 h1

/-! ## Damped phase gate against amplitude damping at `γ = 9/25`: a certified interval -/

def gapW : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) GaussianInt := ofFlat
    !![⟨4147491, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1597440, -1742662⟩;
      ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨2800003, 0⟩, ⟨0, 0⟩;
      ⟨-1597440, 1742662⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1347491, 0⟩]

def gapW_psd : PSDCert (Fin 2 × Fin 2) where
  scale := 71343819600464091771
  factor := ofFlat
    !![⟨4147491, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1597440, -1742662⟩;
      ⟨0, 0⟩, ⟨4147491, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨4147491, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4147491, 0⟩]
  weight := fun p => ![17201681595081, 12442473, 11612987242473, 21395237] (finProdFinEquiv p)

def gapDom_psd : PSDCert (Fin 2 × Fin 2) where
  scale := 71343819600464091771
  factor := ofFlat
    !![⟨4147491, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2802560, 3057338⟩;
      ⟨0, 0⟩, ⟨4147491, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨4147491, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4147491, 0⟩]
  weight := fun p => ![268776274923140625, 194413640625, 194413640625, 365550578125] (finProdFinEquiv p)

def gapBound_psd : PSDCert (Fin 2) where
  scale := 1
  factor :=
    !![⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩]
  weight := ![2500000, 2500000]

def gapX : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) GaussianInt := ofFlat
    !![⟨2312470687527, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1562583437415, -1704637295361⟩;
      ⟨0, 0⟩, ⟨1815276184722, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨6369441630552, 0⟩, ⟨0, 0⟩;
      ⟨-1562583437415, 1704637295361⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2312448687549, 0⟩]

def gapS : Matrix (Fin 2) (Fin 2) GaussianInt :=
    !![⟨726111273889, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1273888726111, 0⟩]

def gapX_psd : PSDCert (Fin 2 × Fin 2) where
  scale := 12366021923026167817
  factor := ofFlat
    !![⟨2312473, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1562585, -1704639⟩;
      ⟨0, 0⟩, ⟨2312473, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨2312473, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2312473, 0⟩]
  weight := fun p => ![5347526028197624271, 4197777164712637506, 14729161795727475096, 14498762501223] (finProdFinEquiv p)

def gapS_psd : PSDCert (Fin 2) where
  scale := 1
  factor :=
    !![⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩]
  weight := ![726111273889, 1273888726111]

def gapSlack_psd : PSDCert (Fin 2 × Fin 2) where
  scale := 1144987990688430409891722665936376316
  factor := ofFlat
    !![⟨1318085681918, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1562583437415, 1704637295361⟩;
      ⟨0, 0⟩, ⟨1318085681918, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1318085681918, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1318085681918, 0⟩]
  weight := fun p => ![1737349864877239072158724000000000000, 2392694820152848460938714000000000000, 2636175318093045754000000000000, 11638370598680762962000000000000] (finProdFinEquiv p)

/-- The dual certificate: `W = gapW / 10⁷`, bound `518437/1250000`. -/
def gapDual : DualCert 2 where
  witness := gapW
  den := 10000000
  boundNum := 518437
  boundDen := 1250000
  psdWitness := gapW_psd
  psdDominates := gapDom_psd
  psdBound := gapBound_psd

/-- The primal certificate: `X = gapX / 10¹³`, `σ = gapS / (2 · 10¹²)`. -/
def gapPrimal : PrimalCert 2 where
  point := gapX
  pointDen := 10000000000000
  state := gapS
  stateDen := 2000000000000
  psdPoint := gapX_psd
  psdState := gapS_psd
  psdSlack := gapSlack_psd

/-- **Certified enclosure for a pair with no closed form in the library.** The diamond distance
between the damped phase gate and amplitude damping at `γ = 9/25` lies in
`[20737416262563/50000000000000, 518437/1250000] ⊂ [0.4147483, 0.4147497]`. -/
theorem diamondDist_dampedPhase_ampDamp_mem_Icc :
    diamondDist dampedPhaseKraus (ampDampKraus (9 / 25))
      ∈ Set.Icc (20737416262563 / 50000000000000 : ℝ) (518437 / 1250000) := by
  rw [dampedPhaseKraus_eq_ratKraus, ampDampKraus_nine_eq_ratKraus]
  have h := diamondDist_ratKraus_mem_Icc (n := 2) (d₁ := 25) (d₂ := 5) (by decide) (by decide)
    (K₁ := dampedPhaseInt) (K₂ := ampDampNineInt) (by decide +kernel) (by decide +kernel)
    (P := gapPrimal) (by decide +kernel) (D := gapDual) (by decide +kernel)
  have hl : gapPrimal.lower (25 ^ 2 * 5 ^ 2) (gaussNat (5 ^ 2) • choiInt dampedPhaseInt
      - gaussNat (25 ^ 2) • choiInt ampDampNineInt) = 20737416262563 / 50000000000000 := by decide +kernel
  have hu : gapDual.upper = 518437 / 1250000 := by decide +kernel
  rw [hl, hu] at h
  have h1 := h.1
  have h2 := h.2
  push_cast at h1 h2
  exact ⟨h1, h2⟩

/-- The two channels of the enclosure are different, and measurably so: the diamond distance is
above `0.41`. -/
theorem diamondDist_dampedPhase_ampDamp_pos :
    (41 / 100 : ℝ) < diamondDist dampedPhaseKraus (ampDampKraus (9 / 25)) :=
  lt_of_lt_of_le (by norm_num) diamondDist_dampedPhase_ampDamp_mem_Icc.1

end SKEFTHawking.QuantumNetwork
