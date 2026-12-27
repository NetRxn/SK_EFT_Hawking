import SKEFTHawking.QuantumNetwork.DiamondCertificate
import SKEFTHawking.QuantumNetwork.NamedChannelDiamondExact

/-!
# Worked certified bounds on the diamond distance

Two channel pairs run through the certificate checker of `DiamondCertificate.lean`. Neither pair is
a dephasing or depolarizing channel against the identity, and the channels are not Pauli channels.

The first channel is **amplitude damping at `γ = 16/25` applied after the phase gate
`diag(1, (3 + 4i)/5)`**: a coherent error combined with an incoherent one (the two commute as
channels). Its Kraus operators are Gaussian rationals with denominator `25`.

* `diamondDist_dampedPhase_id` : against the identity channel, half the diamond norm of the
  difference is exactly `2/3`. The primal and dual certificates meet, so the enclosure collapses
  to a value. `diamondDist_ampDamp_lt_dampedPhase` compares it with the `16/25` of amplitude
  damping alone.
* `diamondDist_dampedPhase_ampDamp_mem_Icc` : against amplitude damping at `γ = 9/25` it lies in
  `[1036871796802809951/2500000000000000000, 4147487823/10000000000]`, an interval of width below
  `6.4 · 10⁻⁸` around `0.41474876`. The witnesses are a numerical solution of the semidefinite
  program rounded to rationals, shifted by a small multiple of the identity and rescaled so that
  the rounded points are feasible; the width reflects the solver's accuracy, not the method.

The certificates and the trace-preservation identities are evaluated by the kernel on Gaussian
integers (`decide +kernel`). Identifying the named channels with their Gaussian-rational form
(`dampedPhaseKraus_eq_ratKraus` and its siblings) is an ordinary proof over `ℂ`.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder

/-! ## The channels -/

/-- The phase gate `diag(1, (3 + 4i)/5)`. -/
noncomputable def rationalPhaseGate : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, (3 + 4 * Complex.I) / 5]

/-- The phase gate is unitary: `(3 + 4i)/5` has modulus one. -/
theorem rationalPhaseGate_unitary : rationalPhaseGateᴴ * rationalPhaseGate = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rationalPhaseGate, Matrix.mul_apply, Fin.sum_univ_two]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have h3 : (starRingEnd ℂ) 3 = 3 := Complex.conj_ofNat 3
  have h4 : (starRingEnd ℂ) 4 = 4 := Complex.conj_ofNat 4
  have h5 : (starRingEnd ℂ) 5 = 5 := Complex.conj_ofNat 5
  rw [h3, h4, h5]
  field_simp
  linear_combination (-16 : ℂ) * hI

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

theorem sqrt_one_sub_sixteen_div_twentyfive : Real.sqrt (1 - 16 / 25) = 3 / 5 := by
  rw [show (1 : ℝ) - 16 / 25 = (3 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_sixteen_div_twentyfive : Real.sqrt (16 / 25) = 4 / 5 := by
  rw [show (16 : ℝ) / 25 = (4 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_one_sub_nine_div_twentyfive : Real.sqrt (1 - 9 / 25) = 4 / 5 := by
  rw [show (1 : ℝ) - 9 / 25 = (4 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_nine_div_twentyfive_eq : Real.sqrt (9 / 25) = 3 / 5 := by
  rw [show (9 : ℝ) / 25 = (3 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem dampedPhaseKraus_eq_ratKraus : dampedPhaseKraus = ratKraus 25 dampedPhaseInt := by
  funext a
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [dampedPhaseKraus, ampDampKraus, sqrt_one_sub_sixteen_div_twentyfive,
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
    simp only [ampDampKraus, sqrt_one_sub_nine_div_twentyfive, sqrt_nine_div_twentyfive_eq] <;>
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
  psdSlack := exSlack_psd

/-- **Exact diamond distance of the damped phase gate from the identity:** `2/3` (half the
diamond norm of the difference). Both bounds come from checked certificates. -/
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

/-- The phase error raises the worst-case error above that of amplitude damping alone:
`16/25 < 2/3`. -/
theorem diamondDist_ampDamp_lt_dampedPhase :
    diamondDist (ampDampKraus (16 / 25)) (idKrausPad 1 2)
      < diamondDist dampedPhaseKraus (idKrausPad 1 2) := by
  rw [diamondDist_dampedPhase_id, diamondDist_ampDamp_eq (by norm_num) (by norm_num)]
  norm_num

/-! ## Damped phase gate against amplitude damping at `γ = 9/25`: a certified interval -/

def gapW : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) GaussianInt := ofFlat
    !![⟨4147487636, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1597440480, -1742662342⟩;
      ⟨0, 0⟩, ⟨149, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨2800000093, 0⟩, ⟨0, 0⟩;
      ⟨-1597440480, 1742662342⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1347487719, 0⟩]

def gapW_psd : PSDCert (Fin 2 × Fin 2) where
  scale := 4458977875077139960713369716
  factor := ofFlat
    !![⟨2073743818, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-798720240, -871331171⟩;
      ⟨0, 0⟩, ⟨2073743818, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨2073743818, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2073743818, 0⟩]
  weight := fun p => ![4300413422693217124, 154493914441, 2903241441629087537, 132211696730] (finProdFinEquiv p)

def gapDom_psd : PSDCert (Fin 2 × Fin 2) where
  scale := 4458977875077139960713369716
  factor := ofFlat
    !![⟨2073743818, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1401279760, 1528668829⟩;
      ⟨0, 0⟩, ⟨2073743818, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨2073743818, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2073743818, 0⟩]
  weight := fun p => ![67193959729581517562500, 2413967413140625, 1506704492765625, 2409557761406250] (finProdFinEquiv p)

def gapBound_psd : PSDCert (Fin 2) where
  scale := 1
  factor :=
    !![⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩]
  weight := ![380000000000, 110000000000]

def gapX : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) GaussianInt := ofFlat
    !![⟨23124699077529861, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-15625853257414518, -17046385365361293⟩;
      ⟨0, 0⟩, ⟨18152745634725255, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨63694445840554779, 0⟩, ⟨0, 0⟩;
      ⟨-15625853257414518, 17046385365361293⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨23124477787551990, 0⟩]

def gapS : Matrix (Fin 2) (Fin 2) GaussianInt :=
    !![⟨18152775074722561, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨31847224925277439, 0⟩]

def gapX_psd : PSDCert (Fin 2 × Fin 2) where
  scale := 12365976025221154913001295619
  factor := ofFlat
    !![⟨2312470139, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1562585482, -1704638707⟩;
      ⟨0, 0⟩, ⟨2312470139, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨2312470139, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2312470139, 0⟩]
  weight := fun p => ![53475176090148649443320679, 41977682221164753656660445, 147291504026435681631244281, 4611551231014830783] (finProdFinEquiv p)

def gapSlack_psd : PSDCert (Fin 2 × Fin 2) where
  scale := 2289972985875281637682614060042668137221957924581
  factor := ofFlat
    !![⟨13180851071915261, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨15625853257414518, 17046385365361293⟩;
      ⟨0, 0⟩, ⟨13180851071915261, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨13180851071915261, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13180851071915261, 0⟩]
  weight := fun p => ![8686741749000484245301338234906050000000000000000, 11963470642305677411243728859514350000000000000000, 2642760705164222636480541950000000000000000, 10785377412170041131723479750000000000000000] (finProdFinEquiv p)

/-- The dual certificate: `W = gapW / 10¹⁰`, bound `4147487823/10000000000`. -/
def gapDual : DualCert 2 where
  witness := gapW
  den := 10000000000
  boundNum := 4147487823
  boundDen := 10000000000
  psdWitness := gapW_psd
  psdDominates := gapDom_psd
  psdBound := gapBound_psd

/-- The primal certificate: `X = gapX / 10¹⁷`, `σ = gapS / (5 · 10¹⁶)`. -/
def gapPrimal : PrimalCert 2 where
  point := gapX
  pointDen := 100000000000000000
  state := gapS
  stateDen := 50000000000000000
  psdPoint := gapX_psd
  psdSlack := gapSlack_psd

/-- **Certified enclosure for a pair with no closed form in the library.** The diamond distance
between the damped phase gate and amplitude damping at `γ = 9/25` lies in
`[1036871796802809951/2500000000000000000, 4147487823/10000000000]`, inside
`[0.41474871, 0.41474879]`. -/
theorem diamondDist_dampedPhase_ampDamp_mem_Icc :
    diamondDist dampedPhaseKraus (ampDampKraus (9 / 25))
      ∈ Set.Icc (1036871796802809951 / 2500000000000000000 : ℝ) (4147487823 / 10000000000) := by
  rw [dampedPhaseKraus_eq_ratKraus, ampDampKraus_nine_eq_ratKraus]
  have h := diamondDist_ratKraus_mem_Icc (n := 2) (d₁ := 25) (d₂ := 5) (by decide) (by decide)
    (K₁ := dampedPhaseInt) (K₂ := ampDampNineInt) (by decide +kernel) (by decide +kernel)
    (P := gapPrimal) (by decide +kernel) (D := gapDual) (by decide +kernel)
  have hl : gapPrimal.lower (25 ^ 2 * 5 ^ 2) (gaussNat (5 ^ 2) • choiInt dampedPhaseInt
      - gaussNat (25 ^ 2) • choiInt ampDampNineInt) = 1036871796802809951 / 2500000000000000000 := by decide +kernel
  have hu : gapDual.upper = 4147487823 / 10000000000 := by decide +kernel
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
