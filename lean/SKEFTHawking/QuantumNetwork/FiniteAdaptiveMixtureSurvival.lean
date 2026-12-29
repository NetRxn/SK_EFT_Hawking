import SKEFTHawking.QuantumNetwork.FiniteAdaptiveMapPerturbation

/-!
# Multiplicative survival under independent evolution and readout noise

At each layer the evolution and the instrument are replaced independently, with
probabilities `p` and `q`. All four terms are kept, both cross terms included.
The noisy tree contains the ideal tree with weight `∏ (1-p)(1-q)` and a positive
remainder. This bounds the error on changed inputs. A noisy feedback family with
readout noise alone and equal inputs attains the bound at every depth.
-/

namespace SKEFTHawking.QuantumNetwork.FiniteAdaptiveMixtureSurvival

open Matrix FiniteInterventionProcess FiniteAdaptiveMapPerturbation FiniteMemoryProcess

open scoped BigOperators ComplexOrder Kronecker

variable (S E : Type*) [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E] (o : ℕ)

noncomputable def mixedStep {k l : ℕ}
    (K : Fin k → Matrix (S × E) (S × E) ℂ) (L : Fin l → Matrix (S × E) (S × E) ℂ)
    (hK : IsKrausChannel K) (hL : IsKrausChannel L) (D D' : FiniteInstrument S o)
    (p q : ℝ) (hp : 0≤p) (hp1 : p≤1) (hq : 0≤q) (hq1 : q≤1) : Step S E o :=
  realizedStep S E o (mixKraus K L p) (mixKraus_channel hK hL hp hp1)
    (mixInstrument D D' q hq hq1)

theorem branch_real_smul (D : FiniteInstrument S o) (a : Fin o) (r : ℝ)
    (Z : Matrix S S ℂ) : D.branch a (r • Z)=r • D.branch a Z := by
  have he (A : Matrix S S ℂ) : r • A=(r:ℂ) • A := by ext i j; simp [Complex.real_smul]
  rw [he,FiniteInstrument.branch_smul,he]

/-- Exact arbitrary-complex input identity, with evolution before the instrument. -/
theorem mixedStep_branch {k l : ℕ}
    (K : Fin k → Matrix (S × E) (S × E) ℂ) (L : Fin l → Matrix (S × E) (S × E) ℂ)
    (hK : IsKrausChannel K) (hL : IsKrausChannel L) (D D' : FiniteInstrument S o)
    (p q : ℝ) (hp : 0≤p) (hp1 : p≤1) (hq : 0≤q) (hq1 : q≤1)
    (a : Fin o) (Z : Matrix (S × E) (S × E) ℂ) :
    (mixedStep S E o K L hK hL D D' p q hp hp1 hq hq1).branch S E o a Z =
      ((1-p)*(1-q)) • (D.lift E).branch a (krausMap K Z) +
      (p*(1-q)) • (D.lift E).branch a (krausMap L Z) +
      ((1-p)*q) • (D'.lift E).branch a (krausMap K Z) +
      (p*q) • (D'.lift E).branch a (krausMap L Z) := by
  change (mixInstrument D D' q hq hq1 |>.lift E).branch a (krausMap (mixKraus K L p) Z)=_
  rw [mixInstrument_lift_branch,mixKraus_action K L hp hp1]
  simp only [FiniteInstrument.branch_add,branch_real_smul,smul_add,smul_smul]
  module

theorem mixedStep_positive_remainder {k l : ℕ}
    (K : Fin k → Matrix (S × E) (S × E) ℂ) (L : Fin l → Matrix (S × E) (S × E) ℂ)
    (hK : IsKrausChannel K) (hL : IsKrausChannel L) (D D' : FiniteInstrument S o)
    (p q : ℝ) (hp : 0≤p) (hp1 : p≤1) (hq : 0≤q) (hq1 : q≤1)
    (a : Fin o) {Z : Matrix (S × E) (S × E) ℂ} (hZ : Z.PosSemidef) :
    ((mixedStep S E o K L hK hL D D' p q hp hp1 hq hq1).branch S E o a Z -
      ((1-p)*(1-q)) • (realizedStep S E o K hK D).branch S E o a Z).PosSemidef := by
  rw [mixedStep_branch]
  change (_ + _ + _ + _ - ((1-p)*(1-q)) • (D.lift E).branch a (krausMap K Z)).PosSemidef
  have hs : ∀ (r : ℝ) (A : Matrix (S × E) (S × E) ℂ), 0≤r → A.PosSemidef → (r • A).PosSemidef := by
    intro r A hr hA
    have he : r • A=(r:ℂ) • A := by ext i j; simp [Complex.real_smul]
    rw [he]
    exact hA.smul (Complex.zero_le_real.mpr hr)
  convert ((hs (p*(1-q)) _ (mul_nonneg hp (sub_nonneg.mpr hq1))
    ((D.lift E).branch_posSemidef a (krausMap_posSemidef L hZ))).add
    (hs ((1-p)*q) _ (mul_nonneg (sub_nonneg.mpr hp1) hq)
      ((D'.lift E).branch_posSemidef a (krausMap_posSemidef K hZ)))).add
    (hs (p*q) _ (mul_nonneg hp hq)
      ((D'.lift E).branch_posSemidef a (krausMap_posSemidef L hZ))) using 1
  abel

noncomputable def identityKraus : Fin 1 → Matrix Joint Joint ℂ := fun _ => 1

theorem identityKraus_normalized : IsKrausChannel identityKraus := by
  simp [identityKraus,IsKrausChannel]

/-- Constructive node data, with realization on every complex joint matrix.
No positivity or distance conclusion is a field of this witness. -/
structure RealizesMixture (I N : Step S E o) (p q : ℝ) where
  k : ℕ
  l : ℕ
  K : Fin k → Matrix (S × E) (S × E) ℂ
  L : Fin l → Matrix (S × E) (S × E) ℂ
  hK : IsKrausChannel K
  hL : IsKrausChannel L
  D : FiniteInstrument S o
  D' : FiniteInstrument S o
  hp : 0≤p
  hp1 : p≤1
  hq : 0≤q
  hq1 : q≤1
  ideal_action : ∀ a Z, I.branch S E o a Z=(realizedStep S E o K hK D).branch S E o a Z
  mixed_action : ∀ a Z, N.branch S E o a Z=
    (mixedStep S E o K L hK hL D D' p q hp hp1 hq hq1).branch S E o a Z

/-- Zero evolution noise still has two Kraus entries, but its action is identity. -/
theorem mixed_identity_evolution_action (D D' : FiniteInstrument Qubit 2)
    (q : ℝ) (hq : 0≤q) (hq1 : q≤1) (a : Qubit) (Z : Matrix Joint Joint ℂ) :
    (mixedStep Qubit Qubit 2 identityKraus identityKraus identityKraus_normalized
      identityKraus_normalized D D' 0 q le_rfl (by norm_num) hq hq1).branch Qubit Qubit 2 a Z =
      ((mixInstrument D D' q hq hq1).lift Qubit).branch a Z := by
  change ((mixInstrument D D' q hq hq1).lift Qubit).branch a
    (krausMap (mixKraus identityKraus identityKraus 0) Z)=_
  rw [mixKraus_action identityKraus identityKraus le_rfl (by norm_num)]
  simp [identityKraus,krausMap]

theorem read_ideal_action (a : Qubit) (Z : Matrix Joint Joint ℂ) :
    readStep.branch Qubit Qubit 2 a Z =
      (realizedStep Qubit Qubit 2 identityKraus identityKraus_normalized
        FiniteInstrument.computational).branch Qubit Qubit 2 a Z := rfl

theorem read_mixed_action (a : Qubit) (Z : Matrix Joint Joint ℂ) :
    readStep.branch Qubit Qubit 2 a Z =
      (mixedStep Qubit Qubit 2 identityKraus identityKraus identityKraus_normalized
        identityKraus_normalized FiniteInstrument.computational FiniteInstrument.computational
        0 0 le_rfl (by norm_num) le_rfl (by norm_num)).branch Qubit Qubit 2 a Z := by
  rw [mixed_identity_evolution_action,mixInstrument_lift_branch]
  simp [readStep,localStep_branch]

noncomputable def read_realization : RealizesMixture Qubit Qubit 2 readStep readStep 0 0 where
  k := 1
  l := 1
  K := identityKraus
  L := identityKraus
  hK := identityKraus_normalized
  hL := identityKraus_normalized
  D := FiniteInstrument.computational
  D' := FiniteInstrument.computational
  hp := le_rfl
  hp1 := by norm_num
  hq := le_rfl
  hq1 := by norm_num
  ideal_action := read_ideal_action
  mixed_action := read_mixed_action

theorem feedback_ideal_action (b a : Qubit) (Z : Matrix Joint Joint ℂ) :
    (idealStep b).branch Qubit Qubit 2 a Z =
      (realizedStep Qubit Qubit 2 identityKraus identityKraus_normalized
        (FiniteInstrument.prepare b)).branch Qubit Qubit 2 a Z := rfl

theorem feedback_mixed_action (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (b a : Qubit)
    (Z : Matrix Joint Joint ℂ) :
    (noisyStepAt p hp hp1 b).branch Qubit Qubit 2 a Z =
      (mixedStep Qubit Qubit 2 identityKraus identityKraus identityKraus_normalized
        identityKraus_normalized (FiniteInstrument.prepare b) (FiniteInstrument.prepare (1-b))
        0 p le_rfl (by norm_num) hp hp1).branch Qubit Qubit 2 a Z := by
  rw [mixed_identity_evolution_action]
  exact localStep_branch Qubit Qubit 2 _ a Z

noncomputable def feedback_realization (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (b : Qubit) :
    RealizesMixture Qubit Qubit 2 (idealStep b) (noisyStepAt p hp hp1 b) 0 p where
  k := 1
  l := 1
  K := identityKraus
  L := identityKraus
  hK := identityKraus_normalized
  hL := identityKraus_normalized
  D := FiniteInstrument.prepare b
  D' := FiniteInstrument.prepare (1-b)
  hp := le_rfl
  hp1 := by norm_num
  hq := hp
  hq1 := hp1
  ideal_action := feedback_ideal_action b
  mixed_action := feedback_mixed_action p hp hp1 b

/-- Dimensionless depthwise rates. Bounds live in the rate data even when the
outcome type is empty, so no vacuous continuation premise can hide invalid rates. -/
structure NoiseRates where
  p : ℝ
  q : ℝ
  hp : 0≤p
  hp1 : p≤1
  hq : 0≤q
  hq1 : q≤1

noncomputable def retention (r : NoiseRates) : ℝ := (1-r.p)*(1-r.q)

noncomputable def survival (rs : List NoiseRates) : ℝ := (rs.map retention).prod

theorem retention_mem (r : NoiseRates) : retention r ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact mul_nonneg (sub_nonneg.mpr r.hp1) (sub_nonneg.mpr r.hq1)
  · exact (mul_le_of_le_one_left (sub_nonneg.mpr r.hq1) (by linarith [r.hp])).trans
      (by linarith [r.hq])

theorem survival_mem (rs : List NoiseRates) : survival rs ∈ Set.Icc (0:ℝ) 1 := by
  induction rs with
  | nil => norm_num [survival]
  | cons r rs ih =>
    change retention r * survival rs ∈ Set.Icc (0:ℝ) 1
    exact ⟨mul_nonneg (retention_mem r).1 ih.1,
      (mul_le_of_le_one_left ih.1 (retention_mem r).2).trans ih.2⟩

/-- The same rate list indexes the actual trees and every actual continuation. -/
inductive PairedMixture : {n : ℕ} → Tree S E o n → Tree S E o n → List NoiseRates → Prop
  | done : PairedMixture .done .done []
  | node {n : ℕ} {I N : Step S E o} {T U : Fin o → Tree S E o n}
      {r : NoiseRates} {rs : List NoiseRates}
      (realization : RealizesMixture S E o I N r.p r.q) (length : rs.length=n)
      (next : ∀ a,PairedMixture (T a) (U a) rs) :
      PairedMixture (.node I T) (.node N U) (r::rs)

theorem pairedMixture_length {n : ℕ} {T U : Tree S E o n} {rs : List NoiseRates}
    (h : PairedMixture S E o T U rs) : rs.length=n := by
  cases h with
  | done => rfl
  | node hr hn ht => simpa using congrArg Nat.succ hn

theorem real_smul_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 0≤r) : (r • A).PosSemidef := by
  have he : r • A=(r:ℂ) • A := by ext i j; simp [Complex.real_smul]
  rw [he]
  exact hA.smul (Complex.zero_le_real.mpr hr)

theorem run_real_smul {n : ℕ} (T : Tree S E o n) (h : History o n)
    (r : ℝ) (Z : Matrix (S × E) (S × E) ℂ) : run S E o T h (r • Z)=r • run S E o T h Z := by
  have he (A : Matrix (S × E) (S × E) ℂ) : r • A=(r:ℂ) • A := by ext i j; simp [Complex.real_smul]
  rw [he,run_smul,he]

theorem realization_positive_remainder {I N : Step S E o} {r : NoiseRates}
    (R : RealizesMixture S E o I N r.p r.q) (a : Fin o)
    {Z : Matrix (S × E) (S × E) ℂ} (hZ : Z.PosSemidef) :
    (N.branch S E o a Z-retention r • I.branch S E o a Z).PosSemidef := by
  rw [R.mixed_action,R.ideal_action]
  exact mixedStep_positive_remainder S E o R.K R.L R.hK R.hL R.D R.D'
    r.p r.q R.hp R.hp1 R.hq R.hq1 a hZ

/-- Positive remainder on every complete actual history, with no outcome selection. -/
theorem pairedMixture_remainder {n : ℕ} {T U : Tree S E o n} {rs : List NoiseRates}
    (H : PairedMixture S E o T U rs) (h : History o n)
    {Z : Matrix (S × E) (S × E) ℂ} (hZ : Z.PosSemidef) :
    (run S E o U h Z-survival rs • run S E o T h Z).PosSemidef := by
  induction H generalizing Z with
  | done => simpa [run,survival] using (Matrix.PosSemidef.zero : (0 : Matrix (S × E) (S × E) ℂ).PosSemidef)
  | @node n I N T U r rs R hlen next ih =>
    rcases h with ⟨a,h⟩
    have hfirst := ih a h (N.branch_posSemidef S E o a hZ)
    have hsecond := real_smul_posSemidef
      (run_posSemidef S E o (T a) h (realization_positive_remainder S E o R a hZ))
      (survival_mem rs).1
    change (run S E o (U a) h (N.branch S E o a Z) -
      (retention r * survival rs) • run S E o (T a) h (I.branch S E o a Z)).PosSemidef
    convert hfirst.add hsecond using 1
    simp only [run_sub, run_real_smul]
    module

/-- Exact total remainder mass follows from actual normalization, not from a
postselected or normalized remainder channel. -/
theorem pairedMixture_remainder_mass {n : ℕ} (T U : Tree S E o n) (rs : List NoiseRates)
    (Z : Matrix (S × E) (S × E) ℂ) :
    (∑ h,(run S E o U h Z-survival rs • run S E o T h Z).trace.re)=
      (1-survival rs)*Z.trace.re := by
  simp only [Matrix.trace_sub,Matrix.trace_smul,Complex.sub_re,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Complex.re_sum,← Complex.re_sum,sum_trace,sum_trace]
  ring

theorem traceNorm_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (hr : 0≤r) (A : Matrix ι ι ℂ) : traceNorm (r • A)=r*traceNorm A := by
  have he : r • A=(r:ℂ) • A := by ext i j; simp [Complex.real_smul]
  rw [he,traceNorm_smul_nonneg hr]

theorem surviving_norm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C : Matrix ι ι ℂ) (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1)
    (hA : A.PosSemidef) (hR : (C-w • B).PosSemidef) :
    traceNorm (A-C) ≤ w*traceNorm (A-B)+(1-w)*A.trace.re+(C-w • B).trace.re := by
  have he : A-C=(w • (A-B)+(1-w) • A)-(C-w • B) := by module
  rw [he]
  have h₁ := traceNorm_sub_le (w • (A-B)+(1-w) • A) (C-w • B)
  have h₂ := traceNorm_triangle (w • (A-B)) ((1-w) • A)
  rw [traceNorm_real_smul w hw.1,traceNorm_real_smul (1-w) (sub_nonneg.mpr hw.2),
    traceNorm_posSemidef hA] at h₂
  rw [traceNorm_posSemidef hR] at h₁
  linarith

/-- The surviving ideal component also contracts a changed input.  The positive
remainder is never divided by its mass, including at survival zero or one. -/
theorem pairedMixture_changed_input {n : ℕ} {T U : Tree S E o n} {rs : List NoiseRates}
    (H : PairedMixture S E o T U rs) {X Y : Matrix (S × E) (S × E) ℂ}
    (hX : IsDensityOperator X) (hY : IsDensityOperator Y) :
    outputDistance S E o T U X Y ≤ survival rs*traceDist X Y+1-survival rs := by
  have hw := survival_mem rs
  have hpoint (h : History o n) := surviving_norm_bound
    (run S E o T h X) (run S E o T h Y) (run S E o U h Y) (survival rs) hw
    (run_posSemidef S E o T h hX.1) (pairedMixture_remainder S E o H h hY.1)
  have hs := Finset.sum_le_sum (fun h (_ : h ∈ Finset.univ) => hpoint h)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  rw [← Complex.re_sum,sum_trace,pairedMixture_remainder_mass,hX.2,hY.2] at hs
  have hc := outputDistance_common S E o T hX.1.isHermitian hY.1.isHermitian
  unfold outputDistance at hc ⊢
  simp only [Complex.one_re] at hs
  have hcscale := mul_le_mul_of_nonneg_left hc hw.1
  linarith

theorem pairedMixture_history {n : ℕ} {T U : Tree S E o n} {rs : List NoiseRates}
    (H : PairedMixture S E o T U rs) {X Y : Matrix (S × E) (S × E) ℂ}
    (hX : IsDensityOperator X) (hY : IsDensityOperator Y) :
    historyVariation S E o T U X Y ≤ survival rs*traceDist X Y+1-survival rs :=
  (historyVariation_le_outputDistance S E o T U hX.1.isHermitian hY.1.isHermitian).trans
    (pairedMixture_changed_input S E o H hX hY)

theorem pairedMixture_terminal {n : ℕ} {T U : Tree S E o n} {rs : List NoiseRates}
    (H : PairedMixture S E o T U rs) {X Y : Matrix (S × E) (S × E) ℂ}
    (hX : IsDensityOperator X) (hY : IsDensityOperator Y) :
    traceDist (terminalState S E o T X) (terminalState S E o U Y) ≤
      survival rs*traceDist X Y+1-survival rs :=
  (terminalState_distance S E o T U X Y).trans (pairedMixture_changed_input S E o H hX hY)

theorem survival_bound_cap (rs : List NoiseRates) {X Y : Matrix (S × E) (S × E) ℂ}
    (hX : IsDensityOperator X) (hY : IsDensityOperator Y) :
    survival rs*traceDist X Y+1-survival rs ≤ 1 := by
  have h := outputDistance_mass S E 0 (.done) (.done) hX.1 hY.1
  rw [outputDistance_done,hX.2,hY.2] at h
  norm_num at h
  have hs := mul_le_mul_of_nonneg_left h (survival_mem rs).1
  linarith

theorem survival_additive (rs : List NoiseRates) :
    1-survival rs ≤ (rs.map (fun r => r.p+r.q)).sum := by
  induction rs with
  | nil => simp [survival]
  | cons r rs ih =>
    change 1-retention r*survival rs ≤ (r.p+r.q)+(rs.map (fun r => r.p+r.q)).sum
    have hprod := mul_nonneg r.hp r.hq
    have hr := retention_mem r
    have hs := survival_mem rs
    have hcross := mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hs.2)
    dsimp [retention] at *
    nlinarith

theorem pairedMixture_identical_input {n : ℕ} {T U : Tree S E o n} {rs : List NoiseRates}
    (H : PairedMixture S E o T U rs) {X : Matrix (S × E) (S × E) ℂ}
    (hX : IsDensityOperator X) :
    outputDistance S E o T U X X ≤ 1-survival rs := by
  simpa [traceDist_self] using pairedMixture_changed_input S E o H hX hX

def zeroRates : NoiseRates := ⟨0,0,le_rfl,by norm_num,le_rfl,by norm_num⟩

def feedbackRate (p : ℝ) (hp : 0≤p) (hp1 : p≤1) : NoiseRates :=
  ⟨0,p,le_rfl,by norm_num,hp,hp1⟩

theorem feedback_suffix_paired (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (m : ℕ) (a : Qubit) :
    PairedMixture Qubit Qubit 2 (idealSuffix m a) (noisySuffix p hp hp1 m a)
      (List.replicate m (feedbackRate p hp hp1)) := by
  induction m generalizing a with
  | zero => exact .done
  | succ m ih =>
    exact .node (feedback_realization p hp hp1 a) (List.length_replicate ..) ih

theorem feedback_paired (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (m : ℕ) :
    PairedMixture Qubit Qubit 2 (idealFeedback m) (noisyFeedback p hp hp1 m)
      (zeroRates :: List.replicate m (feedbackRate p hp hp1)) :=
  .node read_realization (List.length_replicate ..) (feedback_suffix_paired p hp hp1 m)

theorem feedback_survival (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (m : ℕ) :
    survival (zeroRates :: List.replicate m (feedbackRate p hp hp1))=(1-p)^m := by
  simp [survival,retention,zeroRates,feedbackRate]

theorem feedback_changed_input (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (m : ℕ)
    {X Y : Matrix Joint Joint ℂ} (hX : IsDensityOperator X) (hY : IsDensityOperator Y) :
    outputDistance Qubit Qubit 2 (idealFeedback m) (noisyFeedback p hp hp1 m) X Y ≤
      (1-p)^m*traceDist X Y+1-(1-p)^m := by
  simpa only [feedback_survival] using
    pairedMixture_changed_input Qubit Qubit 2 (feedback_paired p hp hp1 m) hX hY

/-- The survival bound is attained at every depth by readout noise alone, on equal inputs. -/
theorem feedback_survival_sharp (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (m : ℕ) :
    outputDistance Qubit Qubit 2 (idealFeedback m) (noisyFeedback p hp hp1 m)
      correlatedInput correlatedInput =
      1-survival (zeroRates :: List.replicate m (feedbackRate p hp hp1)) ∧
    historyVariation Qubit Qubit 2 (idealFeedback m) (noisyFeedback p hp hp1 m)
      correlatedInput correlatedInput =
      1-survival (zeroRates :: List.replicate m (feedbackRate p hp hp1)) := by
  rw [feedback_survival]
  exact ⟨(noisyFeedback_exact p hp hp1 m).1,(noisyFeedback_exact p hp hp1 m).2.1⟩

end SKEFTHawking.QuantumNetwork.FiniteAdaptiveMixtureSurvival
