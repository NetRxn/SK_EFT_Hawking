import SKEFTHawking.APSEta.SymTFTBridge
import SKEFTHawking.HiddenSectorClassification
import SKEFTHawking.AnomalyPhaseCharacter

/-!
# Charge-resolved anomaly cancellation for the three-generation Weyl table

For the discrete charge `X = 5(B-L) - 4Y`, each entry of the existing Standard Model table has
charge `1` modulo `4` in the left-handed basis. Weighting the table by the
charge response `w` gives `(45 + N) * w 1` in `ZMod 16` for three generations without
right-handed neutrinos and `N` additional singlets of the conjugate-neutrino charge.

The physical interpretation assumes the chosen symmetry and spectrum, additive response
of Weyl components, and periodicity of the single-component response modulo `4`.
The eighth power of its phase supplies an exact test for the generator condition once the
single-field response has been identified with an integer phase label. The Ising match is
a separate, stronger normalization hypothesis. For a generator response, the allowed
cancellation counts form the residue class `N ≡ 3 (mod 16)`. A physical source for the
one-field response and the identification of the particles that supply it are open inputs.
-/

namespace SKEFTHawking.ChargeResolvedAnomaly

open AnomalyPhase

/-- Each multiplet in the Weyl table has raw charge in the residue class of `1`. -/
theorem charge_one_mod_four (f : SMFermion) :
    ∃ k : ℤ, z4ChargeRaw f = 1 + (k : ℚ) * 4 := by
  cases f
  · exact ⟨0, by rw [z4_Q_L]; norm_num⟩
  · exact ⟨0, by rw [z4_u_R_bar]; norm_num⟩
  · exact ⟨-1, by rw [z4_d_R_bar]; norm_num⟩
  · exact ⟨-1, by rw [z4_L]; norm_num⟩
  · exact ⟨0, by rw [z4_e_R_bar]; norm_num⟩
  · exact ⟨1, by rw [z4_nu_R_bar]; norm_num⟩

/-- Additive response of the three-generation table and `N` singlets with the
charge of `SMFermion.nu_R_bar`. The table multiplicities count individual Weyl components. -/
def index (w : ℚ → ZMod 16) (N : ℕ) : ZMod 16 :=
  3 * (∑ f ∈ SMFermionNoNuR, (components f : ZMod 16) * w (z4ChargeRaw f)) +
    (N : ZMod 16) * w (z4ChargeRaw .nu_R_bar)

/-- A period-four response reduces the table sum to one value, weighted by the
actual component count. -/
theorem index_factor (w : ℚ → ZMod 16) (hp : Function.Periodic w 4) (N : ℕ) :
    index w N = ((45 + N : ℕ) : ZMod 16) * w 1 := by
  have hw (f : SMFermion) : w (z4ChargeRaw f) = w 1 := by
    obtain ⟨k, hk⟩ := charge_one_mod_four f
    rw [hk]
    simpa only [zsmul_eq_mul] using hp.zsmul k 1
  have h : ∑ f ∈ SMFermionNoNuR, components f = 15 := by decide +kernel
  unfold index
  simp_rw [hw]
  rw [← Finset.sum_mul, ← Nat.cast_sum, h, Nat.cast_add]
  push_cast
  ring

/-- A generator response forces cancellation precisely when the singlet count
is `3` modulo `16`. -/
theorem cancellation_iff (w : ℚ → ZMod 16) (hp : Function.Periodic w 4)
    (hu : IsUnit (w 1)) (N : ℕ) : index w N = 0 ↔ (N : ZMod 16) = 3 := by
  rw [index_factor w hp N, ← hidden_sector_anomaly_value N]
  exact ⟨fun h ↦ hu.mul_right_cancel (h.trans (zero_mul _).symm),
    fun h ↦ by rw [h, zero_mul]⟩

/-- The generator hypothesis is also necessary for the cancellation criterion to
hold for all counts. At `N = 11` the total coefficient is `8` in `ZMod 16`,
which kills every nonunit. -/
theorem sharp_condition (w : ℚ → ZMod 16) (hp : Function.Periodic w 4) :
    (∀ N : ℕ, index w N = 0 ↔ (N : ZMod 16) = 3) ↔ IsUnit (w 1) := by
  refine ⟨fun h ↦ ?_, fun hu ↦ cancellation_iff w hp hu⟩
  have h11 : index w 11 ≠ 0 := fun e ↦
    (by decide : ((11 : ℕ) : ZMod 16) ≠ 3) ((h 11).mp e)
  rw [index_factor w hp] at h11
  have hfin : ∀ x : ZMod 16, ((45 + 11 : ℕ) : ZMod 16) * x ≠ 0 → IsUnit x := by
    decide +kernel
  exact hfin _ h11

/-- If the one-field response has the computed Ising phase, its label is a
generator and the cancellation criterion holds. -/
theorem cancellation_of_ising_match (w : ℚ → ZMod 16) (hp : Function.Periodic w 4)
    (ν : ℤ) (hw : w 1 = (ν : ZMod 16))
    (hm : AnomalyPhase.anomalyPhase ν = AnomalyPhase.isingPhase) (N : ℕ) :
    index w N = 0 ↔ (N : ZMod 16) = 3 := by
  have hd := (AnomalyPhase.anomalyPhase_eq_isingPhase_iff ν).mp hm
  have hz : ((ν - 1 : ℤ) : ZMod 16) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr hd
  rw [Int.cast_sub, Int.cast_one, sub_eq_zero] at hz
  exact cancellation_iff w hp (by rw [hw, hz]; exact isUnit_one) N

/-- The nonzero constant response `2` cancels at `N = 11`, outside the required
residue class for a generator. -/
theorem nonunit_control :
    Function.Periodic (fun _ : ℚ ↦ (2 : ZMod 16)) 4 ∧
    (2 : ZMod 16) ≠ 0 ∧ index (fun _ ↦ 2) 11 = 0 ∧ (11 : ZMod 16) ≠ 3 := by
  have hp : Function.Periodic (fun _ : ℚ ↦ (2 : ZMod 16)) 4 := fun _ ↦ rfl
  rw [index_factor _ hp]
  exact ⟨hp, by decide, by decide, by decide⟩

/-- The eighth power detects a generator without choosing one of the eight odd labels. -/
theorem eighth_power_iff_unit (ν : ℤ) :
    anomalyPhase ν ^ 8 = -1 ↔ IsUnit (ν : ZMod 16) := by
  have hpow : anomalyPhase ν ^ 8 = anomalyPhase (8 * ν) := by
    unfold anomalyPhase
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h8 : anomalyPhase 8 = -1 := by
    unfold anomalyPhase
    rw [← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  have hfin : ∀ x : ZMod 16, 8 * x - 8 = 0 ↔ IsUnit x := by decide +kernel
  rw [hpow, ← h8, anomalyPhase_faithful]
  have hdiv := ZMod.intCast_zmod_eq_zero_iff_dvd (8 * ν - 8) 16
  push_cast at hdiv
  exact hdiv.symm.trans (hfin _)

/-- The sign test requires an independent identification with the one-field response. -/
theorem cancellation_iff_eighth_power (w : ℚ → ZMod 16) (hp : Function.Periodic w 4)
    (ν : ℤ) (hw : w 1 = (ν : ZMod 16)) :
    (∀ N : ℕ, index w N = 0 ↔ (N : ZMod 16) = 3) ↔ anomalyPhase ν ^ 8 = -1 := by
  rw [sharp_condition w hp, hw, eighth_power_iff_unit]

/-- A phase with the right sign need not agree with the normalized Ising phase. -/
theorem label_three_control :
    anomalyPhase 3 ^ 8 = -1 ∧ anomalyPhase 3 ≠ isingPhase := by
  rw [eighth_power_iff_unit, Ne, anomalyPhase_eq_isingPhase_iff]
  decide +kernel

/-- A check on a candidate source only. The current analog map returns zero by definition. -/
theorem analog_map_control (s : APSEta.Substrate) (ν : ℤ)
    (h : (ν : ZMod 16) = APSEta.wittenYonekuraToZ16 s) :
    anomalyPhase ν ^ 8 ≠ -1 := by
  rw [Ne, eighth_power_iff_unit, h, APSEta.wittenYonekuraToZ16_zero]
  decide +kernel

end SKEFTHawking.ChargeResolvedAnomaly
