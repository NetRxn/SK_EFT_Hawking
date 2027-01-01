import SKEFTHawking.QuantumNetwork.ShallowCircuitOrder
import SKEFTHawking.IsingPlusState

/-!
# The circuit depth of the symmetric Ising state

The model is the zero-field Ising model on `ℤᵈ` of `IsingOrder`, with spontaneous magnetisation
`m = spontMag ι β` and critical value `criticalBeta ι`. The target is the symmetric state, the mean
of the plus and the minus state, restricted to the cube of side `L = 2 n + 1` (`cubeLaw`). It is
compared with the output of a circuit of block channels on a product state, in the sense of
`ShallowCircuitOrder`. The circuit can have any number of wires besides the sites of the cube.

* `logb_le_depth_symState`: with blocks of at most two wires, without any condition on their
  positions, a circuit that prepares the target up to a trace distance `δ < m² / 2` has depth at
  least `log₄ (Lᵈ (m² - 2 δ)² / 8)`.
* `cube_mul_sq_le_of_local_symState`, `side_le_depth_symState`: if every block has diameter at most
  `r` in the sup distance of `ℤᵈ`, then `Lᵈ (m² - 2 δ)² ≤ 8 (4 r D + 1)ᵈ`. So for fixed `r`, `d`
  and `m² - 2 δ > 0` the depth `D` is at least proportional to the side `L`.
* `ising_depth_of_criticalBeta_lt`: for `d ≥ 2` and every `β` above the critical value `m > 0`, and
  both bounds hold at the distance `δ = m² / 4`.
* `depth_boxSymState`: the same two bounds for the mean of the finite-volume laws in the cube with
  plus and with minus spins outside.
* `ising_traceDist_ge_of_one_le`: for `d ≥ 2`, `β ≥ 1` and a cube of side at least `25`, every
  circuit of depth at most three with two-wire blocks stays at trace distance at least `1 / 5`.
* `exists_local_layer`: one layer with a single block of range `2 n` prepares every law of the spins
  in the cube, so the depth need not grow if the range grows with the side.
* `tendsto_mean_sq_cubeLaw_zero`, `tendsto_mean_sq_cubeLaw_dim_one`: for `d ≥ 2` below the critical
  value, and for `d = 1` at every `β ≥ 0`, the mean square of the average spin tends to zero. So
  for each fixed `q > 0` the hypothesis `SymmetricOrder` fails for large cubes, and the bounds with
  `m²` are empty because `m = 0`. That the bound with the mean square itself in place of `q` becomes
  trivial is not proved.

## Scope

The bounds are lower bounds. This file proves no upper bound on the depth at a range `r` that stays
fixed while the cube grows, or with two-wire blocks. For `d tanh (2 β) < 1` there is one at range 2,
`HeatBathCircuit.exists_circuit_symState`. Nothing
is proved about `m` at the critical value, so no nontrivial bound is claimed there. The input is a
product state and no randomness is shared between blocks. One shared random bit defeats the
argument, because the symmetric state is a mixture of two states and the bit can select one of
them. The target is classical: it is diagonal in the computational basis. The bounds
`half_sub_sqrt_le_traceDist_symState` and `half_sub_sqrt_le_traceDist_local_symState` apply to
every circuit, without the hypothesis that it prepares the target. For local layers that
hypothesis can be met: one layer of range `2 n` prepares the target (`exists_local_layer`). For
two-wire blocks it is shown here only for the cube with one site.

Light-cone bounds are due to S. Bravyi, M. B. Hastings and F. Verstraete, Phys. Rev. Lett. 97 (2006)
050401. For phases of mixed states defined by local channels see M. B. Hastings, Phys. Rev. Lett.
107 (2011) 210501, and A. Coser and D. Pérez-García, Quantum 3 (2019) 174. No novelty is claimed.
-/

noncomputable section

open MeasureTheory

namespace SKEFTHawking.QuantumNetwork.IsingCircuitDepth

open IsingOrder (Config cube)
open IsingCritical (spontMag criticalBeta)
open IsingPlusState (symState avgSpin boxState)
open FiniteLocalChannelLayer (tensor tensor_density)
open ShallowCircuitOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The law of the spins in a cube -/

/-- The law of the spins in the cube of side `2 n + 1` under a measure on spin configurations. -/
def cubeLaw (μ : Measure (Config ι)) (n : ℕ) (ξ : cube ι n → Bool) : ℝ :=
  (μ.map fun τ (x : cube ι n) ↦ τ x).real {ξ}

private theorem measurable_restrict (n : ℕ) :
    Measurable fun (τ : Config ι) (x : cube ι n) ↦ τ x :=
  Measurable.of_eval fun x ↦ measurable_pi_apply x.1

/-- A mean under `cubeLaw μ n` is the integral over `μ` of the same function of the spins in the
cube. -/
theorem mean_cubeLaw (μ : Measure (Config ι)) [IsProbabilityMeasure μ] (n : ℕ)
    (g : (cube ι n → Bool) → ℝ) :
    mean (cubeLaw μ n) g = ∫ τ, g (fun x ↦ τ x) ∂μ := by
  rw [← integral_map (f := g) (measurable_restrict n).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, integral_fintype Integrable.of_finite]
  rfl

/-- The law of the spins in a cube is a probability law. -/
theorem isLaw_cubeLaw (μ : Measure (Config ι)) [IsProbabilityMeasure μ] (n : ℕ) :
    IsLaw (cubeLaw μ n) := by
  refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  have h := mean_cubeLaw μ n fun _ ↦ 1
  simpa [mean] using h

/-- If `μ` is invariant under turning over all spins, so is the law in the cube. -/
theorem cubeLaw_flip {μ : Measure (Config ι)} (hμ : μ.map (fun τ x ↦ !τ x) = μ) (n : ℕ)
    (ξ : cube ι n → Bool) : cubeLaw μ n (fun x ↦ !ξ x) = cubeLaw μ n ξ := by
  have hN : Measurable fun (τ : Config ι) x ↦ !τ x :=
    Measurable.of_eval fun x ↦ (measurable_of_countable not).comp (measurable_pi_apply x)
  have hs (ζ : cube ι n → Bool) :
      MeasurableSet ((fun (τ : Config ι) (x : cube ι n) ↦ τ x) ⁻¹' {ζ}) :=
    measurable_restrict n (measurableSet_singleton ζ)
  unfold cubeLaw
  rw [map_measureReal_apply (measurable_restrict n) (measurableSet_singleton _),
    map_measureReal_apply (measurable_restrict n) (measurableSet_singleton _)]
  conv_lhs => rw [← hμ]
  rw [map_measureReal_apply hN (hs _)]
  congr 1
  ext τ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
  exact forall_congr' fun x ↦ Bool.not_inj_iff

/-- The mean square magnetization of the law in the cube is that of the average spin. -/
theorem mean_sq_cubeLaw (μ : Measure (Config ι)) [IsProbabilityMeasure μ] (n : ℕ) :
    mean (cubeLaw μ n) (fun ξ ↦ magnetization ξ ^ 2) = ∫ τ, avgSpin n τ ^ 2 ∂μ := by
  rw [mean_cubeLaw]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  refine congrArg (· ^ 2) ?_
  change (∑ x : cube ι n, ClassicalIsing.spin (τ x)) / (Fintype.card (cube ι n) : ℝ) = _
  rw [Finset.sum_coe_sort (cube ι n) fun x ↦ ClassicalIsing.spin (τ x), Fintype.card_coe]
  rfl

/-- The cube has `(2 n + 1) ^ d` sites. -/
theorem card_cube (n : ℕ) : (cube ι n).card = (2 * n + 1) ^ Fintype.card ι := by
  have h : ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 := by omega
  rw [cube, Pi.card_Icc]
  simp only [Int.card_Icc, h, Finset.prod_const, Finset.card_univ]

/-- **Symmetric order in a cube.** The law does not change if all spins are turned over, and the
mean square of the average spin in the cube of side `2 n + 1` is at least `q`. -/
structure SymmetricOrder (μ : Measure (Config ι)) (n : ℕ) (q : ℝ) : Prop where
  /-- Turning over all spins keeps the measure. -/
  map_not : μ.map (fun τ x ↦ !τ x) = μ
  /-- The mean square of the average spin is at least `q`. -/
  le_mean_sq : q ≤ ∫ τ, avgSpin n τ ^ 2 ∂μ

/-- For `β ≥ 0` the symmetric Ising state has symmetric order `m²` in every cube. -/
theorem symmetricOrder_symState {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    SymmetricOrder (symState ι β) n (spontMag ι β ^ 2) :=
  ⟨IsingPlusState.symState_map_not hβ, IsingPlusState.spontMag_sq_le_integral_avgSpin_sq hβ n⟩

/-! ## Bounds for every symmetric ordered law -/

section Circuit

variable {V : Type*} [Fintype V] [DecidableEq V] {μ : Measure (Config ι)} [IsProbabilityMeasure μ]
  {n : ℕ} {q : ℝ} {ρ : V → Matrix Bool Bool ℂ}

/-- **Size of the cube against overlap.** Let `μ` have symmetric order `q` in the cube. If a circuit
in which the cone of every output site meets the cones of at most `N` output sites prepares the law
in the cube up to a trace distance `δ < q / 2`, then `(2 n + 1)ᵈ (q - 2 δ)² ≤ 8 N`. -/
theorem SymmetricOrder.cube_mul_sq_le (h : SymmetricOrder μ n q)
    (hρ : ∀ v, IsDensityOperator (ρ v)) (Ls : List (WireLayer V Bool)) (e : cube ι n ↪ V) {N : ℕ}
    (hN : ∀ x, (overlap Ls e x).card ≤ N) {δ : ℝ} (hqδ : 2 * δ < q)
    (hδ : traceDist (reducedState e (run Ls (tensor ρ))) (diagonalState (cubeLaw μ n)) ≤ δ) :
    (2 * n + 1 : ℝ) ^ Fintype.card ι * (q - 2 * δ) ^ 2 ≤ 8 * N := by
  have h1 := card_mul_sq_le_of_overlap hρ Ls e hN abs_spin_le
    (diagonalState_density (isLaw_cubeLaw μ n))
    (by rw [law_diagonalState]; exact prob_magnetization_symm (cubeLaw_flip h.map_not n))
    (by rw [law_diagonalState]; exact h.le_mean_sq.trans_eq (mean_sq_cubeLaw μ n).symm) hqδ hδ
  rw [Fintype.card_coe, card_cube] at h1
  exact_mod_cast h1

/-- **A distance bound for every circuit.** If the cone of every output site meets the cones of at
most `N` output sites, the output is at trace distance at least
`(q - √(8 N / (2 n + 1)ᵈ)) / 2` from a law with symmetric order `q`. -/
theorem SymmetricOrder.half_sub_sqrt_le (h : SymmetricOrder μ n q)
    (hρ : ∀ v, IsDensityOperator (ρ v)) (Ls : List (WireLayer V Bool)) (e : cube ι n ↪ V) {N : ℕ}
    (hN : ∀ x, (overlap Ls e x).card ≤ N) :
    (q - √(8 * N / (2 * n + 1 : ℝ) ^ Fintype.card ι)) / 2 ≤
      traceDist (reducedState e (run Ls (tensor ρ))) (diagonalState (cubeLaw μ n)) := by
  have hc : 0 < (cube ι n).card := (pow_pos (Nat.succ_pos _) _).trans_eq (card_cube n).symm
  have : Nonempty (cube ι n) := (Finset.card_pos.mp hc).to_subtype
  have h1 := half_sub_sqrt_le_traceDist (q := q) hρ Ls e hN abs_spin_le
    (diagonalState_density (isLaw_cubeLaw μ n))
    (by rw [law_diagonalState]; exact prob_magnetization_symm (cubeLaw_flip h.map_not n))
    (by rw [law_diagonalState]; exact h.le_mean_sq.trans_eq (mean_sq_cubeLaw μ n).symm)
  rw [Fintype.card_coe, card_cube] at h1
  exact_mod_cast h1

/-- **Logarithmic depth.** A circuit with blocks of at most two wires that prepares a law with
symmetric order `q` in the cube up to a trace distance `δ < q / 2` has depth at least
`log₄ ((2 n + 1)ᵈ (q - 2 δ)² / 8)`. -/
theorem SymmetricOrder.logb_le_depth (h : SymmetricOrder μ n q)
    (hρ : ∀ v, IsDensityOperator (ρ v)) (Ls : List (WireLayer V Bool))
    (hb : ∀ L ∈ Ls, L.BlockSizeLE 2) (e : cube ι n ↪ V) {δ : ℝ} (hqδ : 2 * δ < q)
    (hδ : traceDist (reducedState e (run Ls (tensor ρ))) (diagonalState (cubeLaw μ n)) ≤ δ) :
    Real.logb 4 ((2 * n + 1 : ℝ) ^ Fintype.card ι * (q - 2 * δ) ^ 2 / 8) ≤ Ls.length := by
  have h1 := ShallowCircuitOrder.logb_le_depth hρ Ls le_rfl hb e abs_spin_le
    (diagonalState_density (isLaw_cubeLaw μ n))
    (by rw [law_diagonalState]; exact prob_magnetization_symm (cubeLaw_flip h.map_not n))
    (by rw [law_diagonalState]; exact h.le_mean_sq.trans_eq (mean_sq_cubeLaw μ n).symm) hqδ hδ
  rw [Fintype.card_coe, card_cube] at h1
  norm_num at h1
  exact h1

/-! ## Local circuits -/

/-- A layer is local with range `r` if any two wires of one block are placed at sites of `ℤᵈ` at sup
distance at most `r`. The map `pos` places every wire at a site, and several wires can share a
site. -/
def IsLocalLayer (pos : V → ι → ℤ) (r : ℕ) (L : WireLayer V Bool) : Prop :=
  ∀ v w, L.blockOf v = L.blockOf w → dist (pos v) (pos w) ≤ r

omit [DecidableEq ι] in
/-- **Light cones of local circuits.** In a circuit of depth `D` with local layers of range `r`, the
backward cone of `S` lies within sup distance `r D` of `S`. -/
theorem exists_dist_le_of_mem_cone {pos : V → ι → ℤ} {r : ℕ} {Ls : List (WireLayer V Bool)}
    (hL : ∀ L ∈ Ls, IsLocalLayer pos r L) {S : Finset V} {v : V} (hv : v ∈ cone Ls S) :
    ∃ u ∈ S, dist (pos u) (pos v) ≤ r * Ls.length := by
  induction Ls generalizing v with
  | nil => exact ⟨v, hv, by simp⟩
  | cons L Ls ih =>
    obtain ⟨z, hz, hzv⟩ := L.mem_spread.mp hv
    obtain ⟨u, hu, huz⟩ := ih (fun L' hL' ↦ hL L' (by simp [hL'])) hz
    refine ⟨u, hu, (dist_triangle _ (pos z) _).trans ((add_le_add huz
      (hL L (by simp) z v hzv)).trans_eq ?_)⟩
    rw [List.length_cons]
    push_cast
    ring

/-- **Overlap in local circuits.** If the output wires sit at different sites, the cone of an output
wire meets the cones of at most `(4 r D + 1)ᵈ` output wires, whatever the number of ancillas. -/
theorem card_overlap_le_of_local {W : Type*} [Fintype W] {pos : V → ι → ℤ} {r : ℕ}
    {Ls : List (WireLayer V Bool)} (hL : ∀ L ∈ Ls, IsLocalLayer pos r L) {e : W ↪ V}
    (he : Function.Injective fun w ↦ pos (e w)) (w : W) :
    (overlap Ls e w).card ≤ (4 * r * Ls.length + 1) ^ Fintype.card ι := by
  have hmap : ∀ u ∈ overlap Ls e w, pos (e u) ∈ Finset.Icc
      (fun i ↦ pos (e w) i - (2 * r * Ls.length : ℕ))
      (fun i ↦ pos (e w) i + (2 * r * Ls.length : ℕ)) := fun u hu ↦ by
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨a, ha, h1⟩ := exists_dist_le_of_mem_cone hL (Finset.mem_inter.mp hz).1
    obtain ⟨b, hb, h2⟩ := exists_dist_le_of_mem_cone hL (Finset.mem_inter.mp hz).2
    rw [Finset.mem_singleton.mp ha] at h1
    rw [Finset.mem_singleton.mp hb, dist_comm] at h2
    have h3 (i : ι) : |pos (e w) i - pos (e u) i| ≤ ((2 * r * Ls.length : ℕ) : ℤ) := by
      have h4 := (dist_le_pi_dist (pos (e w)) (pos (e u)) i).trans
        ((dist_triangle _ (pos z) _).trans (add_le_add h1 h2))
      rw [Int.dist_eq] at h4
      have h5 : |(pos (e w) i : ℝ) - pos (e u) i| ≤ ((2 * r * Ls.length : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h5
    exact Finset.mem_Icc.mpr ⟨fun i ↦ by linarith [(abs_le.mp (h3 i)).2],
      fun i ↦ by linarith [(abs_le.mp (h3 i)).1]⟩
  refine (Finset.card_le_card_of_injOn _ hmap he.injOn).trans_eq ?_
  have h (a : ℤ) (k : ℕ) : (a + k + 1 - (a - k)).toNat = 2 * k + 1 := by omega
  rw [Pi.card_Icc]
  simp only [Int.card_Icc, h, Finset.prod_const, Finset.card_univ]
  ring

omit [Fintype V] [DecidableEq V] in
private theorem injective_pos {pos : V → ι → ℤ} {e : cube ι n ↪ V} (he : ∀ x, pos (e x) = x) :
    Function.Injective fun x ↦ pos (e x) := fun x y hxy ↦
  Subtype.ext (((he x).symm.trans hxy).trans (he y))

/-- **Size of the cube against the depth of a local circuit.** Let the output wire of a site `x` of
the cube be placed at `x`. If a circuit of depth `D` with local layers of range `r` prepares a law
with symmetric order `q` up to a trace distance `δ < q / 2`, then
`(2 n + 1)ᵈ (q - 2 δ)² ≤ 8 (4 r D + 1)ᵈ`. -/
theorem SymmetricOrder.cube_mul_sq_le_of_local (h : SymmetricOrder μ n q)
    (hρ : ∀ v, IsDensityOperator (ρ v)) {Ls : List (WireLayer V Bool)} {pos : V → ι → ℤ} {r : ℕ}
    (hL : ∀ L ∈ Ls, IsLocalLayer pos r L) {e : cube ι n ↪ V} (he : ∀ x, pos (e x) = x) {δ : ℝ}
    (hqδ : 2 * δ < q)
    (hδ : traceDist (reducedState e (run Ls (tensor ρ))) (diagonalState (cubeLaw μ n)) ≤ δ) :
    (2 * n + 1 : ℝ) ^ Fintype.card ι * (q - 2 * δ) ^ 2 ≤
      8 * (4 * r * Ls.length + 1) ^ Fintype.card ι := by
  have h1 := h.cube_mul_sq_le hρ Ls e (card_overlap_le_of_local hL (injective_pos he)) hqδ hδ
  exact_mod_cast h1

/-- **Depth proportional to the side.** Under the hypotheses of
`SymmetricOrder.cube_mul_sq_le_of_local`, in dimension `d ≥ 1`, the depth is at least
`((2 n + 1) ((q - 2 δ)² / 8) ^ (1 / d) - 1) / (4 r)`. For `r = 0` this is zero by convention, and
`SymmetricOrder.cube_mul_sq_le_of_local` says more. -/
theorem SymmetricOrder.side_le_depth [Nonempty ι] (h : SymmetricOrder μ n q)
    (hρ : ∀ v, IsDensityOperator (ρ v)) {Ls : List (WireLayer V Bool)} {pos : V → ι → ℤ} {r : ℕ}
    (hL : ∀ L ∈ Ls, IsLocalLayer pos r L) {e : cube ι n ↪ V} (he : ∀ x, pos (e x) = x) {δ : ℝ}
    (hqδ : 2 * δ < q)
    (hδ : traceDist (reducedState e (run Ls (tensor ρ))) (diagonalState (cubeLaw μ n)) ≤ δ) :
    ((2 * n + 1) * ((q - 2 * δ) ^ 2 / 8) ^ (Fintype.card ι : ℝ)⁻¹ - 1) / (4 * r) ≤ Ls.length := by
  have h1 := h.cube_mul_sq_le_of_local hρ hL he hqδ hδ
  have h2 : (2 * n + 1 : ℝ) * ((q - 2 * δ) ^ 2 / 8) ^ (Fintype.card ι : ℝ)⁻¹ ≤
      4 * r * Ls.length + 1 := by
    refine le_of_pow_le_pow_left₀ (Fintype.card_ne_zero (α := ι)) (by positivity) ?_
    rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero]
    linarith
  refine div_le_of_le_mul₀ (by positivity) (Nat.cast_nonneg _) ?_
  linarith

end Circuit

/-! ## One layer of large range -/

section Sample

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem blockSizeLE_card (L : WireLayer V Bool) : L.BlockSizeLE (Fintype.card V) :=
  fun _ ↦ Fintype.card_subtype_le _

private theorem sqrt_mul_sqrt {a : ℝ} (ha : 0 ≤ a) : (√a : ℂ) * (√a : ℂ) = a := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha]

/-- The layer with a single block that discards its input and prepares the diagonal state of the
law `p`. -/
private def sampleLayer {p : (V → Bool) → ℝ} (hp : IsLaw p) : WireLayer V Bool where
  blocks := 1
  blockOf _ := 0
  count _ := Fintype.card ((V → Bool) × (V → Bool))
  operator j a := Matrix.single
    (fun w ↦ ((Fintype.equivFin ((V → Bool) × (V → Bool))).symm a).1 w.1)
    (fun w ↦ ((Fintype.equivFin ((V → Bool) × (V → Bool))).symm a).2 w.1)
    (√(p ((Fintype.equivFin ((V → Bool) × (V → Bool))).symm a).1) : ℂ)
  normalized j := by
    let T := {w : V // (0 : Fin 1) = j}
    let R : (V → Bool) ≃ (T → Bool) :=
      (Equiv.subtypeUnivEquiv fun _ ↦ Subsingleton.elim _ _).symm.arrowCongr (Equiv.refl Bool)
    refine ((Fintype.equivFin ((V → Bool) × (V → Bool))).symm.sum_comp fun r ↦
      (Matrix.single (R r.1) (R r.2) (√(p r.1) : ℂ))ᴴ *
        Matrix.single (R r.1) (R r.2) (√(p r.1) : ℂ)).trans ?_
    have h (r : (V → Bool) × (V → Bool)) :
        (Matrix.single (R r.1) (R r.2) (√(p r.1) : ℂ))ᴴ *
          Matrix.single (R r.1) (R r.2) (√(p r.1) : ℂ) =
            Matrix.single (R r.2) (R r.2) (p r.1 : ℂ) := by
      rw [Matrix.conjTranspose_single, Matrix.single_mul_single_same, Complex.star_def,
        Complex.conj_ofReal, sqrt_mul_sqrt (hp.nonneg _)]
    simp only [h]
    rw [Fintype.sum_prod_type_right]
    have h1 (y : V → Bool) : ∑ x, Matrix.single (R y) (R y) (p x : ℂ) =
        Matrix.single (R y) (R y) 1 := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.single_apply]
      split_ifs
      · exact_mod_cast hp.sum_eq_one
      · simp
    simp only [h1]
    rw [R.sum_comp fun s ↦ Matrix.single s s (1 : ℂ)]
    ext x y
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and]

private theorem sampleLayer_action {p : (V → Bool) → ℝ} (hp : IsLaw p)
    {X : Matrix (V → Bool) (V → Bool) ℂ} (hX : IsDensityOperator X) :
    (sampleLayer hp).action X = diagonalState p := by
  let L := sampleLayer hp
  let E : (V → Bool) × (V → Bool) ≃ L.Selector :=
    (Fintype.equivFin ((V → Bool) × (V → Bool))).trans
      (Equiv.funUnique (Fin 1) (Fin (Fintype.card ((V → Bool) × (V → Bool))))).symm
  have hK (r : (V → Bool) × (V → Bool)) :
      L.physicalKraus (E r) = Matrix.single r.1 r.2 (√(p r.1) : ℂ) := by
    have h1 : (fun j ↦ L.operator j (E r j)) =
        fun j ↦ Matrix.single (L.split r.1 j) (L.split r.2 j) (√(p r.1) : ℂ) := by
      funext (j : Fin 1)
      have hs : (Fintype.equivFin ((V → Bool) × (V → Bool))).symm (Fintype.equivFin _ r) = r :=
        Equiv.symm_apply_apply _ r
      change Matrix.single
        (fun w : {w : V // (0 : Fin 1) = j} ↦
          ((Fintype.equivFin ((V → Bool) × (V → Bool))).symm (Fintype.equivFin _ r)).1 w.1)
        (fun w : {w : V // (0 : Fin 1) = j} ↦
          ((Fintype.equivFin ((V → Bool) × (V → Bool))).symm (Fintype.equivFin _ r)).2 w.1)
        (√(p ((Fintype.equivFin ((V → Bool) × (V → Bool))).symm (Fintype.equivFin _ r)).1) : ℂ) = _
      rw [hs]
      rfl
    rw [WireLayer.physicalKraus, h1, tensor_single]
    have h2 : ∏ _j : Fin L.blocks, (√(p r.1) : ℂ) = √(p r.1) :=
      Fintype.prod_unique fun _ : Fin 1 ↦ (√(p r.1) : ℂ)
    rw [h2]
    ext x z
    simp [FiniteLocalChannelLayer.pull, Matrix.single_apply]
  have h2 : L.action X = ∑ a, L.physicalKraus a * X * (L.physicalKraus a)ᴴ :=
    (Fintype.equivFin L.Selector).symm.sum_comp
      (fun a ↦ L.physicalKraus a * X * (L.physicalKraus a)ᴴ)
  have h3 (r : (V → Bool) × (V → Bool)) : L.physicalKraus (E r) * X * (L.physicalKraus (E r))ᴴ =
      Matrix.single r.1 r.1 (p r.1 * X r.2 r.2) := by
    rw [hK, Matrix.conjTranspose_single, Matrix.single_mul_mul_single, Complex.star_def,
      Complex.conj_ofReal, mul_right_comm, sqrt_mul_sqrt (hp.nonneg _)]
  have ht : ∑ y, X y y = 1 := hX.2
  change L.action X = _
  rw [h2, ← E.sum_comp, Fintype.sum_prod_type]
  simp only [h3]
  ext a b
  simp only [Matrix.sum_apply, Matrix.single_apply, diagonalState, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp [← Finset.mul_sum, ht]
  · rw [ite_eq_right hab]
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
      ite_eq_right fun h ↦ hab (h.1.symm.trans h.2)

private theorem exists_layer_action_eq {p : (V → Bool) → ℝ} (hp : IsLaw p) :
    ∃ L : WireLayer V Bool, ∀ X, IsDensityOperator X → L.action X = diagonalState p :=
  ⟨sampleLayer hp, fun _ hX ↦ sampleLayer_action hp hX⟩

/-- **One layer whose range is the side of the cube prepares every law.** For every law `p` of the
spins in the cube of side `2 n + 1` there is a layer, local with range `2 n`, that takes every state
to the diagonal state of `p`. So the hypotheses of `cube_mul_sq_le_of_local_symState` can be met for
every `n`, with depth one and `δ = 0`, and the factor `1 / r` in the lower bound on the depth cannot
be dropped. For `n = 0` the block has one wire. -/
theorem exists_local_layer (n : ℕ) {p : (cube ι n → Bool) → ℝ} (hp : IsLaw p) :
    ∃ L : WireLayer (cube ι n) Bool, IsLocalLayer (fun x ↦ x.1) (2 * n) L ∧
      L.BlockSizeLE ((2 * n + 1) ^ Fintype.card ι) ∧
      ∀ X, IsDensityOperator X → run [L] X = diagonalState p := by
  obtain ⟨L, hL⟩ := exists_layer_action_eq hp
  have hb := blockSizeLE_card L
  rw [Fintype.card_coe, card_cube] at hb
  refine ⟨L, fun x y _ ↦ ?_, hb, hL⟩
  refine (dist_pi_le_iff (Nat.cast_nonneg _)).mpr fun i ↦ ?_
  have hx := Finset.mem_Icc.mp x.2
  have hy := Finset.mem_Icc.mp y.2
  have h1 := hx.1 i
  have h2 := hx.2 i
  have h3 := hy.1 i
  have h4 := hy.2 i
  have h : |x.1 i - y.1 i| ≤ ((2 * n : ℕ) : ℤ) := by
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Int.dist_eq]
  exact_mod_cast h

end Sample

/-! ## The Ising model -/

section Ising

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} {ρ : V → Matrix Bool Bool ℂ}

/-- **The symmetric Ising state needs logarithmic depth.** Let `β ≥ 0` and let `m` be the
spontaneous magnetisation. A circuit with blocks of at most two wires and a product input, with any
number of ancillas, that prepares the law of the symmetric Ising state in the cube of side `2 n + 1`
up to a trace distance `δ < m² / 2` has depth at least `log₄ ((2 n + 1)ᵈ (m² - 2 δ)² / 8)`. For
`d ≥ 2` and `β` above the critical value `m > 0`, and then such `δ ≥ 0` exist. -/
theorem logb_le_depth_symState {β : ℝ} (hβ : 0 ≤ β) (hρ : ∀ v, IsDensityOperator (ρ v))
    (Ls : List (WireLayer V Bool)) (hb : ∀ L ∈ Ls, L.BlockSizeLE 2) (e : cube ι n ↪ V) {δ : ℝ}
    (hqδ : 2 * δ < spontMag ι β ^ 2)
    (hδ : traceDist (reducedState e (run Ls (tensor ρ)))
      (diagonalState (cubeLaw (symState ι β) n)) ≤ δ) :
    Real.logb 4 ((2 * n + 1 : ℝ) ^ Fintype.card ι * (spontMag ι β ^ 2 - 2 * δ) ^ 2 / 8) ≤
      Ls.length :=
  (symmetricOrder_symState hβ n).logb_le_depth hρ Ls hb e hqδ hδ

/-- **The symmetric Ising state and local circuits.** Let `β ≥ 0` and let `m` be the spontaneous
magnetisation. Let the output wire of a site `x` of the cube be placed at `x`, and the ancillas at
any sites. If a circuit of depth `D` with local layers of range `r` prepares the law of the
symmetric Ising state in the cube up to a trace distance `δ < m² / 2`, then
`(2 n + 1)ᵈ (m² - 2 δ)² ≤ 8 (4 r D + 1)ᵈ`. -/
theorem cube_mul_sq_le_of_local_symState {β : ℝ} (hβ : 0 ≤ β)
    (hρ : ∀ v, IsDensityOperator (ρ v)) {Ls : List (WireLayer V Bool)} {pos : V → ι → ℤ} {r : ℕ}
    (hL : ∀ L ∈ Ls, IsLocalLayer pos r L) {e : cube ι n ↪ V} (he : ∀ x, pos (e x) = x) {δ : ℝ}
    (hqδ : 2 * δ < spontMag ι β ^ 2)
    (hδ : traceDist (reducedState e (run Ls (tensor ρ)))
      (diagonalState (cubeLaw (symState ι β) n)) ≤ δ) :
    (2 * n + 1 : ℝ) ^ Fintype.card ι * (spontMag ι β ^ 2 - 2 * δ) ^ 2 ≤
      8 * (4 * r * Ls.length + 1) ^ Fintype.card ι :=
  (symmetricOrder_symState hβ n).cube_mul_sq_le_of_local hρ hL he hqδ hδ

/-- **The symmetric Ising state needs a depth proportional to the side.** Under the hypotheses of
`cube_mul_sq_le_of_local_symState`, in dimension `d ≥ 1`, the depth of the local circuit is at least
`((2 n + 1) ((m² - 2 δ)² / 8) ^ (1 / d) - 1) / (4 r)`. For `r = 0` this is zero by convention, and
`cube_mul_sq_le_of_local_symState` says more. -/
theorem side_le_depth_symState [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β)
    (hρ : ∀ v, IsDensityOperator (ρ v)) {Ls : List (WireLayer V Bool)} {pos : V → ι → ℤ} {r : ℕ}
    (hL : ∀ L ∈ Ls, IsLocalLayer pos r L) {e : cube ι n ↪ V} (he : ∀ x, pos (e x) = x) {δ : ℝ}
    (hqδ : 2 * δ < spontMag ι β ^ 2)
    (hδ : traceDist (reducedState e (run Ls (tensor ρ)))
      (diagonalState (cubeLaw (symState ι β) n)) ≤ δ) :
    ((2 * n + 1) * ((spontMag ι β ^ 2 - 2 * δ) ^ 2 / 8) ^ (Fintype.card ι : ℝ)⁻¹ - 1) / (4 * r) ≤
      Ls.length :=
  (symmetricOrder_symState hβ n).side_le_depth hρ hL he hqδ hδ

/-- The hypotheses on the circuit in `side_le_depth_symState` and
`cube_mul_sq_le_of_local_symState` can be met in every cube, with `δ = 0`, depth one and range
`2 n`. -/
example {β : ℝ} (hβ : 0 ≤ β) (hm : spontMag ι β ≠ 0) (n : ℕ) :
    ∃ L : WireLayer (cube ι n) Bool, IsLocalLayer (fun x ↦ x.1) (2 * n) L ∧
      2 * (0 : ℝ) < spontMag ι β ^ 2 ∧
      traceDist (reducedState (Function.Embedding.refl _)
        (run [L] (tensor fun _ ↦ (1 / 2 : ℂ) • 1)))
          (diagonalState (cubeLaw (symState ι β) n)) ≤ 0 ∧
      (2 * n + 1 : ℝ) ^ Fintype.card ι * (spontMag ι β ^ 2 - 2 * 0) ^ 2 ≤
        8 * (4 * (2 * n : ℕ) * [L].length + 1) ^ Fintype.card ι := by
  obtain ⟨L, hL, -, h⟩ := exists_local_layer n (isLaw_cubeLaw (symState ι β) n)
  have h1 : 2 * (0 : ℝ) < spontMag ι β ^ 2 := by
    rw [mul_zero]
    positivity
  have h2 : traceDist (reducedState (Function.Embedding.refl _)
      (run [L] (tensor fun _ ↦ (1 / 2 : ℂ) • 1)))
        (diagonalState (cubeLaw (symState ι β) n)) ≤ 0 := by
    rw [reducedState_refl, h _ (tensor_density _ fun _ ↦ half_density), traceDist_self]
  exact ⟨L, hL, h1, h2, cube_mul_sq_le_of_local_symState hβ (fun _ ↦ half_density)
    (by simpa using hL) (fun _ ↦ rfl) h1 h2⟩

/-- The hypotheses on the circuit in `logb_le_depth_symState` can be met with `δ = 0` on the cube of
one site. -/
example {β : ℝ} (hβ : 0 ≤ β) (hm : spontMag ι β ≠ 0) :
    ∃ L : WireLayer (cube ι 0) Bool, L.BlockSizeLE 2 ∧
      traceDist (reducedState (Function.Embedding.refl _)
        (run [L] (tensor fun _ ↦ (1 / 2 : ℂ) • 1)))
          (diagonalState (cubeLaw (symState ι β) 0)) ≤ 0 ∧
      Real.logb 4 ((2 * (0 : ℕ) + 1 : ℝ) ^ Fintype.card ι *
        (spontMag ι β ^ 2 - 2 * 0) ^ 2 / 8) ≤ [L].length := by
  obtain ⟨L, -, hL, h⟩ := exists_local_layer 0 (isLaw_cubeLaw (symState ι β) 0)
  have hb : L.BlockSizeLE 2 := fun j ↦ (hL j).trans (by simp)
  have h1 : 2 * (0 : ℝ) < spontMag ι β ^ 2 := by
    rw [mul_zero]
    positivity
  have h2 : traceDist (reducedState (Function.Embedding.refl _)
      (run [L] (tensor fun _ ↦ (1 / 2 : ℂ) • 1)))
        (diagonalState (cubeLaw (symState ι β) 0)) ≤ 0 := by
    rw [reducedState_refl, h _ (tensor_density _ fun _ ↦ half_density), traceDist_self]
  exact ⟨L, hb, h2, logb_le_depth_symState hβ (fun _ ↦ half_density) [L] (by simpa using hb) _
    h1 h2⟩

/-- **Distance of every circuit with two-wire blocks from the symmetric Ising state.** For `β ≥ 0`,
every circuit of depth `D` with blocks of at most two wires and a product input has an output at
trace distance at least `(m² - √(8 (4 ^ D + 2) / (3 (2 n + 1)ᵈ))) / 2` from the law of the symmetric
Ising state in the cube. -/
theorem half_sub_sqrt_le_traceDist_symState {β : ℝ} (hβ : 0 ≤ β)
    (hρ : ∀ v, IsDensityOperator (ρ v)) (Ls : List (WireLayer V Bool))
    (hb : ∀ L ∈ Ls, L.BlockSizeLE 2) (e : cube ι n ↪ V) :
    (spontMag ι β ^ 2 -
      √(8 * (4 ^ Ls.length + 2) / (3 * (2 * n + 1 : ℝ) ^ Fintype.card ι))) / 2 ≤
      traceDist (reducedState e (run Ls (tensor ρ)))
        (diagonalState (cubeLaw (symState ι β) n)) := by
  refine le_trans ?_ ((symmetricOrder_symState hβ n).half_sub_sqrt_le hρ Ls e
    (card_overlap_le Ls hb e))
  have h := Nat.cast_div_le (α := ℝ) (m := 2 ^ (2 * Ls.length) + 2) (n := 2 + 1)
  rw [pow_mul] at h ⊢
  push_cast at h
  gcongr ?_ / 2
  refine sub_le_sub_left (Real.sqrt_le_sqrt ?_) _
  rw [← div_div]
  gcongr
  norm_num
  linarith

/-- **Distance of every local circuit from the symmetric Ising state.** For `β ≥ 0`, every circuit
of depth `D` with local layers of range `r` and a product input has an output at trace distance at
least `(m² - √(8 (4 r D + 1)ᵈ / (2 n + 1)ᵈ)) / 2` from the law of the symmetric Ising state in the
cube. -/
theorem half_sub_sqrt_le_traceDist_local_symState {β : ℝ} (hβ : 0 ≤ β)
    (hρ : ∀ v, IsDensityOperator (ρ v)) {Ls : List (WireLayer V Bool)} {pos : V → ι → ℤ} {r : ℕ}
    (hL : ∀ L ∈ Ls, IsLocalLayer pos r L) {e : cube ι n ↪ V} (he : ∀ x, pos (e x) = x) :
    (spontMag ι β ^ 2 -
      √(8 * (4 * r * Ls.length + 1) ^ Fintype.card ι / (2 * n + 1 : ℝ) ^ Fintype.card ι)) / 2 ≤
      traceDist (reducedState e (run Ls (tensor ρ)))
        (diagonalState (cubeLaw (symState ι β) n)) := by
  have h := (symmetricOrder_symState hβ n).half_sub_sqrt_le hρ Ls e
    (card_overlap_le_of_local hL (injective_pos he))
  push_cast at h
  exact h

/-- **Explicit numbers.** In dimension at least two and for `β ≥ 1`, on every cube of side at least
`25`, every circuit of depth at most three with blocks of at most two wires and a product input
stays at trace distance at least `1 / 5` from the law of the symmetric Ising state. -/
theorem ising_traceDist_ge_of_one_le [Nontrivial ι] {β : ℝ} (hβ : 1 ≤ β) (hn : 12 ≤ n)
    (hρ : ∀ v, IsDensityOperator (ρ v)) {Ls : List (WireLayer V Bool)}
    (hb : ∀ L ∈ Ls, L.BlockSizeLE 2) (hD : Ls.length ≤ 3) (e : cube ι n ↪ V) :
    1 / 5 ≤ traceDist (reducedState e (run Ls (tensor ρ)))
      (diagonalState (cubeLaw (symState ι β) n)) := by
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  have hm : 73 / 75 ≤ spontMag ι β := ge_of_tendsto' (IsingCritical.tendsto_boxMag hβ0 0)
    fun k ↦ IsingOrder.magnetisation_plus_ge_of_one_le hβ _ _ 0
  refine le_trans ?_ (half_sub_sqrt_le_traceDist_symState hβ0 hρ Ls hb e)
  have h1 : (4 : ℝ) ^ Ls.length ≤ 4 ^ 3 := pow_le_pow_right₀ (by norm_num) hD
  have hn' : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (625 : ℝ) ≤ (2 * n + 1) ^ Fintype.card ι :=
    calc (625 : ℝ) ≤ (2 * n + 1) ^ 2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith) Fintype.one_lt_card
  have h3 : √(8 * (4 ^ Ls.length + 2) / (3 * (2 * n + 1 : ℝ) ^ Fintype.card ι)) ≤ 54 / 100 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- **Above the critical value the symmetric Ising state cannot be prepared by shallow circuits
with two-wire blocks or with layers of fixed range.**
Let `d ≥ 2` and let `β` be above the critical value. Then the spontaneous magnetisation `m` is
positive. Any circuit with a product input and any number of ancillas that prepares the law of the
symmetric Ising state in the cube of side `2 n + 1` up to the trace distance `m² / 4` has depth at
least `log₄ ((2 n + 1)ᵈ m⁴ / 32)` if its blocks have at most two wires, and at least
`((2 n + 1) (m⁴ / 32) ^ (1 / d) - 1) / (4 r)` if its layers are local with range `r`. -/
theorem ising_depth_of_criticalBeta_lt {d : ℕ} (hd : 2 ≤ d) {β : ℝ}
    (h : criticalBeta (Fin d) < β) :
    0 < spontMag (Fin d) β ∧
      ∀ (n : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (ρ : V → Matrix Bool Bool ℂ),
        (∀ v, IsDensityOperator (ρ v)) → ∀ (Ls : List (WireLayer V Bool)) (e : cube (Fin d) n ↪ V),
        traceDist (reducedState e (run Ls (tensor ρ)))
          (diagonalState (cubeLaw (symState (Fin d) β) n)) ≤ spontMag (Fin d) β ^ 2 / 4 →
        ((∀ L ∈ Ls, L.BlockSizeLE 2) →
          Real.logb 4 ((2 * n + 1 : ℝ) ^ d * spontMag (Fin d) β ^ 4 / 32) ≤ Ls.length) ∧
        ∀ (pos : V → Fin d → ℤ) (r : ℕ), (∀ L ∈ Ls, IsLocalLayer pos r L) →
          (∀ x, pos (e x) = x) →
          ((2 * n + 1) * (spontMag (Fin d) β ^ 4 / 32) ^ (d : ℝ)⁻¹ - 1) / (4 * r) ≤
            Ls.length := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  have hβ : 0 ≤ β :=
    le_trans (by positivity) ((IsingCritical.criticalBeta_mem_Icc (ι := Fin d)).1.trans h.le)
  have hm := IsingCritical.spontMag_pos_of_criticalBeta_lt h
  refine ⟨hm, fun n V _ _ ρ hρ Ls e hδ ↦ ?_⟩
  have hqδ : 2 * (spontMag (Fin d) β ^ 2 / 4) < spontMag (Fin d) β ^ 2 := by
    linarith [pow_pos hm 2]
  have hq : (spontMag (Fin d) β ^ 2 - 2 * (spontMag (Fin d) β ^ 2 / 4)) ^ 2 / 8 =
      spontMag (Fin d) β ^ 4 / 32 := by ring
  refine ⟨fun hb ↦ ?_, fun pos r hL he ↦ ?_⟩
  · have h1 := logb_le_depth_symState hβ hρ Ls hb e hqδ hδ
    rwa [mul_div_assoc, hq, ← mul_div_assoc, Fintype.card_fin] at h1
  · have h1 := side_le_depth_symState hβ hρ hL he hqδ hδ
    rwa [hq, Fintype.card_fin] at h1

/-! ## The finite-volume mixture -/

/-- The mean of the finite-volume Ising laws in the cube of side `2 n + 1` with plus spins outside
and with minus spins outside. -/
def boxSymState (ι : Type*) [Fintype ι] [DecidableEq ι] (β : ℝ) (n : ℕ) : Measure (Config ι) :=
  (2⁻¹ : NNReal) • IsingOrder.boxLaw β (cube ι n) (fun _ ↦ true) +
    (2⁻¹ : NNReal) • IsingOrder.boxLaw β (cube ι n) fun _ ↦ false

private theorem half_add_half : (2⁻¹ : NNReal) + 2⁻¹ = 1 := by
  rw [← two_mul, mul_inv_cancel₀ two_ne_zero]

instance isProbabilityMeasure_boxSymState (β : ℝ) (n : ℕ) :
    IsProbabilityMeasure (boxSymState ι β n) := by
  constructor
  rw [boxSymState, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, measure_univ,
    measure_univ, ← add_smul, half_add_half, one_smul]

private theorem boxLaw_map_not (β : ℝ) (Λ : Finset (ι → ℤ)) (b : Bool) :
    (IsingOrder.boxLaw β Λ fun _ ↦ b).map (fun τ x ↦ !τ x) = IsingOrder.boxLaw β Λ fun _ ↦ !b := by
  have hN : Measurable fun (τ : Config ι) x ↦ !τ x :=
    Measurable.of_eval fun x ↦ (measurable_of_countable not).comp (measurable_pi_apply x)
  have : IsProbabilityMeasure ((IsingOrder.boxLaw β Λ fun _ ↦ b).map fun τ x ↦ !τ x) :=
    ⟨by rw [Measure.map_apply hN MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine IsingPlusState.ext_of_monotone fun f hc _ ↦ ?_
  rw [integral_map hN.aemeasurable hc.aestronglyMeasurable, IsingOrder.integral_boxLaw,
    IsingOrder.integral_boxLaw]
  exact (IsingOrder.mean_not β Λ f fun _ ↦ b).symm

omit [DecidableEq ι] in
private theorem integrable_of_continuous {f : Config ι → ℝ} (hf : Continuous f)
    (μ : Measure (Config ι)) [IsProbabilityMeasure μ] : Integrable f μ :=
  (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩ :
    BoundedContinuousFunction (Config ι) ℝ).integrable μ

private theorem continuous_avgSpin (n : ℕ) : Continuous (avgSpin (ι := ι) n) :=
  (continuous_finsetSum _ fun x _ ↦ IsingOrder.continuous_spin x).div_const _

/-- If the mean spin at every site is at least `c ≥ 0` in `ν`, and `s = ±1`, the mean square of the
average spin is at least `c²`. -/
private theorem sq_le_integral_avgSpin_sq (ν : Measure (Config ι)) [IsProbabilityMeasure ν]
    {c s : ℝ} (hc : 0 ≤ c) (hs : s ^ 2 = 1) (n : ℕ)
    (h : ∀ x, c ≤ s * ∫ τ, ClassicalIsing.spin (τ x) ∂ν) : c ^ 2 ≤ ∫ τ, avgSpin n τ ^ 2 ∂ν := by
  have hN : (0 : ℝ) < (cube ι n).card := by
    rw [card_cube]
    positivity
  have hi := integrable_of_continuous (continuous_avgSpin (ι := ι) n) ν
  have h1 : c ≤ s * ∫ τ, avgSpin n τ ∂ν := by
    unfold IsingPlusState.avgSpin
    rw [integral_div, integral_finsetSum _ fun x _ ↦
      integrable_of_continuous (IsingOrder.continuous_spin x) ν, mul_div_assoc', le_div_iff₀ hN,
      Finset.mul_sum, mul_comm, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun x _ ↦ h x
  have hc2 : Continuous fun τ : Config ι ↦ avgSpin n τ ^ 2 := (continuous_avgSpin n).pow 2
  have h2 : ∫ τ, (2 * c * s * avgSpin n τ - c ^ 2) ∂ν ≤ ∫ τ, avgSpin n τ ^ 2 ∂ν :=
    integral_mono ((hi.const_mul (2 * c * s)).sub (integrable_const (c ^ 2)))
      (integrable_of_continuous hc2 ν) fun τ ↦
        show 2 * c * s * avgSpin n τ - c ^ 2 ≤ avgSpin n τ ^ 2 by
          nlinarith [sq_nonneg (s * avgSpin n τ - c)]
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 hc
  linarith

/-- For `β ≥ 0` the finite-volume mixture has symmetric order `m²` in its cube. -/
theorem symmetricOrder_boxSymState {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    SymmetricOrder (boxSymState ι β n) n (spontMag ι β ^ 2) := by
  have hm := IsingCritical.spontMag_nonneg (ι := ι) hβ
  have hplus (x : ι → ℤ) : spontMag ι β ≤ IsingCritical.boxMag β (cube ι n) x := by
    have ha : Antitone fun k ↦ IsingCritical.boxMag β (cube ι k) x := fun j k h ↦ by
      have h' : (j : ℤ) ≤ k := Int.ofNat_le.2 h
      exact IsingCritical.boxMag_anti hβ
        (Finset.Icc_subset_Icc (fun _ ↦ neg_le_neg h') fun _ ↦ h') x
    exact ha.le_of_tendsto (IsingCritical.tendsto_boxMag hβ x) n
  have h1 := sq_le_integral_avgSpin_sq (IsingOrder.boxLaw β (cube ι n) fun _ ↦ true) hm
    (one_pow 2) n fun x ↦ (hplus x).trans_eq (one_mul _).symm
  have h2 := sq_le_integral_avgSpin_sq (IsingOrder.boxLaw β (cube ι n) fun _ ↦ false) hm
    (neg_one_sq (R := ℝ)) n fun x ↦ (hplus x).trans_eq (by
      have h3 := IsingOrder.magnetisation_minus β (cube ι n) x
      rw [IsingOrder.isingSpec_condDist, IsingOrder.isingSpec_condDist] at h3
      rw [h3, neg_one_mul, neg_neg]
      rfl)
  have hN : Measurable fun (τ : Config ι) x ↦ !τ x :=
    Measurable.of_eval fun x ↦ (measurable_of_countable not).comp (measurable_pi_apply x)
  refine ⟨?_, ?_⟩
  · rw [boxSymState, Measure.map_add _ _ hN, Measure.map_smul _ hN.aemeasurable,
      Measure.map_smul _ hN.aemeasurable, boxLaw_map_not, boxLaw_map_not, add_comm]
    rfl
  · have hc : Continuous fun τ : Config ι ↦ avgSpin n τ ^ 2 := (continuous_avgSpin n).pow 2
    rw [boxSymState, integral_add_measure
      ((integrable_of_continuous hc _).smul_measure_nnreal)
      ((integrable_of_continuous hc _).smul_measure_nnreal),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    simp only [NNReal.smul_def, NNReal.coe_inv, NNReal.coe_ofNat, smul_eq_mul]
    linarith

/-- **The finite-volume mixture.** Let `β ≥ 0` and let `m` be the spontaneous magnetisation. The two
depth bounds for the symmetric Ising state also hold for the mean of the finite-volume laws in the
cube with plus and with minus spins outside. -/
theorem depth_boxSymState {β : ℝ} (hβ : 0 ≤ β) (hρ : ∀ v, IsDensityOperator (ρ v))
    (Ls : List (WireLayer V Bool)) (e : cube ι n ↪ V) {δ : ℝ} (hqδ : 2 * δ < spontMag ι β ^ 2)
    (hδ : traceDist (reducedState e (run Ls (tensor ρ)))
      (diagonalState (cubeLaw (boxSymState ι β n) n)) ≤ δ) :
    ((∀ L ∈ Ls, L.BlockSizeLE 2) →
      Real.logb 4 ((2 * n + 1 : ℝ) ^ Fintype.card ι * (spontMag ι β ^ 2 - 2 * δ) ^ 2 / 8) ≤
        Ls.length) ∧
      ∀ (pos : V → ι → ℤ) (r : ℕ), (∀ L ∈ Ls, IsLocalLayer pos r L) → (∀ x, pos (e x) = x) →
        (2 * n + 1 : ℝ) ^ Fintype.card ι * (spontMag ι β ^ 2 - 2 * δ) ^ 2 ≤
          8 * (4 * r * Ls.length + 1) ^ Fintype.card ι :=
  ⟨fun hb ↦ (symmetricOrder_boxSymState hβ n).logb_le_depth hρ Ls hb e hqδ hδ,
    fun _ _ hL he ↦ (symmetricOrder_boxSymState hβ n).cube_mul_sq_le_of_local hρ hL he hqδ hδ⟩

/-! ## Where the obstruction disappears -/

/-- **Below the critical value.** For `d ≥ 2` and `0 ≤ β` below the critical value, the mean
square magnetization of the symmetric Ising state in a cube tends to zero. So for each fixed `q >
0` the hypothesis `SymmetricOrder` fails for large cubes. No upper bound on the depth is claimed
here; for `d tanh (2 β) < 1` see `HeatBathCircuit.exists_circuit_symState`. -/
theorem tendsto_mean_sq_cubeLaw_zero [Nontrivial ι] {β : ℝ} (hβ : 0 ≤ β)
    (h : β < criticalBeta ι) :
    Filter.Tendsto (fun n ↦ mean (cubeLaw (symState ι β) n) fun ξ ↦ magnetization ξ ^ 2)
      Filter.atTop (nhds 0) := by
  simp only [mean_sq_cubeLaw]
  exact IsingPlusState.tendsto_integral_avgSpin_sq_zero hβ h (μ := ⟨symState ι β, inferInstance⟩)
    (IsingPlusState.isGibbsMeasure_symState hβ)

/-- **Dimension one.** For `d = 1` and every `β ≥ 0` the mean square magnetization of the symmetric
Ising state in an interval tends to zero. -/
theorem tendsto_mean_sq_cubeLaw_dim_one {β : ℝ} (hβ : 0 ≤ β) :
    Filter.Tendsto (fun n ↦ mean (cubeLaw (symState (Fin 1) β) n) fun ξ ↦ magnetization ξ ^ 2)
      Filter.atTop (nhds 0) := by
  simp only [mean_sq_cubeLaw]
  have h := IsingPlusState.tendsto_integral_avgSpin_sq (ι := Fin 1) hβ
  rwa [IsingCritical.spontMag_dim_one hβ, zero_pow two_ne_zero] at h

end Ising

end SKEFTHawking.QuantumNetwork.IsingCircuitDepth
