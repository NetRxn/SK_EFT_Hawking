import SKEFTHawking.QuantumNetwork.PauliChain
import SKEFTHawking.QuantumNetwork.PauliSpread

/-!
# Chains of Pauli channels as sums of independent steps

`PauliChain.lean` computes the diamond distance of a chain of Pauli channels to the identity from
the iterated convolution of the laws on Pauli strings. `PauliSpread.lean` bounds the error of a sum
of independent steps on a finite commutative group. This file identifies the two and transfers the
bounds. The distance is half the diamond norm of the difference, and `ε_j` is the distance of step
`j` to the identity.

* `pauliStringBits` : Pauli strings up to phases as vectors of pairs of bits; the product of strings
  becomes addition (`pauliStringBits_add`), convolution becomes `lawConv`
  (`pauliBitLaw_pauliConv`), and the law of a chain becomes `sumLaw` (`pauliBitLaw_pauliChainLaw`).
* `le_diamondDistGen_pauliChain_of_countP_le_two` : the lower bound `(1 - ∏ (1 - 2 ε_j)) / 2` when
  at most two steps have `ε_j > 1/2`; `le_diamondDistGen_noisyCircuit_of_countP_le_two` : the same
  for a Clifford circuit with Pauli noise after every gate, against the ideal circuit.
* `diamondDistGen_singleQubitXZ_chain` : `X` and `Z` errors on each of `N` qubits, `2 N` steps of
  any strengths in `[0, 1]`, attain the upper bound `1 - ∏ (1 - ε_j)`.
* `length_le_of_diamondDistGen_pauliChain_eq`, `length_le_of_diamondDistGen_noisyCircuit_eq` : a
  chain or circuit with all `0 < ε_j < 1` that attains the upper bound has at most `2 N` steps.
* `diamondDistGen_pauliChain_eq_iff` : if every step has `ε_j < 1`, the upper bound is attained
  exactly when no nonempty choice of nonidentity strings of positive weight from distinct steps
  multiplies to a phase times the identity.

Scope. The noise of different steps is independent, it follows its gate, and the gates are
Clifford. The facts are elementary and no novelty is claimed.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open ShallowCircuitOrder (IsLaw)

variable {N : ℕ}

/-! ## Pauli strings as vectors of bits -/

/-- The labels of Pauli strings as vectors of pairs of bits, site by site through `pauliBits`. -/
def pauliStringBits (N : ℕ) : (Fin N → Fin 4) ≃ (Fin N → ZMod 2 × ZMod 2) :=
  Equiv.piCongrRight fun _ => pauliBits

/-- The product of two strings, up to a phase, is the sum of the bit vectors. -/
theorem pauliStringBits_add (s t : Fin N → Fin 4) :
    pauliStringBits N (pauliStringAdd s t) = pauliStringBits N s + pauliStringBits N t :=
  funext fun k => pauliBits_labelAdd (s k) (t k)

/-- The identity string is the zero vector. -/
theorem pauliStringBits_zero : pauliStringBits N (fun _ => 0) = 0 := rfl

private theorem pauliStringBits_symm_zero : (pauliStringBits N).symm 0 = fun _ => 0 :=
  (Equiv.symm_apply_eq _).mpr pauliStringBits_zero.symm

private theorem pauliStringBits_ne_zero {s : Fin N → Fin 4} (hs : s ≠ fun _ => 0) :
    pauliStringBits N s ≠ 0 := fun h =>
  hs ((pauliStringBits N).injective (h.trans pauliStringBits_zero.symm))

/-- A weight function on Pauli strings, read on bit vectors. -/
def pauliBitLaw (p : (Fin N → Fin 4) → ℝ) (u : Fin N → ZMod 2 × ZMod 2) : ℝ :=
  p ((pauliStringBits N).symm u)

/-- The weight of a string is the weight of its bit vector. -/
theorem pauliBitLaw_apply (p : (Fin N → Fin 4) → ℝ) (s : Fin N → Fin 4) :
    pauliBitLaw p (pauliStringBits N s) = p s := by
  rw [pauliBitLaw, Equiv.symm_apply_apply]

/-- A law on strings is a law on bit vectors. -/
theorem IsPauliLaw.isLaw_pauliBitLaw {p : (Fin N → Fin 4) → ℝ} (hp : IsPauliLaw p) :
    IsLaw (pauliBitLaw p) :=
  ⟨fun _ => hp.nonneg _, ((pauliStringBits N).symm.sum_comp p).trans hp.sum_eq_one⟩

/-- The two notions of error agree. -/
theorem lawError_pauliBitLaw (p : (Fin N → Fin 4) → ℝ) :
    lawError (pauliBitLaw p) = pauliError p := by
  rw [lawError, pauliBitLaw, pauliStringBits_symm_zero, pauliError]

/-- The convolution of laws on strings is the convolution on the group of bit vectors. -/
theorem pauliBitLaw_pauliConv (p q : (Fin N → Fin 4) → ℝ) :
    pauliBitLaw (pauliConv p q) = lawConv (pauliBitLaw p) (pauliBitLaw q) := by
  funext u
  obtain ⟨u, rfl⟩ := (pauliStringBits N).surjective u
  rw [pauliBitLaw_apply, lawConv_eq_sum_add, ← (pauliStringBits N).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← pauliStringBits_add, pauliBitLaw_apply, pauliBitLaw_apply]

private theorem lawConv_swap {G : Type*} [Fintype G] [AddCommGroup G] (p q : G → ℝ) :
    lawConv p q = lawConv q p := by
  funext u
  rw [lawConv, lawConv, ← (Equiv.subLeft u).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

private theorem pauliBitLaw_chain_ofFn : ∀ {n : ℕ} (p : Fin n → (Fin N → Fin 4) → ℝ),
    pauliBitLaw (pauliChainLaw (List.ofFn p)) = sumLaw fun j => pauliBitLaw (p j)
  | 0, p => by
    rw [sumLaw_zero, List.ofFn_zero]
    funext u
    obtain ⟨u, rfl⟩ := (pauliStringBits N).surjective u
    rw [pauliBitLaw_apply, pauliChainLaw, Pi.single_apply]
    refine if_congr ?_ rfl rfl
    rw [← pauliStringBits_zero, (pauliStringBits N).apply_eq_iff_eq]
  | n + 1, p => by
    rw [List.ofFn_succ, pauliChainLaw, pauliBitLaw_pauliConv, pauliBitLaw_chain_ofFn, sumLaw_succ,
      lawConv_swap]

/-- **The law of a chain of Pauli channels is the law of a sum of independent steps** on
`(ZMod 2 × ZMod 2) ^ N`, one step for each entry of the list. -/
theorem pauliBitLaw_pauliChainLaw (l : List ((Fin N → Fin 4) → ℝ)) :
    pauliBitLaw (pauliChainLaw l) = sumLaw fun j : Fin l.length => pauliBitLaw (l.get j) := by
  rw [← pauliBitLaw_chain_ofFn, List.ofFn_get]

/-- The distance of a chain to the identity is the error of the sum of the steps. -/
theorem diamondDistGen_pauliChain_eq_lawError {l : List ((Fin N → Fin 4) → ℝ)}
    (hl : ∀ p ∈ l, IsPauliLaw p) :
    diamondDistGen (chainKraus (l.map fun p => ⟨_, pauliStringKraus N p⟩)) (unitaryKraus 1)
      = lawError (sumLaw fun j : Fin l.length => pauliBitLaw (l.get j)) := by
  rw [diamondDistGen_pauliChain_eq hl, ← pauliBitLaw_pauliChainLaw, lawError_pauliBitLaw]

/-! ## The lower bound with at most two large errors -/

private theorem prod_get_eq {α : Type*} (l : List α) (f : α → ℝ) :
    ∏ j : Fin l.length, f (l.get j) = (l.map f).prod :=
  Fin.prod_univ_fun_getElem l f

private theorem card_filter_get {α : Type*} (P : α → Prop) [DecidablePred P] (l : List α) :
    (Finset.univ.filter fun j : Fin l.length => P (l.get j)).card = l.countP (P ·) := by
  rw [Finset.card_filter]
  refine (Fin.sum_univ_fun_getElem l fun a => if P a then 1 else 0).trans ?_
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : P a <;> simp [h, ih, add_comm]

private theorem le_pauliError_chain {l : List ((Fin N → Fin 4) → ℝ)}
    (hl : ∀ p ∈ l, IsPauliLaw p) (hlarge : l.countP (1 / 2 < pauliError ·) ≤ 2) :
    (1 - (l.map fun p => 1 - 2 * pauliError p).prod) / 2 ≤ pauliError (pauliChainLaw l) := by
  have h := le_lawError_sumLaw (p := fun j : Fin l.length => pauliBitLaw (l.get j))
    (fun j => (hl _ (l.get_mem j)).isLaw_pauliBitLaw) (by
      simp only [lawError_pauliBitLaw]
      exact (card_filter_get (fun p => 1 / 2 < pauliError p) l).trans_le hlarge)
  simp only [lawError_pauliBitLaw] at h
  rwa [prod_get_eq l fun p => 1 - 2 * pauliError p, ← pauliBitLaw_pauliChainLaw,
    lawError_pauliBitLaw] at h

/-- **Lower bound for a chain of Pauli channels with at most two large errors:** if at most two
steps have `ε_j > 1/2`, at any positions, the distance to the identity is at least
`(1 - ∏ (1 - 2 ε_j)) / 2`. This contains `le_diamondDistGen_pauliChain`, where no step is large.
Three large steps can violate it (`pauliChain_lower_fails_of_large_error`). -/
theorem le_diamondDistGen_pauliChain_of_countP_le_two {l : List ((Fin N → Fin 4) → ℝ)}
    (hl : ∀ p ∈ l, IsPauliLaw p) (hlarge : l.countP (1 / 2 < pauliError ·) ≤ 2) :
    (1 - (l.map fun p => 1 - 2 * pauliError p).prod) / 2
      ≤ diamondDistGen (chainKraus (l.map fun p => ⟨_, pauliStringKraus N p⟩))
          (unitaryKraus 1) := by
  rw [diamondDistGen_pauliChain_eq hl]
  exact le_pauliError_chain hl hlarge

/-- **The noise of a Clifford circuit as a chain of Pauli channels:** the circuit is the ideal
unitary followed by a chain of Pauli channels with the same errors, step by step. The chain is
written as the single channel with the law `pauliChainLaw l'`, see `krausMap_pauliChain`. -/
theorem exists_pauliChain_noisyCircuit {l : List (NoisyPauliGate N)}
    (hU : ∀ g ∈ l, IsClifford g.1) (hp : ∀ g ∈ l, IsPauliLaw g.2) :
    ∃ l' : List ((Fin N → Fin 4) → ℝ), (∀ p ∈ l', IsPauliLaw p) ∧
      l'.map pauliError = l.map (fun g => pauliError g.2) ∧
      ∀ ρ, krausMap (chainKraus (l.map noisyGateStep)) ρ
        = krausMap (pauliStringKraus N (pauliChainLaw l'))
            (idealUnitary l * ρ * (idealUnitary l)ᴴ) := by
  induction l with
  | nil =>
    refine ⟨[], by simp, rfl, fun ρ => ?_⟩
    rw [List.map_nil, krausMap_chainKraus_nil]
    refine Eq.trans ?_ (krausMap_pauliStringKraus_point _).symm
    simp [idealUnitary]
  | cons g l ih =>
    have hU' : ∀ q ∈ l, IsClifford q.1 := fun q hq => hU q (List.mem_cons_of_mem _ hq)
    have hg := hp g List.mem_cons_self
    obtain ⟨l', hl', herr, hmap⟩ := ih hU' fun q hq => hp q (List.mem_cons_of_mem _ hq)
    obtain ⟨π, h0, hπ⟩ := (isClifford_idealUnitary hU').exists_perm_krausMap
    have hq := hg.comp_perm π.symm
    have he : pauliError (fun s => g.2 (π.symm s)) = pauliError g.2 := by
      change 1 - g.2 (π.symm fun _ => 0) = 1 - g.2 fun _ => 0
      rw [(Equiv.symm_apply_eq π).mpr h0.symm]
    refine ⟨(fun s => g.2 (π.symm s)) :: l', ?_, ?_, fun ρ => ?_⟩
    · intro p hp'
      rcases List.mem_cons.mp hp' with rfl | h
      · exact hq
      · exact hl' p h
    · rw [List.map_cons, List.map_cons, he, herr]
    · rw [List.map_cons, krausMap_chainKraus_cons, hmap, noisyGateStep, krausMap_composeKraus,
        krausMap_unitaryKraus, hπ _ hg.nonneg, pauliChainLaw,
        krausMap_pauliStringKraus_comp (isPauliLaw_pauliChainLaw hl').nonneg hq.nonneg,
        idealUnitary, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

private theorem diamondDistGen_noisyCircuit_eq {l : List (NoisyPauliGate N)}
    (hU : ∀ g ∈ l, IsClifford g.1) (hp : ∀ g ∈ l, IsPauliLaw g.2) :
    ∃ l' : List ((Fin N → Fin 4) → ℝ), (∀ p ∈ l', IsPauliLaw p) ∧
      l'.map pauliError = l.map (fun g => pauliError g.2) ∧
      diamondDistGen (chainKraus (l.map noisyGateStep)) (unitaryKraus (idealUnitary l))
        = pauliError (pauliChainLaw l') := by
  obtain ⟨l', hl', herr, hmap⟩ := exists_pauliChain_noisyCircuit hU hp
  exact ⟨l', hl', herr, diamondDistGen_eq_pauliError_of_map (isClifford_idealUnitary hU).unitary
    (isPauliLaw_pauliChainLaw hl') hmap⟩

private theorem map_eq_of_errors {l : List (NoisyPauliGate N)} {l' : List ((Fin N → Fin 4) → ℝ)}
    (h : l'.map pauliError = l.map fun g => pauliError g.2) {β : Type*} (f : ℝ → β) :
    (l'.map fun p => f (pauliError p)) = l.map fun g => f (pauliError g.2) := by
  simpa only [List.map_map, Function.comp_def] using congrArg (List.map f) h

/-- **Lower bound for a noisy Clifford circuit with at most two large errors:** if at most two noise
steps have `ε_j > 1/2`, the circuit is at distance at least `(1 - ∏ (1 - 2 ε_j)) / 2` from the
ideal unitary. This contains `le_diamondDistGen_noisyCircuit`, where no step is large. -/
theorem le_diamondDistGen_noisyCircuit_of_countP_le_two {l : List (NoisyPauliGate N)}
    (hU : ∀ g ∈ l, IsClifford g.1) (hp : ∀ g ∈ l, IsPauliLaw g.2)
    (hlarge : l.countP (1 / 2 < pauliError ·.2) ≤ 2) :
    (1 - (l.map fun g => 1 - 2 * pauliError g.2).prod) / 2
      ≤ diamondDistGen (chainKraus (l.map noisyGateStep)) (unitaryKraus (idealUnitary l)) := by
  obtain ⟨l', hl', herr, hd⟩ := diamondDistGen_noisyCircuit_eq hU hp
  rw [hd, ← map_eq_of_errors herr fun x => 1 - 2 * x]
  refine le_pauliError_chain hl' (le_of_eq_of_le ?_ hlarge)
  have h := congrArg (List.countP fun x : ℝ => decide (1 / 2 < x)) herr
  rwa [List.countP_map, List.countP_map] at h

/-! ## Attaining the upper bound -/

/-- Single-qubit `X` and `Z` strings on `N` qubits, numbered by `Fin (2 * N)`: the number
`j + N * a` with `j < N` is `X` on qubit `j` for `a = 0` and `Z` on qubit `j` for `a = 1`. -/
def singleQubitXZ (N : ℕ) (k : Fin (2 * N)) : Fin N → Fin 4 :=
  Function.update (fun _ => 0) (finProdFinEquiv.symm k).2
    (if (finProdFinEquiv.symm k).1 = 0 then 1 else 3)

/-- The strings `singleQubitXZ N k` are not the identity. -/
theorem singleQubitXZ_ne_zero (k : Fin (2 * N)) : singleQubitXZ N k ≠ fun _ => 0 := by
  intro h
  have h' := congrFun h (finProdFinEquiv.symm k).2
  rw [singleQubitXZ, Function.update_self] at h'
  split_ifs at h' <;> exact absurd h' (by decide)

/-- The `2 N` single-qubit `X` and `Z` strings are linearly independent over `ZMod 2`: no nonempty
product of distinct ones is the identity up to a phase. -/
theorem linearIndependent_singleQubitXZ (N : ℕ) :
    LinearIndependent (ZMod 2) fun k => pauliStringBits N (singleQubitXZ N k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  obtain ⟨⟨a, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two] at hc
  have hval : ∀ (b : Fin 2) (i : Fin N),
      pauliStringBits N (singleQubitXZ N (finProdFinEquiv (b, i))) j
        = if i = j then (if b = 0 then (1, 0) else (0, 1)) else 0 := by
    intro b i
    change pauliBits (singleQubitXZ N (finProdFinEquiv (b, i)) j) = _
    rw [singleQubitXZ, Equiv.symm_apply_apply]
    by_cases h : i = j
    · subst h
      rw [Function.update_self, ite_eq_left rfl]
      exact (by decide : ∀ b : Fin 2,
        pauliBits (if b = 0 then 1 else 3) = if b = 0 then (1, 0) else (0, 1)) b
    · rw [Function.update_of_ne (Ne.symm h), ite_eq_right h]
      rfl
  have h := congrFun hc j
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, hval, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  fin_cases a
  · simpa using h1
  · simpa using h2

/-- **`2 N` steps attain the upper bound:** `X` with probability `e_k` on each qubit, then `Z` with
probability `e_k` on each qubit, are together at distance exactly `1 - ∏ (1 - e_k)` from the
identity, for all strengths in `[0, 1]`. -/
theorem diamondDistGen_singleQubitXZ_chain {e : Fin (2 * N) → ℝ} (he0 : ∀ k, 0 ≤ e k)
    (he1 : ∀ k, e k ≤ 1) :
    diamondDistGen (chainKraus ((List.ofFn fun k => pauliTwoPoint (singleQubitXZ N k) (e k)).map
        fun p => ⟨_, pauliStringKraus N p⟩)) (unitaryKraus 1) = 1 - ∏ k, (1 - e k) := by
  have hlaw : ∀ k, IsPauliLaw (pauliTwoPoint (singleQubitXZ N k) (e k)) := fun k =>
    isPauliLaw_pauliTwoPoint (singleQubitXZ_ne_zero k) (he0 k) (he1 k)
  rw [diamondDistGen_pauliChain_eq (by
      intro p hp
      obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).mp hp
      exact hlaw k),
    ← lawError_pauliBitLaw, pauliBitLaw_chain_ofFn,
    lawError_sumLaw_eq_of_linearIndependent (fun k => (hlaw k).isLaw_pauliBitLaw.nonneg)
      (fun k u hu hu' => ?_) (linearIndependent_singleQubitXZ N)]
  · simp only [lawError_pauliBitLaw, pauliError_pauliTwoPoint]
  · obtain ⟨u, rfl⟩ := (pauliStringBits N).surjective u
    have h0 : u ≠ fun _ => 0 := fun h => hu (by rw [h, pauliStringBits_zero])
    have h1 : u ≠ singleQubitXZ N k := fun h => hu' (by rw [h])
    rw [pauliBitLaw_apply, pauliTwoPoint, ite_eq_right h0, ite_eq_right h1]

private theorem finrank_bits : Module.finrank (ZMod 2) (Fin N → ZMod 2 × ZMod 2) = 2 * N := by
  rw [Module.finrank_pi_fintype]
  simp [mul_comm]

private theorem length_le_of_pauliError_eq {l : List ((Fin N → Fin 4) → ℝ)}
    (hl : ∀ p ∈ l, IsPauliLaw p) (hε : ∀ p ∈ l, 0 < pauliError p ∧ pauliError p < 1)
    (heq : pauliError (pauliChainLaw l) = 1 - (l.map fun p => 1 - pauliError p).prod) :
    l.length ≤ 2 * N := by
  have h := card_le_finrank_of_lawError_sumLaw_eq
    (p := fun j : Fin l.length => pauliBitLaw (l.get j))
    (fun j => (hl _ (l.get_mem j)).isLaw_pauliBitLaw)
    (fun j => by rw [lawError_pauliBitLaw]; exact hε _ (l.get_mem j)) (by
      simp only [lawError_pauliBitLaw]
      rw [prod_get_eq l fun p => 1 - pauliError p, ← pauliBitLaw_pauliChainLaw,
        lawError_pauliBitLaw, heq])
  rwa [Fintype.card_fin, finrank_bits] at h

/-- **At most `2 N` steps:** if a chain of Pauli channels on `N` qubits with all `0 < ε_j < 1`
attains the upper bound `1 - ∏ (1 - ε_j)` of `diamondDistGen_pauliChain_le`, it has at most `2 N`
steps. By `diamondDistGen_singleQubitXZ_chain`, with strengths in `(0, 1)`, the number `2 N` is
reached. -/
theorem length_le_of_diamondDistGen_pauliChain_eq {l : List ((Fin N → Fin 4) → ℝ)}
    (hl : ∀ p ∈ l, IsPauliLaw p) (hε : ∀ p ∈ l, 0 < pauliError p ∧ pauliError p < 1)
    (heq : diamondDistGen (chainKraus (l.map fun p => ⟨_, pauliStringKraus N p⟩)) (unitaryKraus 1)
      = 1 - (l.map fun p => 1 - pauliError p).prod) : l.length ≤ 2 * N :=
  length_le_of_pauliError_eq hl hε ((diamondDistGen_pauliChain_eq hl).symm.trans heq)

/-- **At most `2 N` noisy gates:** if a Clifford circuit on `N` qubits with Pauli noise of errors
`0 < ε_j < 1` after every gate attains the upper bound `1 - ∏ (1 - ε_j)` of
`diamondDistGen_noisyCircuit_le`, it has at most `2 N` gates. -/
theorem length_le_of_diamondDistGen_noisyCircuit_eq {l : List (NoisyPauliGate N)}
    (hU : ∀ g ∈ l, IsClifford g.1) (hp : ∀ g ∈ l, IsPauliLaw g.2)
    (hε : ∀ g ∈ l, 0 < pauliError g.2 ∧ pauliError g.2 < 1)
    (heq : diamondDistGen (chainKraus (l.map noisyGateStep)) (unitaryKraus (idealUnitary l))
      = 1 - (l.map fun g => 1 - pauliError g.2).prod) : l.length ≤ 2 * N := by
  obtain ⟨l', hl', herr, hd⟩ := diamondDistGen_noisyCircuit_eq hU hp
  have hlen : l'.length = l.length := by simpa using congrArg List.length herr
  rw [← hlen]
  refine length_le_of_pauliError_eq hl' (fun p hp' => ?_) ?_
  · have hmem : pauliError p ∈ l.map fun g => pauliError g.2 :=
      herr ▸ List.mem_map_of_mem hp'
    obtain ⟨g, hg, h⟩ := List.mem_map.mp hmem
    rw [← h]
    exact hε g hg
  · rw [← hd, heq, map_eq_of_errors herr fun x => 1 - x]

/-! ## The exact criterion -/

/-- A Pauli string is a phase times the identity exactly when all its labels are zero. -/
theorem pauliString_eq_smul_one_iff (s : Fin N → Fin 4) :
    (∃ c : ℂ, ‖c‖ = 1 ∧ pauliString s = c • 1) ↔ s = fun _ => 0 := by
  constructor
  · rintro ⟨c, -, h⟩
    by_contra hne
    have hdim : ((2 ^ N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by norm_num) N).ne'
    have h1 := pauliString_trace_orthonormal (N := N) s s
    have h2 := pauliString_trace_orthonormal (N := N) s fun _ => 0
    rw [ite_eq_left rfl] at h1
    nth_rewrite 2 [h] at h1
    rw [ite_eq_right hne, pauliString_zeroLabel] at h2
    rw [Matrix.mul_smul, Matrix.trace_smul, h2, smul_zero] at h1
    exact hdim h1.symm
  · rintro rfl
    exact ⟨1, norm_one, by rw [one_smul, pauliString_zeroLabel]⟩

/-- A product of Pauli strings is a phase times the string of the sum of the bit vectors. -/
theorem pauliString_list_prod (L : List (Fin N → Fin 4)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (L.map pauliString).prod
      = c • pauliString ((pauliStringBits N).symm (L.map (pauliStringBits N)).sum) := by
  induction L with
  | nil =>
    refine ⟨1, norm_one, ?_⟩
    rw [List.map_nil, List.map_nil, List.prod_nil, List.sum_nil, pauliStringBits_symm_zero,
      pauliString_zeroLabel, one_smul]
  | cons s L ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c * ∏ k, pauliPhase (s k) ((pauliStringBits N).symm
      (L.map (pauliStringBits N)).sum k), by rw [norm_mul, hc, norm_prod_pauliPhase, one_mul], ?_⟩
    have hadd : pauliStringAdd s ((pauliStringBits N).symm (L.map (pauliStringBits N)).sum)
        = (pauliStringBits N).symm ((s :: L).map (pauliStringBits N)).sum := by
      rw [Equiv.eq_symm_apply, pauliStringBits_add, Equiv.apply_symm_apply, List.map_cons,
        List.sum_cons]
    rw [List.map_cons, List.prod_cons, h, Matrix.mul_smul, pauliString_mul, smul_smul, hadd]

private theorem prod_sort_eq_phase_iff {n : ℕ} (S : Finset (Fin n)) (g : Fin n → Fin N → Fin 4) :
    (∃ c : ℂ, ‖c‖ = 1 ∧ ((S.sort (· ≤ ·)).map fun j => pauliString (g j)).prod = c • 1)
      ↔ ∑ j ∈ S, pauliStringBits N (g j) = 0 := by
  obtain ⟨d, hd, h⟩ := pauliString_list_prod ((S.sort (· ≤ ·)).map g)
  have hd0 : d ≠ 0 := fun h0 => by simp [h0] at hd
  have hsum : (((S.sort (· ≤ ·)).map g).map (pauliStringBits N)).sum
      = ∑ j ∈ S, pauliStringBits N (g j) := by
    rw [List.map_map, ← List.sum_toFinset _ (S.sort_nodup _), Finset.sort_toFinset]
    rfl
  rw [hsum, List.map_map] at h
  have h' : ((S.sort (· ≤ ·)).map fun j => pauliString (g j)).prod = _ := h
  rw [h']
  constructor
  · rintro ⟨c, hc, h1⟩
    have hz := (pauliString_eq_smul_one_iff _).mp ⟨d⁻¹ * c, by
      rw [norm_mul, norm_inv, hd, hc, inv_one, one_mul], by
      rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hd0, one_smul]⟩
    exact ((Equiv.symm_apply_eq _).mp hz).trans pauliStringBits_zero
  · intro hz
    exact ⟨d, hd, by rw [hz, pauliStringBits_symm_zero, pauliString_zeroLabel]⟩

/-- **When a chain of Pauli channels attains the upper bound.** If every step leaves the state
unchanged with positive probability, the distance to the identity equals `1 - ∏ (1 - ε_j)` exactly
when no nonempty set `S` of steps and choice of nonidentity strings `g j` of positive weight for
`j ∈ S` has a product equal to a phase times the identity. The product is taken with the first step
leftmost; another order changes only the phase. -/
theorem diamondDistGen_pauliChain_eq_iff {l : List ((Fin N → Fin 4) → ℝ)}
    (hl : ∀ p ∈ l, IsPauliLaw p) (h0 : ∀ p ∈ l, 0 < p fun _ => 0) :
    diamondDistGen (chainKraus (l.map fun p => ⟨_, pauliStringKraus N p⟩)) (unitaryKraus 1)
        = 1 - (l.map fun p => 1 - pauliError p).prod
      ↔ ∀ (S : Finset (Fin l.length)) (g : Fin l.length → Fin N → Fin 4), S.Nonempty →
          (∀ j ∈ S, g j ≠ (fun _ => 0) ∧ 0 < l.get j (g j)) →
          ¬∃ c : ℂ, ‖c‖ = 1 ∧
            ((S.sort (· ≤ ·)).map fun j => pauliString (g j)).prod = c • 1 := by
  have hiff := lawError_sumLaw_eq_iff (p := fun j : Fin l.length => pauliBitLaw (l.get j))
    (fun j => (hl _ (l.get_mem j)).isLaw_pauliBitLaw.nonneg) fun j => by
      rw [← pauliStringBits_zero, pauliBitLaw_apply]
      exact h0 _ (l.get_mem j)
  simp only [lawError_pauliBitLaw] at hiff
  rw [prod_get_eq l fun p => 1 - pauliError p] at hiff
  rw [diamondDistGen_pauliChain_eq_lawError hl, hiff]
  simp only [prod_sort_eq_phase_iff]
  constructor
  · intro h S g hS hg
    refine h S (fun j => pauliStringBits N (g j)) hS fun j hj => ?_
    rw [pauliBitLaw_apply]
    exact ⟨pauliStringBits_ne_zero (hg j hj).1, (hg j hj).2⟩
  · intro h S g hS hg
    have h' := h S (fun j => (pauliStringBits N).symm (g j)) hS fun j hj =>
      ⟨fun hz => (hg j hj).1 (((Equiv.symm_apply_eq _).mp hz).trans pauliStringBits_zero),
        (hg j hj).2⟩
    simpa only [Equiv.apply_symm_apply] using h'

end SKEFTHawking.QuantumNetwork
