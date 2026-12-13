import SKEFTHawking.PinPlusGaussConnection
import SKEFTHawking.SymTFT.RP4

/-!
# Descent of the spherical spin connection

Work on the polynomial tower in the restricted ambient spinor model. Both signs act
on the same projected curves, carrying the base point and the velocity to their
negatives. The quotient fibres below are set-theoretic. We make no assertion about
an intrinsic Pin bundle, smooth local trivializations or an analytic domain.
-/

namespace SKEFTHawking.PinPlusSymbol
open PinPlusSpectralRealization PinPlusSpinorRestriction PinPlusSpinorTower
open PinPlusAngularOperator SymTFT
noncomputable section

theorem deck_tangent (p : UnitSphere) (w : R5) :
    tangent (antipode p) (-w) = -tangent p w := by
  simp [tangent, antipode, dot]
  abel

theorem deck_curve (p : UnitSphere) (w : R5) (t : ℝ) :
    curve (antipode p) (-w) t = antipode (curve p w t) := by
  apply Subtype.ext
  simp only [curve, path, deck_tangent]
  ext <;> simp [antipode, denom, dot] <;> ring

/-- The signed pullback transports the derivative along the actual projected path. -/
theorem deck_diff (c : ℂ) (f : tower) (p : UnitSphere) (w : R5) :
    diff ((c • deckOp) f).val p w = c • diff f.val (antipode p) (-w) := by
  obtain ⟨j, hj⟩ := tower_rep f.property (antipode p)
  have hd := hj.2 (-w)
  rw [diff, diff, hd.deriv]
  change deriv (fun t ↦ c • f.val (antipode (curve p w t))) 0 = _
  simp_rw [← deck_curve]
  exact (hd.const_smul c).deriv

/-- Covariance of the connection before taking the Clifford contraction. -/
theorem deck_covariant (c : ℂ) (f : tower) (p : UnitSphere) (w : R5) :
    covariant ((c • deckOp) f).val p w = c • covariant f.val (antipode p) (-w) := by
  rw [covariant, covariant, deck_diff, deck_symbol, smul_add]
  change _ + (1/2 : ℂ) • symbol p w (c • f.val (antipode p)) = _
  rw [symbol, map_smul, map_smul, smul_comm, symbol]

namespace Deck

/-- Coordinates relating the Euclidean sphere used to define RP⁴ to the tower sphere. -/
def splitSphere : S4 ≃ UnitSphere where
  toFun p := ⟨(p.val 0, fun i ↦ p.val i.succ), by
    have hn : ‖p.val‖ = 1 := by simp
    have h := EuclideanSpace.norm_sq_eq p.val
    rw [hn, Fin.sum_univ_succ] at h
    simpa [Real.norm_eq_abs] using h.symm⟩
  invFun q := ⟨WithLp.toLp 2 (Fin.cons q.val.1 q.val.2), by
    rw [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simpa [Real.norm_eq_abs] using q.property⟩
  left_inv p := by
    apply Subtype.ext
    ext i
    cases i using Fin.cases <;> simp
  right_inv q := by
    ext <;> simp

theorem split_neg (p : S4) : splitSphere (-p) = antipode (splitSphere p) := by
  ext <;> simp [splitSphere, antipode]

theorem free (p : S4) : p ≠ -p := by
  intro h
  have hv : p.val = -p.val := congrArg Subtype.val h
  have hz : p.val = 0 := by
    ext i
    have hi : p.val i = -(p.val i) := congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z i) hv
    change p.val i = 0
    linarith
  simpa [Metric.mem_sphere, hz] using p.property

abbrev Sign := PinPlusSpectralResponse.Lift

def action (l : Sign) : Module.End ℂ Spinor := -(l.firstSign : ℂ) • 1

theorem action_twice (l : Sign) : Function.Involutive (action l) :=
  (both_signs l).2.1 ⟨(1,0), by simp⟩

/-- The invariant fields from the spectral calculation, restricted to the tower. -/
abbrev Signed (l : Sign) := {f : tower // f.val ∈ invariantFields (fun _ ↦ action l)}

variable {l : Sign}

theorem fixed (f : Signed l) :
    (-(l.firstSign : ℂ) • deckOp) f.val = f.val := by
  apply Subtype.ext
  funext p
  exact f.property p

theorem nabla_signed (f : Signed l) (p : UnitSphere) (w : R5) :
    covariant f.val.val (antipode p) (-w) = action l (covariant f.val.val p w) := by
  have h := deck_covariant (-(l.firstSign : ℂ)) f.val p w
  rw [fixed f] at h
  exact (action_twice l).eq_iff.mp h.symm

/-- Any orthonormal tangent frame evaluates the contracted connection. -/
theorem frame_value (f : tower) (p : UnitSphere) (u : Fin 4 → R5)
    (ht : ∀ i, dot p.val (u i) = 0)
    (ho : ∀ i j, dot (u i) (u j) = if i = j then 1 else 0) :
    contracted f.val p = ∑ i, symbol p (u i) (covariant f.val p (u i)) := by
  obtain ⟨j, hj⟩ := tower_rep f.property p
  exact (contracted_eq hj).trans (orthonormal_contraction hj u ht ho).symm

/-- Transport an orthonormal tangent frame to derive contraction equivariance directly. -/
theorem contraction_signed (f : Signed l) (p : UnitSphere) :
    contracted f.val.val (antipode p) = action l (contracted f.val.val p) := by
  obtain ⟨u, ht, ho⟩ := frame_exists p
  have ht' (i) : dot (antipode p).val (-u i) = 0 := by
    simpa [antipode, dot] using ht i
  have ho' (i j) : dot (-u i) (-u j) = if i = j then 1 else 0 := by
    simpa [dot] using ho i j
  rw [frame_value f.val _ (fun i ↦ -u i) ht' ho', frame_value f.val p u ht ho, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [nabla_signed, deck_symbol]
  simp [action, symbol]

/-- Both lifts above the projective point x. -/
abbrev Sheet (x : RP4) := {p : S4 // S4.toRP4 p = x}

variable {x : RP4}

def swap (p : Sheet x) : Sheet x :=
  ⟨-p.val, (show S4.toRP4 (-p.val) = S4.toRP4 p.val from
    Quotient.sound (Or.inr rfl)).trans p.property⟩

theorem sheets (p q : Sheet x) : p = q ∨ p = swap q := by
  have h : p.val = q.val ∨ p.val = -q.val :=
    Quotient.exact (p.property.trans q.property.symm)
  exact h.imp Subtype.ext (fun h ↦ Subtype.ext h)

def orbit {α : Type} (s : α → α) (h : Function.Involutive s) : Setoid α where
  r a b := a = b ∨ a = s b
  iseqv := {
    refl := fun _ ↦ Or.inl rfl
    symm := by
      rintro a b (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr (h _).symm
    trans := by
      rintro a b c (rfl|rfl) hbc
      · exact hbc
      rcases hbc with rfl|rfl
      · exact Or.inr rfl
      · exact Or.inl (h _) }

def signedOrbit (l : Sign) (x : RP4) : Setoid (Sheet x × Spinor) :=
  orbit (fun z ↦ (swap z.1, action l z.2)) (by
    rintro ⟨p,v⟩
    exact Prod.ext (Subtype.ext (neg_neg _)) (action_twice l v))

/-- At each point of RP⁴ identify (p,v) with (-p, ±v) using the spectral lift. -/
abbrev Fibre (l : Sign) (x : RP4) := Quotient (signedOrbit l x)

def place (l : Sign) (p : Sheet x) (v : Spinor) : Fibre l x :=
  Quotient.mk _ (p,v)

theorem place_swap (p : Sheet x) (v : Spinor) :
    place l (swap p) (action l v) = place l p v :=
  Quotient.sound (Or.inr rfl)

/-- No spinor information is lost when one chooses a lift of the base point. -/
theorem place_bijective (l : Sign) (p : Sheet x) : Function.Bijective (place l p) := by
  constructor
  · intro u v he
    have h : (p,u) = (p,v) ∨ (p,u) = (swap p,action l v) := Quotient.exact he
    rcases h with h|h
    · exact congrArg Prod.snd h
    · exact (free p.val (congrArg (fun z : Sheet x × Spinor ↦ z.1.val) h)).elim
  · rintro q
    induction q using Quotient.inductionOn with
    | _ z =>
      obtain ⟨r,v⟩ := z
      rcases sheets p r with rfl|h
      · exact ⟨v,rfl⟩
      · rw [h]
        exact ⟨action l v, place_swap r v⟩

/-- A representative of a tangent vector includes its lift of the base point. -/
abbrev Direction (x : RP4) :=
  {z : Sheet x × R5 // dot (splitSphere z.1.val).val z.2 = 0}

def reverse (d : Direction x) : Direction x :=
  ⟨(swap d.val.1, -d.val.2), by
    change dot (splitSphere (-d.val.1.val)).val (-d.val.2) = 0
    rw [split_neg]
    simpa [antipode, dot] using d.property⟩

/-- The tangent model identifies (p,w) with (-p,-w). -/
abbrev Tangent (x : RP4) := Quotient (orbit (reverse (x := x)) (by
  intro d
  exact Subtype.ext (Prod.ext (Subtype.ext (neg_neg _)) (neg_neg _))))

/-- Evaluate the covariant derivative on the tangent quotient, in the signed fibre. -/
def nabla (f : Signed l) (x : RP4) : Tangent x → Fibre l x :=
  Quotient.lift (fun d : Direction x ↦
    place l d.val.1 (covariant f.val.val (splitSphere d.val.1.val) d.val.2)) (by
      rintro a b (rfl|rfl)
      · rfl
      change place l (swap b.val.1) (covariant f.val.val (splitSphere (-b.val.1.val))
        (-b.val.2)) = _
      rw [split_neg, nabla_signed, place_swap])

/-- The contracted connection preserves the signed subspace, as a consequence of
transport along the sphere paths and contraction in a transported tangent frame. -/
def dirac (f : Signed l) : Signed l :=
  ⟨operator f.val, by
    intro p
    change action l ((operator f.val).val (antipode p)) = (operator f.val).val p
    rw [← contracted_on_tower, ← contracted_on_tower, contraction_signed, action_twice l _]⟩

/-- Project to a section of the quotient fibres. -/
def sectionValue (f : Signed l) (x : RP4) : Fibre l x :=
  place l ⟨_, (S4.toRP4_surjective x).choose_spec⟩
    (f.val.val (splitSphere (S4.toRP4_surjective x).choose))

theorem section_at (f : Signed l) (p : Sheet x) :
    sectionValue f x = place l p (f.val.val (splitSphere p.val)) := by
  let q : Sheet x := ⟨_, (S4.toRP4_surjective x).choose_spec⟩
  change place l q (f.val.val (splitSphere q.val)) = _
  rcases sheets q p with h|h
  · rw [h]
  rw [h]
  change place l (swap p) (f.val.val (splitSphere (-p.val))) = _
  have hf : action l (f.val.val (antipode (splitSphere p.val))) =
      f.val.val (splitSphere p.val) := f.property _
  rw [split_neg, (action_twice l).eq_iff.mp hf, place_swap]

theorem section_injective (l : Sign) : Function.Injective (sectionValue (l := l)) := by
  intro f g h
  apply Subtype.ext
  apply Subtype.ext
  funext q
  obtain ⟨p, rfl⟩ := splitSphere.surjective q
  let r : Sheet (S4.toRP4 p) := ⟨p, rfl⟩
  have he := congrFun h (S4.toRP4 p)
  rw [section_at f r, section_at g r] at he
  exact (place_bijective l r).injective he

/-- Read a quotient value using a chosen point on the covering sphere. -/
def readAt (l : Sign) (p : Sheet x) : Fibre l x ≃ Spinor :=
  (Equiv.ofBijective _ (place_bijective l p)).symm

/-- In either lift, the descended operator is Clifford contraction of the descended
derivative in every orthonormal tangent frame. -/
theorem dirac_contraction (f : Signed l) (p : Sheet x) (u : Fin 4 → R5)
    (ht : ∀ i, dot (splitSphere p.val).val (u i) = 0)
    (ho : ∀ i j, dot (u i) (u j) = if i = j then 1 else 0) :
    sectionValue (dirac f) x = place l p
      (∑ i, symbol (splitSphere p.val) (u i) (readAt l p
        (nabla f x (Quotient.mk _ ⟨(p,u i), ht i⟩)))) := by
  rw [section_at (dirac f) p]
  change place l p ((operator f.val).val (splitSphere p.val)) = _
  rw [← contracted_on_tower, frame_value f.val _ u ht ho]
  apply congrArg (place l p)
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (symbol (splitSphere p.val) (u i))
  exact ((Equiv.ofBijective _ (place_bijective l p)).symm_apply_apply
    (covariant f.val.val (splitSphere p.val) (u i))).symm

/-- Each quotient fibre is filled already by the lowest modes. The lift selects the
sign of the eigenvalue of magnitude two. -/
theorem lowest_evaluation (l : Sign) (x : RP4) (y : Fibre l x) :
    ∃ f : Signed l, sectionValue f x = y ∧
      (dirac f).val = ((l.firstSign : ℂ) * 2) • f.val := by
  let p : Sheet x := ⟨_, (S4.toRP4_surjective x).choose_spec⟩
  obtain ⟨v, rfl⟩ := (place_bijective l p).surjective y
  cases l with
  | positive =>
    obtain ⟨u, hu⟩ := constant_mode (clifford (coords (splitSphere p.val)) v)
    have hi : (embed (true, 0) u).val ∈ invariantFields (fun _ ↦ action .positive) := by
      intro q
      change action .positive (radialRestriction diracMatrices 0 u (antipode q)) =
        radialRestriction diracMatrices 0 u q
      rw [radialRestriction_antipode]
      simp [action, PinPlusSpectralResponse.Lift.firstSign]
    refine ⟨⟨_, hi⟩, ?_, ?_⟩
    · rw [section_at _ p]
      change place _ p (clifford (coords (splitSphere p.val))
        (mode (false, 0) u (splitSphere p.val))) = _
      rw [hu, clifford_involutive _ _]
    · rw [show (PinPlusSpectralResponse.Lift.positive.firstSign : ℂ) * 2 = frequency (true, 0)
        by simp [frequency, PinPlusSpectralResponse.Lift.firstSign]]
      exact Subtype.ext (angular_mode (true, 0) u)
  | negative =>
    obtain ⟨u, hu⟩ := constant_mode v
    have hi : (embed (false, 0) u).val ∈ invariantFields (fun _ ↦ action .negative) := by
      intro q
      change action .negative (mode (false, 0) u (antipode q)) = mode (false, 0) u q
      simp [hu, action, PinPlusSpectralResponse.Lift.firstSign]
    refine ⟨⟨_, hi⟩, ?_, ?_⟩
    · rw [section_at _ p]
      exact congrArg (place _ p) (hu _)
    · rw [show (PinPlusSpectralResponse.Lift.negative.firstSign : ℂ) * 2 = frequency (false, 0)
        by simp [frequency, PinPlusSpectralResponse.Lift.firstSign]]
      exact Subtype.ext (angular_mode (false, 0) u)

end Deck
end
end SKEFTHawking.PinPlusSymbol
