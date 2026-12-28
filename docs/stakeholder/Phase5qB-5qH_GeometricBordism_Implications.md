# Phase 5q.B–5q.H: Implications of the Signature and Bordism Arc

## Technical and Real-World Implications

**Status:** the algebraic parts of 5q.B and 5q.E are done, and so are the main Ext calculations of 5q.T. 5q.C ended in a disproof of its main idea. The geometric steps remain open. 5q.F and 5q.G ended in a construction that was later withdrawn. 5q.H, which rebuilds it, is active. 5q.D is deferred.
**First written:** 2026-07-11. **Checked against the library and the D2 draft:** 2026-12-28
**Classification:** Research overview, for technical and non-technical readers
**Paper draft:** [D2](../../papers/D2/paper_draft.tex). It holds the full statements, sources and physical assumptions, and has not been submitted.
**Builds on:** [the chirality and bordism arc, Phases 5h–5s](Phase5h-5s_ChiralityBordism_Implications.md)

---

## Executive Summary

The number 16 appears in four places near the border between particle physics and four-dimensional topology:

1. One generation of the Standard Model has 16 left-handed fermion components, if it includes a right-handed neutrino.
2. A certain anomaly of such fermions takes values in ℤ₁₆, the whole numbers modulo 16.
3. Rokhlin's theorem says that the signature of a closed smooth spin 4-manifold is divisible by 16.
4. Kitaev's "sixteenfold way" describes two-dimensional quantum systems whose exotic particles, called anyons, have exchange statistics that repeat with period 16.

The first two are related: 16 components fill exactly one period of the anomaly. Whether the others share a common origin with them is not established in this library, and this arc doesn't claim it.

What the arc does deliver is firm mathematics around the third and fourth items, and three negative results:

- **Divisibility by 8 is proved with no assumptions,** for the signature of every even unimodular integer form.
- **The remaining factor of 2 can't come from the lattice invariant one would naturally try.** A counterexample is proved.
- **The first model of the bordism group was wrong.** In July it looked like a finished proof of a classical theorem, that the group Ω₄^{Pin⁺} is ℤ/16. Two days after this brief was first written, a proof showed that its definition of bordism was too loose, and that a follow-up model told objects apart by a stored label alone. The library now contains that proof, and the classical theorem is **not** proved here.
- **The rebuilt model isn't ℤ/16 either.** An example with a torus proves it.

Two manifolds are bordant when together they form the boundary of a manifold one dimension higher. A bordism group collects manifolds up to that relation. The Pin⁺ version keeps track of an extra structure that lets fermions live on non-orientable spaces.

---

## What This Arc Adds

### 5q.B: the signature is divisible by 8

An even unimodular form is a symmetric integer matrix with determinant ±1 and even diagonal entries. Its signature is the number of positive eigenvalues minus the number of negative ones.

- `eight_dvd_latticeSig`: 8 divides the signature of every such form.
- `evenUnimodular_posDef_rank_iff`: positive definite forms of this kind exist exactly when the rank is a multiple of 8.
- `hasWeakIsotropicVector`, `ternary_solvable_of_local` and `hilbertGlobalProd_eq_one`: the number theory underneath, including Legendre's theorem on ternary equations and Hilbert's product formula.

The divisibility result is not unique to this library. The Tau Ceti library proves it too, by a different route, Milgram's theorem.

`sixteen_dvd_latticeSig` gives divisibility by 16 **if** the signature divided by 8 is even. For a closed smooth spin 4-manifold, that condition is what Rokhlin's theorem adds. The library does not prove it, so Rokhlin's theorem is not proved here.

### 5q.C: why algebra stops at 8

A natural idea is to get the missing factor of 2 from the Arf invariant of the form modulo 2.

- `lattice_arf_bridge_refuted`: that identity is false.
- `arfOfForm_e8lit_eq_zero`: the E₈ form shows why. Its Arf invariant is 0, but its signature divided by 8 is 1.

E₈ itself has signature 8, so no argument about forms alone can reach 16. Smoothness of the manifold has to enter.

### 5q.E: the sixteenfold way as arithmetic

- `kitaevCentralCharge_faithful`: 16 labels have 16 different central charges modulo 8, so the period is exactly 16.
- `kitaev_eight_bosonic_phases`: exactly eight of the labels are even, and so have a whole-number central charge.
- `sm_realizes_trivial_kitaev_class`: sixteen Standard Model components land on the trivial label.
- `hypercharge_traceless_total` and `bMinusL_traceless_total`: hypercharge and B − L sum to zero over the 16 components.

These are statements about labels and central charges. They don't classify physical phases, and they don't derive the Standard Model.

### 5q.F and 5q.G: a construction that didn't hold up

These phases aimed to prove Ω₄^{Pin⁺} ≅ ℤ/16 on a group built from actual manifolds. `rp4_dataBordismTied_equiv_zmod16` is still a valid theorem, but it says much less than July's text claimed:

- It concerns a **quotient**: the group after everything with label zero has been set to zero.
- The label was stored with each manifold. Only whether it is even or odd was tied to the geometry.
- The definition of a bordism left out one standard condition, that the space is Hausdorff. Hausdorff means that any two points can be separated. Without it, an interval with one doubled endpoint makes every closed manifold a boundary, so the plain bordism group collapses to a single element (`bordismGrp_subsingleton`, proved for the version with no smoothness condition). Adding smoothness alone would not help. In the model that followed, two objects are equivalent exactly when their labels agree (`dataBordismGMTied_mk_eq_iff_grade16_eq`).

`pinPlusGMData_not_equiv_zmod16` rules out a related model for a different reason: eight times any element is zero, which is false in ℤ/16. These proofs are registered as closed routes, so nobody repeats them by accident.

### 5q.H: rebuilding on sound definitions (active)

The rebuilt version requires the Hausdorff condition, a smooth structure, and an invariant computed from a surface inside the manifold and a quadratic form on that surface. The form must match how curves on the surface intersect, but is otherwise free. On this model, `charPairBrown_surjective_smooth` proves that the invariant modulo 8 takes all eight values.

The rebuilt group isn't the final answer either. `torus_not_zmod16` proves that it is not ℤ/16, because of one example: the 4-sphere with a torus inside it, and two different quadratic forms on that torus. Their difference has order 2 and invariant 4. In ℤ/16 the only element of order 2 is 8, and every additive map to ℤ/8 sends it to 0. This concerns the library's model, not the classical theorem. The next step is a better model, described in [this comment on #232](https://github.com/NetRxn/SK_EFT_Hawking/issues/232#issuecomment-7668869032).

### 5q.T: the algebra behind ℤ₁₆

The groups Ext over the algebra A(1) are the input to a standard calculation of bordism groups.

- `derived_ext_finrank`: the dimensions of Ext of the trivial module with itself, in every degree.
- `finrank_stem_five`: the dimensions in the one degree relevant to the ℤ₁₆ anomaly, for the correct module. They are 1 in the first four steps and 0 after that, and `stem_five_h0_tower` links the four in a chain, which is what ℤ₁₆ requires. This is newer than July. The July version used the trivial module, which is not the right input for that anomaly.

The step from this algebra to the bordism group follows Campbell and is cited, not formalized. Tachikawa and Yonekura obtain the same group by another route. D2 lists what is missing.

---

## Result Highlights

| Phase | Result | Status |
|---|---|---|
| 5q.B | 8 divides the signature of even unimodular forms | Proved, no assumptions |
| 5q.B | 16 divides it if the signature over 8 is even | Proved; the condition is what Rokhlin's theorem adds |
| 5q.C | The lattice Arf invariant does not supply the factor of 2 | Proved |
| 5q.E | Sixteen distinct central charges modulo 8 | Proved |
| 5q.F, 5q.G | Ω₄^{Pin⁺} ≅ ℤ/16 on the first model | Withdrawn: the model kept only labels |
| 5q.H | The invariant modulo 8 takes every value on the rebuilt model | Proved |
| 5q.H | The rebuilt model is ℤ/16 | Disproved |
| 5q.T | Ext over A(1): the trivial module in every degree, and the ℤ₁₆ module in the degree that matters | Proved; the step to bordism is cited |

The theorems named here use only Lean's three standard axioms.

---

## Real-World Implications

**For anomaly and high-energy theory.** The argument about three generations doesn't use Rokhlin's theorem or Kitaev's classification. It uses the fermion count and a separate invariance condition, which is a physical assumption. The outcome depends on right-handed neutrinos:

| | 24 divides the number of components (framing condition) | 16 divides it (ℤ₁₆ anomaly) |
|---|---|---|
| With right-handed neutrinos | The number of generations is a multiple of 3 | Always satisfied |
| Without them | A multiple of 8 | A multiple of 16 |

The arithmetic is proved in `with_nuR_conditions` and `without_nuR_conditions`. A stricter reading, which Wang uses, asks for a multiple of 48 components. That changes the 8 to 16 and leaves the 3 alone. Which reading applies is a physical question. Neither column derives the number three: every multiple of three passes the first row.

**For topologists.** The usable parts are the signature result, the number theory under it, and the Ext calculations. A formal proof of Rokhlin's theorem, or of the Pin⁺ bordism group, is still open here.

**For people who formalize mathematics.** A theorem can pass every check and still be about the wrong object. The July bordism theorems were accepted by Lean. The faults were in the definitions, and an audit on 13 July found them. The [5q.H roadmap](../roadmaps/Phase5qH_LiteratureGradeUnconditional_Roadmap.md) now asks for a test before any such result is used: try to prove it with no geometry at all. If that works, the statement is too weak.

---

## What Comes Next

- A model of the Pin⁺ bordism group whose quadratic form comes from the Pin⁺ structure itself.
- The factor of 2 in Rokhlin's theorem, from geometry.
- The steps from the Ext calculation to the bordism group. The general machinery for this, the Adams spectral sequence, was planned as 5q.D and remains deferred.
