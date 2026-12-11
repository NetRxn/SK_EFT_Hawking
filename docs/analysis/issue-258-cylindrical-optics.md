# Issue 258: stationary cylindrical optics

Scope: a smooth stationary circular metric with no axial cross terms, expressed in outward Gaussian-normal radius. Coordinates (t,r,φ,z), metric g=−N²dt²+dr²+ℓ²(dφ+βdt)²+D²dz², positive lapse and both screen lengths, E>0, angular and axial Killing momenta set to zero; c=1. This neither requires β=0 nor assumes the torus, axis, finite bar, electrovac, or a particular equation of state.

## What is derived
In the stated coordinate system, k=(E/N²,E/N,−β E/N²,0), k♭=−E dt+(E/N)dr. The full geodesic equation vanishes, with λ affine and dλ/dr=N/E. This λ is not the harmonic coordinate ∫dr/W in issue 258. The closed k♭ implies vanishing congruence twist, not zero fluid rotation. The screen directions are the normalized Killing directions ∂φ/ℓ and ∂z/D. For q=E/N, a=N′/N, b=D′/D and c=ℓ′/ℓ:
- B_screen=diag(q c,q b), θ=q(b+c)=d log(Dℓ)/dλ.
- σ_geom²=q²(b−c)²/2. Ric_kk=q²[a(b+c)−D″/D−ℓ″/ℓ], calculated by full stationary coordinate Riemann contraction, with no ansatz for matter stresses.
- dθ/dλ=−θ²/2−σ_geom²−Ric_kk. Suppose θ_cut<0 at the initial cut and Ric_kk≥0 at every point of a closed, smooth affine interval starting there. If the area stays positive throughout that interval, its affine length is strictly less than 2/|θ_cut|. Rescaling E rescales θ and λ consistently. Focusing need not produce a curvature singularity (the congruence or coordinates can fail first). On the original cut b+c<0, this gate applies when the numerical sign is rigorously known. It does NOT close the retuned b+c=43/540>0 cut.

## Shell crossing
With the same outward normal on both sides, common induced metric, stationary Killing normalization E, positive lapse, and a timelike shell supporting no normal stress, u=N⁻¹(∂t−β∂φ), k=q(u+n), [K_ij] based on +½∂r h_ij. Israel: κS_ij=−([K_ij]−h_ij[tr K]), κ=8πG. Then κσ=−[b+c], σ=S_uu, and [θ]=−κqσ. A transverse spacetime null observer measures T_kk=δ(r−r0)q²σ, so its affine integral carries qσ, not q²σ. Intrinsic null tests on the surface alone do not imply σ≥0: with σ=−1 and isotropic surface p=1 all intrinsic null tests saturate; the jump is positive. Surface WEC or the four-dimensional distributional NEC tested on this particular crossing implies σ≥0. We did not model null, moving, discontinuous-lapse, or noncircular interfaces, prove the distributional Einstein equations in Lean, or prove a general piecewise-continuation theorem.

## Verification and limits
- Run `python scripts/research/cylinder_optics.py` with SymPy installed: twelve groups of exact metric, geodesic, optical and Israel residuals.
- From lean/, build `SKEFTHawking.SmoothCylinderExtent` under the project pin. The three modules print the axioms for all fifteen declarations. Symbolic Christoffel/Ricci identification and the timelike junction convention are not Lean theorems about a Lorentzian manifold.
- `OpticalFocusing.lean` adapts the signed-endpoint lemma from [PaperLib](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Geometry/Lorentzian/TrappedSurface.lean#L845-L861); see the source header and Apache license.
