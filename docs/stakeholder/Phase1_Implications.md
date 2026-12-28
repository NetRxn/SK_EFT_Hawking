# Damping and the Temperature of a Sonic Horizon

**Paper 1, implications for technical and non-technical readers**

## The result

Sound in a gas that flows faster than sound cannot escape, just as light cannot escape a black hole. The boundary, a sonic horizon, gives off a faint thermal glow of sound with the Hawking temperature T_H = ħκ/(2πk_B). The surface gravity κ measures how fast the flow changes at the horizon.

Real sound loses energy. Paper 1 works out how this changes the temperature of the glow, for sound whose amplitude decays at the rate Γ = γk²:

T_eff/T_H = 1 + (Γ_H/κ) [C₀ + (T_gas/T_H)²/6]

- The number C₀ comes from the shape of the flow. It is negative for the three model flows of the paper, between −2.8 and −4.7.
- In a gas well below T_H, damping lowers the temperature. In a gas warmer than four to six times T_H, it raises it.
- Damping does not destroy the glow as long as Γ_H/κ and the thermal term are small. This was known from numerical work by Robertson and Parentani (2015). The formula with its sign is what the paper adds. We know of no earlier statement of it.

## What it means for experiments

- **A condition.** The Hawking temperature dominates the signal only if (Γ_H/κ)(T_gas/T_H)² is much smaller than 6. For the potassium flow at 30 nK, Γ_H/κ must be far below 10⁻⁴.
- **A thermometer.** The correction depends mostly on the temperature of the gas. Horizons of different steepness in the same gas would separate it from the Hawking temperature and give γ.
- **Zero temperature.** The damping of phonons at zero temperature is too weak to matter, by about ten orders of magnitude.
- **Slow spin sound.** In a mixture of two spin states the effect of a given damping coefficient grows by the square of the ratio of the two speeds of sound. The ratio D of healing length to horizon width grows by the same factor. A gain of 100 would bring the flows of the paper to D > 1, where the theory does not apply.

## What the symmetries say

An effective theory lists the terms that the symmetries of the gas allow. With time reversal, conserved particle number and thermal equilibrium, two damping terms remain at the leading order. Both damp sound as k², and in a uniform gas only their sum can be measured.

Terms with an even number of time derivatives do not damp. They change the speed of sound.

## What is proved

The Lean proof checker covers the classification of the damping terms, the damping law to first order, the sign of C₀ for a smooth step, and the scaling with the speed of sound. The model of the damped field and the expansion that gives C₀ are not formalized. They were checked against a direct numerical evaluation and against published curves.

## Open

- γ for a condensate in a narrow trap
- The same formula for a gas without collisions, where Γ grows linearly with k
- Damping and dispersion together, which are of similar size for these flows when Γ_H/κ is near 10⁻³
- A rubidium flow as steep as the measured one. The model flow has a κ about 60 times smaller
