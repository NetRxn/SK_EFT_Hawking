# A Sonic Horizon in a Gas That Moves

**Paper 2, implications for technical and non-technical readers**

## The result

A sonic horizon, the place where a fluid flow reaches the speed of sound c, glows faintly with the Hawking temperature T_H. In an experiment with cold atoms a thin thermal gas surrounds the flowing condensate. Paper 1 treats a gas that moves with the condensate. Paper 2 treats a gas with a constant velocity u of its own, measured relative to the horizon:

T_eff/T_H = 1 + (γκ/c²) [ (|u|/c) C_u + (c/|u|) (T_gas/T_H)²/6 ]

- γ is the damping coefficient of sound, κ the surface gravity, and T_gas the temperature of the gas.
- The thermal part grows if the gas is slow. The gas then damps the escaping sound less and disturbs its temperature more.
- C_u depends on the shape of the flow and on the kind of damping. For a gas that moves with the condensate, the constant of paper 1 does not depend on the kind of damping.
- We know of no earlier treatment of this case.

## What it means for experiments

- **Swept horizons.** If the horizon is swept through a cloud at rest in its trap, and the gas rests in the trap too, the thermal part is about 20 to 25 % larger than for a gas that moves along (three model flows).
- **Limit.** If the gas is slower than the condensate by more than the speed of sound, sound waves grow and the flow does not last. A gas at rest relative to the horizon is always in this range. In the model flows this limits the enhancement to a factor of 1.7.
- **A test.** Changing the velocity of the gas changes the measured temperature in a known way and leaves T_H alone.

## What the symmetries say

Damping comes with noise, and the two are linked by the temperature of the gas. The link has two consequences for every order of the theory:

- Terms with an even number of derivatives do not damp. After the leading terms, which have three derivatives, the next damping terms have five.
- With an odd number L of derivatives there are L damping terms if the gas moves relative to the condensate, and (L+1)/2 if it does not.

## What is proved

The Lean proof checker covers the link between damping and noise, the classification up to three derivatives and the counting. The formula for the temperature is derived by hand and agrees with a direct numerical evaluation.

## Open

- The size of γ and the kind of damping for a gas in a trap
- The third noise term, which exists only if the gas moves relative to the condensate
- A gas so dilute that its atoms rarely collide on the scale of the sound wave
