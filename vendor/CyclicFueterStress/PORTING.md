### GR-32 · CyclicFueterStress

[Cyclic-Fueter-Theory-Lean](https://github.com/Kurokawa-rijio/Cyclic-Fueter-Theory-Lean/tree/f6b68f4abca57e99e2cfc477486b9552be173dc3), MIT, upstream v4.15.0. Declaration subset port.

Selected from release v0.6.0. In the defined spherical magnetic SU(2) ansatz, the stress components obey −ρ+p_r+2p_T=0. The cap profile gives an isotropic pressure equal to one third of the energy density. The neck profile gives a radial pressure −ρ and tangential pressure ρ. The theorems use the specified profiles and nonzero denominators. Human scientific review pending.

- Selected · [EYMStress.lean](https://github.com/Kurokawa-rijio/Cyclic-Fueter-Theory-Lean/blob/f6b68f4abca57e99e2cfc477486b9552be173dc3/CFT/AlphaII_EYM.lean)

### Porting change in `EYMStress.lean`

Extract the three stress definitions and three selected stress theorems. Replace the broader CFT imports with the Mathlib field simplification, ring and basic trigonometric imports used by these proofs. [Diff](stress-port.diff).
