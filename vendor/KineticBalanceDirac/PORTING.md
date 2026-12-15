# kinetic-balance-pollution

[v1.0.0 at 018a10b093f01f330dcaac408fc08d773e21061f](https://github.com/Dcrr1717/kinetic-balance-pollution/tree/018a10b093f01f330dcaac408fc08d773e21061f). Upstream Lean `v4.33.0`. MIT proof code.

Finite real block matrix H₀ = [[c²I, cK], [cKᵀ, −c²I]] with c > 0 and a supplied orthonormal singular system of K with singular values σ ≥ 0; t = σ/(2c) in each fiber. RQ-12.1: for each of the four trial families, the leakage measured with the spectral projectors of H₀ has a closed form in t. RQ-12.2 and RQ-12.3: when the finite fiber index type ι is nonempty, the positive and negative spectral-projection defects of a single-family trial space equal the maximum over fibers of ℓ√(1−ℓ²), ℓ the fiber leakage. RQ-12.4 and RQ-12.5: the dual-kinetic-balance space has zero projection defect. RQ-12.6: if 0 < t² < 1/2, the anti-balanced compression has a fiber eigenvalue that is not an eigenvalue of H₀. RQ-12.7: the balanced compression's fiber value is at least c². Not covered: interacting and continuum operators, completeness of the singular system and spectral pollution under infinite discretization. Human scientific review pending.

Five Lean files retained byte for byte. DiracMatrix is the selected module. FiberLemmas, SpectralProjector, GlobalDefect and Fiber are its dependency closure. No porting edits.

- `FiberLemmas.lean` from [`formalization/FiberLemmas.lean`](https://github.com/Dcrr1717/kinetic-balance-pollution/blob/018a10b093f01f330dcaac408fc08d773e21061f/formalization/FiberLemmas.lean)
- `KineticBalance/SpectralProjector.lean` from [`formalization/KineticBalance/SpectralProjector.lean`](https://github.com/Dcrr1717/kinetic-balance-pollution/blob/018a10b093f01f330dcaac408fc08d773e21061f/formalization/KineticBalance/SpectralProjector.lean)
- `KineticBalance/GlobalDefect.lean` from [`formalization/KineticBalance/GlobalDefect.lean`](https://github.com/Dcrr1717/kinetic-balance-pollution/blob/018a10b093f01f330dcaac408fc08d773e21061f/formalization/KineticBalance/GlobalDefect.lean)
- `KineticBalance/Fiber.lean` from [`formalization/KineticBalance/Fiber.lean`](https://github.com/Dcrr1717/kinetic-balance-pollution/blob/018a10b093f01f330dcaac408fc08d773e21061f/formalization/KineticBalance/Fiber.lean)
- `KineticBalance/DiracMatrix.lean` from [`formalization/KineticBalance/DiracMatrix.lean`](https://github.com/Dcrr1717/kinetic-balance-pollution/blob/018a10b093f01f330dcaac408fc08d773e21061f/formalization/KineticBalance/DiracMatrix.lean)
