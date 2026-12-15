# LgtGaugeIncidence porting record

https://github.com/lluiseriksson/lgt-recoverability-wilson-2d-v2/releases/tag/v1.0.0; commit `76ef37360bb436b67e0b930548168c6221a6da20`; MIT.

Selected source `lean/LgtRecoverabilityWilsonV2.lean` copied unchanged to `LgtRecoverabilityWilsonV2.lean`. Sole selected upstream module; only Lean core or existing Mathlib imports. Other declarations retained to preserve source module, not independently catalogued. No porting edits or local proof authorship.

Explicit natural-number link bitmasks for 3x2 and 4x2 square tori. Every star/plaquette overlap has even parity, and XORs of all stars or all plaquettes vanish. On the 4x2 torus the two supplied flux masks have even plaquette overlap, and four column masks are pairwise disjoint and cover the 16 links. These are finite F2 incidence certificates. No operator-algebra identification, recovery-length or confinement theorem is asserted. Human scientific review pending.
