# WeylGauge porting record

https://github.com/weyl-lang/weyl/releases/tag/v0.1.0; commit `c6e0d7632c664ba91b89ec7a86df673dc195435a`; MIT.

Selected source `lean/WeylLib/Gauge.lean` copied unchanged to `WeylLib/Gauge.lean`. Sole selected upstream module; only Lean core or existing Mathlib imports. Other declarations retained to preserve source module, not independently catalogued. No porting edits or local proof authorship.

Finite group labels on a finite edge set, over a commutative scalar ring. Oriented incident-edge lists and plaquette paths are explicit lattice inputs. A simple vertex incidence and a path closed relative to that vertex imply its gauge-transformation matrix commutes with the trivial-holonomy projector. Gauge transformations at vertices with disjoint outgoing lists and disjoint incoming lists commute. Two trivial-holonomy projectors commute. These are operator identities on configuration-indexed finite matrices. QF-49 gives finite F₂ bitmask incidence certificates in a separate model. For G = ℤ₂ these identities give the commuting-stabilizer half of the toric code (CD-26). QF-41 proves the same holonomy-conjugation mechanism for SU(N) plaquette holonomies. No full toric-code spectrum, ground-space degeneracy, dynamics or continuum gauge field is asserted. Human scientific review pending.
