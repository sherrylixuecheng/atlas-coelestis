# ConstLinkSU2

[Author tag v1.0.5](https://github.com/lluiseriksson/deg4-even-sos-tetrahedral-rank-dichotomy-lean4/tree/v1.0.5) peels to [2881e55e09ed51ca8f108938aa0010c37f71493a](https://github.com/lluiseriksson/deg4-even-sos-tetrahedral-rank-dichotomy-lean4/tree/2881e55e09ed51ca8f108938aa0010c37f71493a). Upstream Lean v4.36.0 is pinned in the upstream toolchain file. The pinned code licence is MIT.

One real unit quaternion is assigned to each of D lattice directions, the same link in that direction at every site. For D ≥ 2 the half-sum of shifted staple squared norms equals a polynomial in the quaternion moment invariants. For D ≥ 3 a prescribed combination of the averaged plaquette scalar part, skew-hexagon sum and shifted staples equals an explicit polynomial in R, E, det M and the pair sum sumRC (ConstLinkSU2AllD.lean:548). The selection covers exact finite-direction holonomy identities. Upstream also proves that this polynomial is nonnegative and identifies its zeros, for real variables obeying stated moment inequalities (ConstLinkSU2AllD.lean:865, :969, :1412, :1425), but no upstream result derives those inequalities from quaternion links, so the positivity and zero dichotomy are not selected. General lattice fields, the upstream rank dichotomy and continuum gauge theory are outside its scope. QF-47 bounds hexagon costs of unit-quaternion links on the three-cube in a separate formal model. Human scientific review pending.

- [lean/Envelope7/ConstLinkSU2AllD.lean](https://github.com/lluiseriksson/deg4-even-sos-tetrahedral-rank-dichotomy-lean4/blob/2881e55e09ed51ca8f108938aa0010c37f71493a/lean/Envelope7/ConstLinkSU2AllD.lean)

The selected Lean file is byte-for-byte upstream. The catalogue maps only the declarations described above.
