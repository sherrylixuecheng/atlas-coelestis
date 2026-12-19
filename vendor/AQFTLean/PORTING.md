# QF-12.8–11 · AQFTLean

[Upstream source](https://github.com/Deicyde/aqft-lean/tree/94dc7b2ba40cb197085daca2fd1a9a8433186326) at the fixed public commit `94dc7b2ba40cb197085daca2fd1a9a8433186326`.
GitHub lists no release or tag for this source. The upstream Lean and Mathlib
version is `v4.33.1`. The root Apache-2.0 LICENSE and NOTICE are preserved,
including attribution for the metric code adapted from Mathlib.

The 15 Lean files under `AQFT/` are the unchanged transitive closure of
`AQFT.Net.Minkowski`. The source models local algebras on relatively compact
open regions as norm-closed unital star subalgebras of a common ambient C*-algebra.
The selection covers the relative commutant characterization of Einstein causality,
empty-region commutation, the equivalence of Minkowski spacelike separation by
regular C¹ causal curves and by displacement squares, and the resulting
Minkowski net-commutation criterion. The construction of Hilbert6's quasilocal
algebra, equivalence with the Hilbert6 diamond net, covariance, and nontrivial
field models are outside this selection. Human scientific review is pending.

The unchanged closure was built with Lean `v4.37.0-rc2` and Atlas's Mathlib in
a network-denied process with temporary-directory-only writes. The compiler emitted
deprecation warnings for Bundle.contMDiffAt_section and Set.nonempty_iff_ne_empty. The four selected
declarations use only propext, Classical.choice and Quot.sound. To reproduce,
run `lake build AQFTLean +CoelestisImports.Admissions.QF_12`, then
`lake env lean` on a file importing `CoelestisImports.Admissions.QF_12` and
printing the axioms of the four declarations named in QF-12.
