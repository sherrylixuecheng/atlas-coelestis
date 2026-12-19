# Star–plaquette incidence on open rectangular Z₂ lattices

[Author tag v1.0.0](https://github.com/lluiseriksson/z2-lgt-cmi-recoverability-v2/tree/3a2ace951eaf46ae98709b32b9e3ab9208156b24), commit `3a2ace951eaf46ae98709b32b9e3ab9208156b24`, MIT, upstream Lean v4.36.0. The upstream manuscript names the repository and Lean file. The author tag fixes the source used here.

QF-52.4 selects [`Z2LgtCmiV2.star_plaq_shared_zero_or_two`](https://github.com/lluiseriksson/z2-lgt-cmi-recoverability-v2/blob/3a2ace951eaf46ae98709b32b9e3ab9208156b24/lean/Z2LgtCmiV2.lean#L107). Horizontal and vertical links are represented by their natural-number coordinates. For a vertex and an elementary plaquette of an open rectangular square lattice, the shared-link count defined by these endpoint incidences is zero or two. Human scientific review pending. The theorem gives the geometric parity condition used in Pauli star–plaquette commutation. Its statement concerns the count of shared links.

The upstream [`lean/Z2LgtCmiV2.lean`](https://github.com/lluiseriksson/z2-lgt-cmi-recoverability-v2/blob/3a2ace951eaf46ae98709b32b9e3ab9208156b24/lean/Z2LgtCmiV2.lean) is a single module with no explicit imports. The source and licence text are unchanged. The selected declaration compiled with Lean v4.37.0-rc2 and the axiom audit reported only `propext`, `Classical.choice` and `Quot.sound`.
