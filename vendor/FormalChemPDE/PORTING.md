### DF-23 · FormalChemPDE

[FormalChem-PDE](https://github.com/FormalChem/FormalChem-PDE/tree/7941ca941d623989218f189f45ff6bb39ef2216d), Apache-2.0, upstream v4.36.0. Compatibility changes are listed below.

For two normalized ground states of continuum many-body forms with the same nonnegative coupling, bounds the potential difference modulo constants by a dual density difference in state-dependent seminorms. The constant depends on the potential decompositions and energies. Ground-state existence is assumed. Without a separation hypothesis such as unique continuation, the estimate alone does not identify the potential up to a constant. This is not a uniform inverse bound in the usual density norm.

- `FormalChemPDE/ManyBody/Antisymmetric.lean` — Factor the signed-average identity through an arbitrary submodule before specializing to the Sobolev graph, and supply the scalar field and ambient space explicitly to Submodule.innerProductSpace. This avoids a reduction timeout and an instance inference error. Main Codex session, exact model unconfirmed.
- `FormalChemPDE/ManyBody/SobolevL6.lean` — Adapt five uses of MemLp and real powers to Mathlib 4.37 with explicit nonzero and finiteness hypotheses. GPT-6.1 Sol high.
- `FormalChemPDE/Coulomb/ManyBodyHamiltonian.lean` — Specify the kinetic form’s spaces, make continuity of dual addition available locally and evaluate the same operator norm through a generic private helper. Increase elaboration and instance budgets and relax tactic transparency in this module. GPT-6.1 Sol high and the main Codex session collaborated on this port. The latter’s model is unconfirmed.
