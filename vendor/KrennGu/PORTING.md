# KrennGu

Source pinned to [56f495ae11cf4729e6173477cb25afff7342c8cf](https://github.com/rrajasek95/krenn-conjecture/tree/56f495ae11cf4729e6173477cb25afff7342c8cf), the commit cited in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Paper/MonochromaticQuantumGraph.lean) and registered in [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000065). GitHub lists no release. The root Apache-2.0 license is retained. The copied Formal Conjectures definitions and lemmas retain the Apache-2.0 notices in the relevant headers. The source identifies the Formal Conjectures commit as f606af160664c5a10952e9a957b100a1cd45bbeb.

QI-98.2 selects the upstream [`MonochromaticQuantumGraph.eqSystem_no_solution_ge6_ge3`](https://github.com/rrajasek95/krenn-conjecture/blob/56f495ae11cf4729e6173477cb25afff7342c8cf/formal/all-orders/Solution.lean#L61). Atlas names its module `KrennGu.Solution` to avoid a collision with an existing `Solution` module. The other 40 files are the transitive local imports, copied from upstream `formal/all-orders/KrennGu/`. The challenge file, other proof projects, packaging and upstream scripts are outside the import. Mathlib is the only external Lean dependency.

Port from Lean v4.35.0 and Mathlib v4.35.0 to Atlas v4.37.0-rc2:

- `KrennGu/ReflectionResponses.lean` uses the identity ring homomorphism as the scalar map for multilinear maps and simplifies its application before rewriting a product of scalars.
- `KrennGu/ReflectionTensorBridge.lean` and `KrennGu/WickCovariance.lean` use the same identity ring homomorphism in multilinear map types.
- `KrennGu/Definitions.lean` and `KrennGu/Solution.lean` qualify the copied namespace as `KrennGu.MonochromaticQuantumGraph` to avoid collisions with the QI-98.1 source. `KrennGu/MatchingModel.lean` updates its export to match.

[lean-4.37.patch](lean-4.37.patch) records all source edits. Atlas compiled the 41 selected modules and checked the final theorem. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`.
