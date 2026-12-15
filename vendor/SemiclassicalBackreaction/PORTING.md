### GR-36 · SemiclassicalBackreaction

[semiclassical-backreaction](https://github.com/tommac/semiclassical-backreaction/tree/ed230aeb97873526e0d52139d1b4ee0f3cd21b53), MIT, upstream v4.35.0. Unchanged files, no porting edits.

The selected equalities operate over a commutative ring. The scalar junction constraints on shell radius, mass, interior/exterior masses, boost factors, accelerations and pressure terms are given hypotheses. The mathematical statements do not construct a solution to the shell ODE or prove backreaction, a bounce or horizon avoidance. Author-deposited Zenodo v1.0.0: https://doi.org/10.5281/zenodo.24734582, Git commit ed230aeb97873526e0d52139d1b4ee0f3cd21b53. Selected Lean source and both licence files match the versioned archive. MIT covers code in LICENSE-CODE, CC BY 4.0 covers the paper in LICENSE. Human scientific review pending.

- Selected · [SemiclassicalBackreaction/KodamaIsrael.lean](https://github.com/tommac/semiclassical-backreaction/blob/ed230aeb97873526e0d52139d1b4ee0f3cd21b53/SemiclassicalBackreaction/KodamaIsrael.lean)

# SemiclassicalBackreaction

The selected upstream path is SemiclassicalBackreaction/KodamaIsrael.lean at [v1.0.0](https://github.com/tommac/semiclassical-backreaction/tree/ed230aeb97873526e0d52139d1b4ee0f3cd21b53). The [versioned Zenodo source archive cited by the paper](https://doi.org/10.5281/zenodo.24734582) contains byte-identical copies of all five Lean files and both licence files.

The Lean module is copied unchanged and has no explicit imports. The MIT grant in LICENSE-CODE covers the entire selected Lean module. LICENSE contains the separate CC BY 4.0 terms for the associated paper. TransparentBounce and ThresholdsAndStability give algebraic proxies for ODE, horizon and stability claims. Only the given shell-junction equalities are selected. v1.1.0 changes lie outside the archived selection.

The target passed warning-as-error compilation and all selected axiom queries on Atlas Lean 4.37.0-rc2 in a local, network-denied sandbox. The upstream version is Lean 4.35.0. Human scientific review remains pending.

Versioned source archive SHA-256: `5a894588009e631deb06e845bb62549d91c1a1a8f6d5e1ca433e5a6ce0df2bc8`. The selected source and both license files match the archive.
