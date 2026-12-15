### GR-35 · KerrRecoil

[kerr-recoil](https://github.com/tommac/kerr-recoil/tree/db76e8a8b480a573c34985836006141bfeab7c96), MIT, upstream v4.35.0. Unchanged files, no porting edits.

The finite component model subtracts a prescribed emitted null momentum and takes zero emitted angular momentum in the selected spin identity. The energy bounds assume the explicit polynomial subextremality condition for the remnant. The selection concerns recoil kinematics and does not construct an emitted spectrum or dynamical spacetime. Author-deposited Zenodo v1.0.0: https://doi.org/10.5281/zenodo.24726670, Git commit db76e8a8b480a573c34985836006141bfeab7c96. Selected Lean source and both licence files match the versioned archive. MIT covers code in LICENSE-CODE, CC BY 4.0 covers the paper in LICENSE. Human scientific review pending.

- Selected · [KerrRecoil/Poincare.lean](https://github.com/tommac/kerr-recoil/blob/db76e8a8b480a573c34985836006141bfeab7c96/KerrRecoil/Poincare.lean)

# KerrRecoil

The selected upstream path is KerrRecoil/Poincare.lean at [v1.0.0](https://github.com/tommac/kerr-recoil/tree/db76e8a8b480a573c34985836006141bfeab7c96). The [versioned Zenodo source archive cited by the paper](https://doi.org/10.5281/zenodo.24726670) contains byte-identical copies of all five Lean files and both licence files.

The Lean module is copied unchanged and has no explicit imports. The MIT grant in LICENSE-CODE covers the entire selected Lean module. LICENSE contains the separate CC BY 4.0 terms for the associated paper. NewtonWigner and SpectrumBounds lie outside the dependency closure. No spectrum or emission dynamics are selected.

The target passed warning-as-error compilation and all selected axiom queries on Atlas Lean 4.37.0-rc2 in a local, network-denied sandbox. The upstream version is Lean 4.35.0. Human scientific review remains pending.

Versioned source archive SHA-256: `1189d2e50569c4c63b06e774fc587aee9162d1702c158a33f4b793b918576f5e`. The selected source and both license files match the archive.
