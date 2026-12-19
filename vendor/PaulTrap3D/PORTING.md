### EL-43 · PaulTrap3D

[paul-trap-3d-harmonic-lattice](https://github.com/ivan-fr/paul-trap-3d-harmonic-lattice/tree/128bbf7c1e41916c95986ce5d9046b05de2f0c88), MIT, upstream v4.36.0. Unchanged files, no porting edits.

The specified real quartic D4h RF spatial potential has zero Laplacian: its first and diagonal second partial derivatives are derived as Mathlib HasDerivAt statements (EL-43.5–EL-43.10) and the diagonal second derivatives sum to zero. The Cross-5, Octa-7 and Crown-13 parameter choices give the listed nondegenerate critical sites with the stated radius bounds. These are explicit witnesses, not exhaustive counts or a proof of Floquet stability, electrode synthesis, or ion transport. The off-diagonal Hessian entries hessXY, hessXZ and hessYZ (ReconfigurableD4h.lean lines 66–68) are encoded polynomials, not derived from the potential. Not covered: a derivation of the mixed second partial derivatives, so the nondegeneracy of the critical sites rests on encoded Hessian entries. Human scientific review pending.

- Dependency · [PaulTrap3D/EarnshawToPaul.lean](https://github.com/ivan-fr/paul-trap-3d-harmonic-lattice/blob/128bbf7c1e41916c95986ce5d9046b05de2f0c88/lean/PaulTrap3D/EarnshawToPaul.lean)
- Selected · [PaulTrap3D/ReconfigurableD4h.lean](https://github.com/ivan-fr/paul-trap-3d-harmonic-lattice/blob/128bbf7c1e41916c95986ce5d9046b05de2f0c88/lean/PaulTrap3D/ReconfigurableD4h.lean)

Version evidence: [author-deposited Zenodo v1.0.0](https://doi.org/10.5281/zenodo.24642156). The archive SHA-256 is d10fed2d840f105eb6b559f31f9238a3f74eb505c59c69739492b9839f198597. The selected source files and LICENSE are byte-identical to the archive. GitHub Releases and tags were empty. Upstream CI uses Lean 4.36.0, and the selected modules were checked on Atlas 4.37.0-rc2.
