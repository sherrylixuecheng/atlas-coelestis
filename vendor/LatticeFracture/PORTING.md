### EA-27 · LatticeFracture

[multiscale-fracture-lean](https://github.com/lamm-mit/multiscale-fracture-lean/tree/620cd4c8a4c17d8c5655245f9589348d86e3f05c), Apache-2.0, upstream v4.36.0. Unchanged files, no porting edits.

One-dimensional harmonic bar bonded to a rigid substrate ahead of the tip, with Hellan's prescribed steady unloading field, stress E epsilon and energy density E epsilon^2/2. Under c>0, E=ρ c^2, G0=E ε₀^2/2>0 and Γ>0, a speed 0≤v<c satisfying the tip energy criterion exists exactly when Γ≤G0, and equals c(G0-Γ)/(G0+Γ). Equality gives v=0, so the threshold includes the stationary boundary case. This imports the actual continuum-bar declaration, not Main's atomistic chain parameter specialization. Distinct from EA-06's static infinite-plate Griffith energy and EA-26's phase-field instability. No discrete-chain admissibility, bond-snapping derivation, general fracture dynamics or multidimensional claim. Human scientific review remains pending.
