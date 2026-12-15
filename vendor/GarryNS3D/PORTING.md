### FL-05 · GarryNS3D

https://github.com/garrylabs/garry-ultimate-oss/releases/tag/v4.0.0, commit `55a5c1eee87b348f44a0980009f199b2b4e071ea`, MIT, upstream Lean v4.36.0-rc2.

For a spatially unit-periodic classical incompressible Navier-Stokes solution on R^3 with positive viscosity, the specified global C3 spatial and C2 spacetime regularity gives dE/dt = -nu integral |grad u|^2 at t>=0, E being half the unit-cube kinetic integral. This is an identity conditional on an existing smooth solution; no existence or Millennium claim is imported. Human scientific review pending.

All five Lean files are byte-identical to the pinned source. No porting edits. Only LerayEnergyLaw3D is a selected module; the other four are its required transitive imports. Additional declarations in these coarse upstream modules are not catalogue claims.

- `formal_proofs_mathlib/GarryNavierStokesMathlib.lean` → `GarryNavierStokesMathlib.lean`.
- `formal_proofs_mathlib/Real3DVectorCalculus.lean` → `Real3DVectorCalculus.lean`.
- `formal_proofs_mathlib/VorticityEquation3D.lean` → `VorticityEquation3D.lean`.
- `formal_proofs_mathlib/LerayEnergyTorus3D.lean` → `LerayEnergyTorus3D.lean`.
- `formal_proofs_mathlib/LerayEnergyLaw3D.lean` → `LerayEnergyLaw3D.lean`.
