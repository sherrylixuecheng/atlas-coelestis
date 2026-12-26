import Coelestis.ContinuumMechanics.HelmholtzVortexAssembly

/-!
# Material vorticity transport from the incompressible Euler equations (FL-37)

**Theory.** Helmholtz (1858): in an incompressible ideal fluid the vorticity pulled back to the
reference configuration by the inverse deformation gradient is constant along each particle
path; in particular a particle that starts irrotational stays irrotational.

**Setting and assumptions.** Velocity `U : ℝ × ℝ³ → ℝ³` and acceleration potential `Q` of class
C², Euler's equations with gradient acceleration `∂ₜu + (u·∇)u = −∇Q` (`hEuler`), zero velocity
divergence (`hIncompressible`), and a C² flow map `X` with `X(0, a) = a` and `∂ₜX = U(t, X)`.
`B` is any left inverse of the deformation gradient `F = ∂ₐX(t, a)`.

**Derived here.** FL-37 assumed the stretching law `ω′ = (∇u) ω` and the evolution `K′ = −K ∇u`
of the inverse deformation gradient along an abstract trajectory. Here both are replaced by the
Euler equations through Cauchy's formula `F ω(0, a) = ω(t, X(t, a))` (FL-07.8,
`helmholtz_first_theorem_incompressible`, which derives the stretching law from Euler):
* `helmholtz_material_vorticity_of_euler`: `B ω(t, X(t, a)) = ω(0, a)`;
* `helmholtz_preserves_zero_vorticity_of_euler`: `ω(0, a) = 0` implies `ω(t, X(t, a)) = 0`,
  with no invertibility hypothesis.

**Not covered.** Existence and regularity of Euler solutions and of the flow map (FL-07.14 derives
the flow under a global velocity-gradient bound); compressible and baroclinic flow; vortex-tube
flux (FL-07's second and third theorems).

Catalogue id: FL-37. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set Filter Coelestis.Plasma

local notation "R3" => (Fin 3 → ℝ)

/-- **Material vorticity is constant for incompressible Euler flow.** Any left inverse of the
deformation gradient pulls the current vorticity of a particle back to its initial vorticity. -/
theorem helmholtz_material_vorticity_of_euler (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (hIncompressible : ∀ t x, (patchDeformationMatrix (fderiv ℝ (fun y => U (t, y)) x)).trace = 0)
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X) (hzero : ∀ a, X (0, a) = a)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (t : ℝ) (a : R3) (B : R3 →L[ℝ] R3)
    (hB : B.comp (materialDeformation X t a) = ContinuousLinearMap.id ℝ R3) :
    B (eulerVorticity U (t, X (t, a))) = eulerVorticity U (0, a) := by
  have hCauchy := (helmholtz_first_theorem_incompressible U Q hU hQ hEuler hIncompressible X hX
    hzero hflow t a (fun _ => a) (fun _ => 0)
    (fun s => by rw [zero_smul]; exact hasDerivAt_const s a) 0).1
  rw [← hCauchy, ← ContinuousLinearMap.comp_apply, hB, ContinuousLinearMap.id_apply]

/-- **An initially irrotational particle stays irrotational** in incompressible Euler flow. -/
theorem helmholtz_preserves_zero_vorticity_of_euler (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (hIncompressible : ∀ t x, (patchDeformationMatrix (fderiv ℝ (fun y => U (t, y)) x)).trace = 0)
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X) (hzero : ∀ a, X (0, a) = a)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (t : ℝ) (a : R3) (hInitial : eulerVorticity U (0, a) = 0) :
    eulerVorticity U (t, X (t, a)) = 0 := by
  have hCauchy := (helmholtz_first_theorem_incompressible U Q hU hQ hEuler hIncompressible X hX
    hzero hflow t a (fun _ => a) (fun _ => 0)
    (fun s => by rw [zero_smul]; exact hasDerivAt_const s a) 0).1
  rw [← hCauchy, hInitial, map_zero]

end Coelestis.ContinuumMechanics
