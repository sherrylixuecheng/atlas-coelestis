import Coelestis.ContinuumMechanics.HelmholtzTubeStrength

/-!
# FL-62 (part of FL-07) · Tests for Helmholtz's third vortex theorem (tube strength)

* Non-vacuity: the straight unit tube `Φ = id` over `[0, 1]³` with the constant axial vorticity
  `ω = e₀` satisfies every hypothesis of `helmholtz_vortex_tube_strength_eq` (C² map, C¹ field,
  zero divergence, vortex-surface side faces).
* Known answers: the strength of that tube is `1` at every cross-section, and the divergence of
  the identity field `ω(x) = x` is `3`.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open MeasureTheory Set Matrix

private lemma tubePartial_id (i : Fin 3) (p : Fin 3 → ℝ) :
    tubePartial id i p = Pi.single i 1 := by
  simp [tubePartial]

private lemma axial_flux_density :
    (Pi.single 0 1 : Fin 3 → ℝ) ⬝ᵥ (Pi.single 1 1 ⨯₃ Pi.single 2 1) = 1 := by
  simp [cross_apply, dotProduct, Pi.single_apply]

-- Known answer: the divergence of the identity field on ℝ³ is 3.
example (x : Fin 3 → ℝ) : vectorFieldDivergence id x = 3 := by
  simp [vectorFieldDivergence]

-- Known answer: the straight unit tube carrying ω = e₀ has strength 1 at every cross-section.
example (s : ℝ) : vortexTubeStrength (fun _ => Pi.single 0 1) id s = 1 := by
  simp only [vortexTubeStrength, tubePartial_id, axial_flux_density]
  rw [setIntegral_const]
  simp [measureReal_def, Real.volume_Icc_pi]

-- Non-vacuity: every hypothesis of the headline holds for the straight tube.
example :
    vortexTubeStrength (fun _ => Pi.single 0 1) id 0 =
      vortexTubeStrength (fun _ => Pi.single 0 1) id 1 :=
  helmholtz_vortex_tube_strength_eq (fun _ => Pi.single 0 1) id 0 1 univ univ zero_le_one
    isOpen_univ (subset_univ _) contDiff_id.contDiffOn isOpen_univ (mapsTo_univ _ _)
    contDiffOn_const
    (fun p _ => by simp [vectorFieldDivergence])
    (fun p _ _ => by simp [tubePartial_id, cross_apply, dotProduct, Fin.sum_univ_three])
    (fun p _ _ => by simp [tubePartial_id, cross_apply, dotProduct, Fin.sum_univ_three])

end Coelestis.ContinuumMechanics
