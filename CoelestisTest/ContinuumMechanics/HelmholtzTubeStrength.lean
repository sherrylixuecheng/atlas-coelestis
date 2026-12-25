import Coelestis.ContinuumMechanics.HelmholtzTubeStrength

/-!
# FL-62 (part of FL-07) · Tests for Helmholtz's third vortex theorem (tube strength)

* Non-vacuity: the straight unit tube `Φ = id` over `[0, 1]³` with the constant axial vorticity
  `ω = e₀` satisfies every hypothesis of `helmholtz_vortex_tube_strength_eq` (C² map, C¹ field,
  zero divergence, vortex-surface side faces).
* Known answers: the strength of that tube is `1` at every cross-section, and the divergence of
  the identity field `ω(x) = x` is `3`.
* Non-degenerate witness: the oblique, widened tube `Φ(s, u, v) = s (1, 0, 1) + u (0, 2, 0) +
  v (0, 0, 1)`, whose cross-sections are tilted against the axis and have area element `2`,
  carrying the non-uniform vorticity `ω(x) = x₁ (1, 0, 1)`, which is divergence-free and
  tangent to the lateral faces, satisfies every hypothesis. Known answer: its area element
  `∂_uΦ × ∂_vΦ` is `(2, 0, 0)`.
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

/-- The oblique, widened tube `Φ(s, u, v) = s (1, 0, 1) + u (0, 2, 0) + v (0, 0, 1)`. -/
private noncomputable def obliqueTube : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (![1, 0, 1] : Fin 3 → ℝ) +
  (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (![0, 2, 0] : Fin 3 → ℝ) +
  (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (![0, 0, 1] : Fin 3 → ℝ)

/-- The non-uniform axial vorticity `ω(x) = x₁ (1, 0, 1)`. -/
private noncomputable def shearVorticity : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (![1, 0, 1] : Fin 3 → ℝ)

private lemma obliqueTube_partial_zero (p : Fin 3 → ℝ) :
    tubePartial obliqueTube 0 p = ![1, 0, 1] := by
  rw [tubePartial, ContinuousLinearMap.fderiv]
  simp [obliqueTube]

private lemma obliqueTube_partial_one (p : Fin 3 → ℝ) :
    tubePartial obliqueTube 1 p = ![0, 2, 0] := by
  rw [tubePartial, ContinuousLinearMap.fderiv]
  simp [obliqueTube]

private lemma obliqueTube_partial_two (p : Fin 3 → ℝ) :
    tubePartial obliqueTube 2 p = ![0, 0, 1] := by
  rw [tubePartial, ContinuousLinearMap.fderiv]
  simp [obliqueTube]

private lemma shearVorticity_divergence (x : Fin 3 → ℝ) :
    vectorFieldDivergence shearVorticity x = 0 := by
  simp only [vectorFieldDivergence, ContinuousLinearMap.fderiv]
  simp [shearVorticity, Fin.sum_univ_three]

-- Known answer: the area element of the oblique tube's cross-section is `(2, 0, 0)`.
example (p : Fin 3 → ℝ) :
    tubePartial obliqueTube 1 p ⨯₃ tubePartial obliqueTube 2 p = ![2, 0, 0] := by
  rw [obliqueTube_partial_one, obliqueTube_partial_two, cross_apply]
  simp

-- Non-vacuity, non-degenerate: an oblique, widened tube with non-uniform vorticity.
example :
    vortexTubeStrength shearVorticity obliqueTube 0 =
      vortexTubeStrength shearVorticity obliqueTube 1 :=
  helmholtz_vortex_tube_strength_eq shearVorticity obliqueTube 0 1 univ univ zero_le_one
    isOpen_univ (subset_univ _) obliqueTube.contDiff.contDiffOn isOpen_univ (mapsTo_univ _ _)
    shearVorticity.contDiff.contDiffOn
    (fun p _ => shearVorticity_divergence _)
    (fun p _ _ => by
      rw [obliqueTube_partial_zero, shearVorticity, ContinuousLinearMap.smulRight_apply,
        smul_dotProduct, dot_self_cross, smul_zero])
    (fun p _ _ => by
      rw [obliqueTube_partial_zero, shearVorticity, ContinuousLinearMap.smulRight_apply,
        smul_dotProduct, dot_self_cross, smul_zero])

end Coelestis.ContinuumMechanics
