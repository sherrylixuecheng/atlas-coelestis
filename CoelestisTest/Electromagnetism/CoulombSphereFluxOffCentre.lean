import Coelestis.Electromagnetism.CoulombSphereFluxOffCentre

/-! Tests for the sphere flux with the charge anywhere off the sphere (EL-02, EL-47).

1. Non-vacuity: a charge at `e₀/2` inside the unit sphere and a charge at `2 e₀` outside it
   satisfy the hypotheses.
2. Known answers: the inside flux is `q/ε` as for the centred sphere (EL-47), and the outside flux
   is `0`.
-/

namespace CoelestisTest.Electromagnetism.SphereFluxOffCentreTest

open Coelestis.Electromagnetism

private noncomputable def e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

private theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]

example (q : ℝ) : sphereCoulombFlux q 1 1 ((1 / 2 : ℝ) • e0) = q := by
  have h := sphereCoulombFlux_inside (q := q) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (r₀ := (1 / 2 : ℝ) • e0) (by rw [norm_smul, norm_e0]; norm_num)
  simpa using h

example (q : ℝ) : sphereCoulombFlux q 1 1 ((2 : ℝ) • e0) = 0 :=
  sphereCoulombFlux_outside (by norm_num) (by norm_num) (by rw [norm_smul, norm_e0]; norm_num)

end CoelestisTest.Electromagnetism.SphereFluxOffCentreTest

-- ==== appended: R-EL02 (Claude Opus 5.5 medium, 2026-12-26) ====

namespace CoelestisTest.Electromagnetism.RadialSurfaceFluxTest

open Coelestis.Electromagnetism Matrix


/-- Known answer: the north pole direction is `(0, 0, 1)`. -/
example : sphDir 0 0 = ![0, 0, 1] := by
  simp [sphDir]

/-- Known answer: at `(0, 0, 2)` the field `x/|x|³` is `(0, 0, 1/4)`. -/
example : coulombField3 ![0, 0, 2] = ![0, 0, 1 / 4] := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ext i
  fin_cases i <;> norm_num [coulombField3, dotProduct, Fin.sum_univ_three, h4]

/-- Non-vacuity, non-spherical surface: `h = 2 + sin θ cos φ` is `C¹` and positive, flux `4π`. -/
example : radialSurfaceFlux (fun θ φ => 2 + Real.sin θ * Real.cos φ) = 4 * Real.pi := by
  refine radialSurfaceFlux_eq ?_ fun θ φ => ?_
  · exact contDiff_const.add ((Real.contDiff_sin.comp contDiff_fst).mul
      (Real.contDiff_cos.comp contDiff_snd))
  · nlinarith [Real.neg_one_le_sin θ, Real.sin_le_one θ, Real.neg_one_le_cos φ,
      Real.cos_le_one φ, mul_nonneg (sub_nonneg.2 (Real.sin_le_one θ))
        (sub_nonneg.2 (Real.neg_one_le_cos φ)),
      mul_nonneg (sub_nonneg.2 (Real.neg_one_le_sin θ)) (sub_nonneg.2 (Real.cos_le_one φ))]

/-- Non-vacuity of the closed-surface form: the ellipsoid-like radius `g(x) = 2 + x₀` is `C¹`
and positive on the unit sphere. -/
example : radialSurfaceFlux (fun θ φ => (fun x : Fin 3 → ℝ => 2 + x 0) (sphDir θ φ)) =
    4 * Real.pi := by
  refine starSurfaceFlux_eq (g := fun x : Fin 3 → ℝ => 2 + x 0)
    (by fun_prop) fun x hx => ?_
  simp only [dotProduct, Fin.sum_univ_three] at hx
  show 0 < 2 + x 0
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 0 + 1)]

/-- SI form with `q = 2`, `ε = 1`: the unit sphere `h = 1` carries flux `q/ε = 2`. -/
example : 2 / (4 * Real.pi * 1) * radialSurfaceFlux (fun _ _ => 1) = 2 / 1 :=
  radialSurfaceFlux_SI contDiff_const (fun _ _ => one_pos) 2 1 one_pos

end CoelestisTest.Electromagnetism.RadialSurfaceFluxTest
