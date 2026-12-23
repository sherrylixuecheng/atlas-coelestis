import Coelestis.ClassicalMechanics.RestrictedThreeBody

/-!
# CM-27 · Tests for the circular restricted three-body problem

* Non-vacuity of the Jacobi theorem: the body at rest at `L₄ = (1/2 − μ, √3/2)` satisfies all
  hypotheses of `crtbp_jacobi_const` on `I = ℝ` together.
* Known answers: with no potential terms, `crtbpLinMatrix 0 0 0` has characteristic polynomial
  `λ⁴ + 4λ²`; `L₄` is spectrally stable for `μ = 1/100` (Earth–Moon order) and not for equal
  masses `μ = 1/2`; `μ = 1/100` lies below the threshold `(1 − √(23/27))/2`.
* Non-vacuity of the collinear theorems: for equal masses `μ = 1/2`, the midpoint `x = 0` is
  an axis equilibrium (`L₁`), with `Ω_xx = 17`, `Ω_yy = −7`; it is linearly unstable.
-/

namespace Coelestis.ClassicalMechanics.Test

open Coelestis.ClassicalMechanics Polynomial

private lemma sqrt3_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The body at rest at `L₄` has constant Jacobi integral (direct use of the theorem). -/
example (μ s t : ℝ) :
    crtbpJacobi μ ((fun _ : ℝ => 1 / 2 - μ) s) ((fun _ : ℝ => Real.sqrt 3 / 2) s) 0 0 =
      crtbpJacobi μ ((fun _ : ℝ => 1 / 2 - μ) t) ((fun _ : ℝ => Real.sqrt 3 / 2) t) 0 0 := by
  obtain ⟨hX, hY⟩ := crtbp_triangular_equilibrium μ _ sqrt3_sq
  have hne : Real.sqrt 3 / 2 ≠ 0 := by positivity
  exact crtbp_jacobi_const μ Set.univ isOpen_univ isPreconnected_univ
    (fun _ => 1 / 2 - μ) (fun _ => Real.sqrt 3 / 2) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun t _ => hasDerivAt_const t _) (fun t _ => hasDerivAt_const t _)
    (fun t _ => hasDerivAt_const t _) (fun t _ => hasDerivAt_const t _)
    (fun _ _ h => hne (Prod.ext_iff.1 h).2) (fun _ _ h => hne (Prod.ext_iff.1 h).2)
    (fun _ _ => by rw [hX]; ring) (fun _ _ => by rw [hY]; ring)
    (Set.mem_univ s) (Set.mem_univ t)

/-- Known answer: without potential terms the characteristic polynomial is `λ⁴ + 4λ²`. -/
example : (crtbpLinMatrix 0 0 0).charpoly = X ^ 4 + C 4 * X ^ 2 := by
  rw [crtbpLinMatrix_charpoly]; simp

/-- Known answer: `L₄` is spectrally stable for `μ = 1/100`. -/
example : crtbpSpectrallyStable (crtbpLinearization (1 / 100) (1 / 2 - 1 / 100) (Real.sqrt 3 / 2)) :=
  (crtbp_triangular_stable_iff _ _ sqrt3_sq (by norm_num) (by norm_num)).2 (by norm_num)

/-- Known answer: `L₄` is not spectrally stable for equal masses `μ = 1/2`. -/
example : ¬ crtbpSpectrallyStable (crtbpLinearization (1 / 2) (1 / 2 - 1 / 2) (Real.sqrt 3 / 2)) :=
  fun h => absurd ((crtbp_triangular_stable_iff _ _ sqrt3_sq (by norm_num) (by norm_num)).1 h)
    (by norm_num)

/-- Known answer: `μ = 1/100` is below Routh's threshold `(1 − √(23/27))/2`. -/
example : (1 / 100 : ℝ) < (1 - Real.sqrt (23 / 27)) / 2 :=
  (crtbp_routh_threshold _ (by norm_num)).1 (by norm_num)

private lemma r_half : crtbpR₁ (1 / 2) 0 0 = 1 / 2 ∧ crtbpR₂ (1 / 2) 0 0 = 1 / 2 := by
  have h : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor
  · unfold crtbpR₁; rw [show ((0 : ℝ) + 1 / 2) ^ 2 + 0 ^ 2 = 1 / 4 by norm_num, h]
  · unfold crtbpR₂; rw [show ((0 : ℝ) - 1 + 1 / 2) ^ 2 + 0 ^ 2 = 1 / 4 by norm_num, h]

/-- Equal masses: the midpoint is an axis equilibrium (`L₁`). -/
private lemma midpoint_equilibrium : crtbpPotentialX (1 / 2) 0 0 = 0 := by
  unfold crtbpPotentialX; rw [r_half.1, r_half.2]; norm_num

/-- Known answer: at the equal-mass `L₁`, `Ω_xx = 17` and `Ω_yy = −7`. -/
example : crtbpPotentialXX (1 / 2) 0 0 = 17 ∧ crtbpPotentialYY (1 / 2) 0 0 = -7 := by
  unfold crtbpPotentialXX crtbpPotentialYY; rw [r_half.1, r_half.2]; norm_num

/-- Non-vacuity: the equal-mass `L₁` satisfies the hypotheses of the instability theorem. -/
example : ∃ ν : ℝ, 0 < ν ∧ (crtbpLinearization (1 / 2) 0 0).charpoly.IsRoot ν :=
  crtbp_collinear_unstable _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    midpoint_equilibrium

end Coelestis.ClassicalMechanics.Test
