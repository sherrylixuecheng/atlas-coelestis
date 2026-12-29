import Coelestis.Elasticity.EshelbyEllipsoidBiPotentialQuartic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# EA-14 · Interior polynomial formulas for the centered-ball volume potentials

A ball of positive radius is the equal-semiaxis ellipsoid. Its open and
closed volume measures agree. Thus the actual Newtonian and radius volume
potentials of the ball are coordinate polynomials of degree at most two
and four on the open ball. These are the inner-volume formulas in the
centered-ball derivative decomposition for Eshelby (1957),
DOI 10.1098/rspa.1957.0133. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open LiebThirring MeasureTheory Metric MvPolynomial Set WithLp

namespace Coelestis.Elasticity

private abbrev Poly := MvPolynomial (Fin 3) ℝ

private theorem eshelby_equal_axis_level (R : ℝ) (x : Position) :
    eshelbyConfocalLevel (fun _ => R) (ofLp x) 0 = ‖x‖ ^ 2 / R ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖ofLp x i‖)]
  simp only [eshelbyConfocalLevel, add_zero, Finset.sum_div, Real.norm_eq_abs, sq_abs]

/-- Numerical equality of all semiaxes makes the closed ellipsoid the corresponding Euclidean ball. -/
theorem eshelby_equal_axis_ellipsoid_eq_closedBall (R : ℝ) (hR : 0 < R) :
    eshelbyEllipsoidRegion (fun _ => R) = closedBall (0 : Position) R := by
  ext x
  change eshelbyConfocalLevel (fun _ => R) (ofLp x) 0 ≤ 1 ↔ x ∈ closedBall (0 : Position) R
  rw [eshelby_equal_axis_level, div_le_iff₀ (sq_pos_of_pos hR), one_mul, mem_closedBall, dist_zero_right]
  exact sq_le_sq₀ (norm_nonneg _) hR.le

/-- The actual centered-ball potentials are quadratic and quartic in its open interior. -/
theorem eshelby_centered_ball_volume_polynomials (R : ℝ) (hR : 0 < R) :
    ∃ P Q : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ 2 ∧ Q.totalDegree ≤ 4 ∧
      ∀ x : Position, x ∈ ball (0 : Position) R →
        (4 * Real.pi)⁻¹ * (∫ y in ball (0 : Position) R, ‖x - y‖⁻¹) = eval (ofLp x) P ∧
        -(8 * Real.pi)⁻¹ * (∫ y in ball (0 : Position) R, ‖x - y‖) = eval (ofLp x) Q := by
  let a : Fin 3 → ℝ := fun _ => R
  have ha : ∀ i, 0 < a i := fun _ => hR
  let center := (1 / 4 : ℝ) * ∫ s in Ioi (0 : ℝ), eshelbyConfocalWeight a s
  let P : Poly := C center - C (1 / 2 : ℝ) * ∑ i : Fin 3, C (eshelbyEllipsoidShape a i) * X i ^ 2
  obtain ⟨Q, hQ, hΨ⟩ := eshelby_ellipsoid_bipotential_interior_quartic a ha
  have hVolEq : (volume : Measure Position) (closedBall (0 : Position) R) ≤
      (volume : Measure Position) (ball (0 : Position) R) :=
    (Measure.addHaar_closedBall_eq_addHaar_ball (volume : Measure Position) (0 : Position) R).le
  have hAE : ball (0 : Position) R =ᵐ[volume] closedBall 0 R :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall hVolEq measurableSet_ball.nullMeasurableSet
      (isCompact_closedBall (0 : Position) R).measure_ne_top
  have hMeasure : (volume : Measure Position).restrict (ball 0 R) =
      volume.restrict (eshelbyEllipsoidRegion a) := by
    rw [show eshelbyEllipsoidRegion a = closedBall 0 R from eshelby_equal_axis_ellipsoid_eq_closedBall R hR]
    exact Measure.restrict_congr_set hAE
  refine ⟨P, Q, ?_, hQ, ?_⟩
  · have hSum : (∑ i : Fin 3, C (eshelbyEllipsoidShape a i) * (X i : Poly) ^ 2).totalDegree ≤ 2 := by
      apply totalDegree_finsetSum_le
      intro i _
      exact (totalDegree_mul _ _).trans (by simp only [totalDegree_C, totalDegree_X_pow, zero_add, le_rfl])
    have hNeg : (-C (1 / 2 : ℝ) : Poly).totalDegree = 0 := by
      rw [← map_neg, totalDegree_C]
    unfold P
    rw [sub_eq_add_neg, ← neg_mul]
    refine (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))
    rwa [hNeg, zero_add]
  · intro x hx
    have hx' : ‖x‖ < R := mem_ball_zero_iff.mp hx
    have hLevel : eshelbyConfocalLevel a (ofLp x) 0 < 1 := by
      change eshelbyConfocalLevel (fun _ => R) (ofLp x) 0 < 1
      rw [eshelby_equal_axis_level, div_lt_iff₀ (sq_pos_of_pos hR), one_mul]
      exact (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hx'
    have hCut : eshelbyExteriorConfocalParameter a (ofLp x) = 0 :=
      (eshelby_confocal_parameter_continuousAt_of_level_le_one a (ofLp x) ha hLevel.le).1
    constructor
    · change (4 * Real.pi)⁻¹ * (∫ y, ‖x - y‖⁻¹ ∂volume.restrict (ball 0 R)) = _
      rw [hMeasure, ← eshelby_ellipsoid_confocal_eq_newtonian_volume a ha x]
      unfold eshelbyEllipsoidConfocalPotential
      rw [hCut]
      change eshelbyInteriorConfocalPotential a (ofLp x) = _
      rw [(eshelby_interior_confocal_quadratic a ha (ofLp x)).2]
      simp only [P, center, map_sub, map_mul, map_sum, map_pow, eval_C, eval_X]
    · change -(8 * Real.pi)⁻¹ * (∫ y, ‖x - y‖ ∂volume.restrict (ball 0 R)) = _
      rw [hMeasure]
      exact hΨ x hLevel

end Coelestis.Elasticity
