import CoelestisStatements.CriticalPhenomena.WidomScaling
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# CP-10 · Widom scaling of the spontaneous magnetization from the positive-field side

At a zero-field cusp the signed magnetization of the positive-field branch
is the negative right field derivative of the singular free energy.
Widom homogeneity and field concavity at the reference temperature
`t = -1` imply that the right derivative exists on the entire ordered branch.
It scales exactly as `(-t)^β` times the reference amplitude.

Field-reflection symmetry then gives the opposite left derivative. A nonzero
reference amplitude rules out ordinary two-sided differentiability at zero
field. The homogeneity and reference concavity are model hypotheses.
-/

set_option autoImplicit false

open Set

namespace Coelestis.CriticalPhenomena

/-- The negative right field derivative at zero field. -/
noncomputable def widomRightFieldMagnetization (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  -derivWithin (f t) (Ioi 0) 0

/-- The right derivative exists and yields the Widom magnetization power law in the ordered phase. -/
theorem widom_rightFieldMagnetization_power_law {f : ℝ → ℝ → ℝ} {aT aH : ℝ}
    (haT : 0 < aT) (hConcave : ConcaveOn ℝ univ (f (-1)))
    (hHom : ∀ l : ℝ, 0 < l → ∀ t h : ℝ, f (l ^ aT * t) (l ^ aH * h) = l * f t h)
    {t : ℝ} (ht : t < 0) :
    HasDerivWithinAt (f t) (-((-t) ^ widomBeta aT aH *
      widomRightFieldMagnetization f (-1))) (Ioi 0) 0 ∧
    widomRightFieldMagnetization f t =
      (-t) ^ widomBeta aT aH * widomRightFieldMagnetization f (-1) := by
  sorry

/-- With even field dependence and nonzero reference magnetization, the left derivative has
the opposite sign to the right derivative, and the zero-field free energy has a cusp. -/
theorem widom_even_field_cusp_of_nonzero_magnetization {f : ℝ → ℝ → ℝ} {aT aH : ℝ}
    (haT : 0 < aT) (hConcave : ConcaveOn ℝ univ (f (-1)))
    (hHom : ∀ l : ℝ, 0 < l → ∀ t h : ℝ, f (l ^ aT * t) (l ^ aH * h) = l * f t h)
    {t : ℝ} (ht : t < 0) (hEven : (f t).Even)
    (hNonzero : widomRightFieldMagnetization f (-1) ≠ 0) :
    HasDerivWithinAt (f t) ((-t) ^ widomBeta aT aH *
      widomRightFieldMagnetization f (-1)) (Iio 0) 0 ∧
    ¬ DifferentiableAt ℝ (f t) 0 := by
  sorry

end Coelestis.CriticalPhenomena
