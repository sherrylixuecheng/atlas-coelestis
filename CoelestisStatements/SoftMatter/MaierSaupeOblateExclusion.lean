import CoelestisStatements.SoftMatter.MaierSaupeContinuumCoexistence
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# PS-14 · Oblate exclusion in the signed uniaxial field problem

Integration of the derivative of u P₂(u)^(n+1) gives a recurrence for
the angular moments. The mean is zero and every higher odd moment is
strictly positive. In the integrated exponential series, the even terms
agree at opposite fields, while the odd terms favor the prolate field.
Thus at fixed field magnitude the prolate free energy is strictly lower.
At the existing continuum coexistence coupling the scalar minimizers
remain global over all real fields. The full biaxial tensor problem is
outside this result.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open Filter MeasureTheory Set

/-- Uniform polar-cosine moment of the angular quadrupole. -/
noncomputable def maierSaupePolarMoment (n : ℕ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, ((3 * u ^ 2 - 1) / 2) ^ n / 2

/-- The integrated derivative of u P₂^(n+1) gives the moment recurrence. -/
theorem maierSaupe_polar_moment_recurrence (n : ℕ) :
    (2 * ((n : ℝ) + 1) + 1) * maierSaupePolarMoment (n + 1) +
      ((n : ℝ) + 1) * maierSaupePolarMoment n = 1 := by
  sorry

private theorem maierSaupe_polar_first_moment : maierSaupePolarMoment 1 = 0 := by
  sorry

/-- All odd moments are nonnegative. From the third moment onward they are positive. -/
theorem maierSaupe_polar_odd_moment (m : ℕ) :
    0 ≤ maierSaupePolarMoment (2 * m + 1) ∧
      (0 < m → 0 < maierSaupePolarMoment (2 * m + 1)) := by
  sorry

private theorem maierSaupe_angular_exp_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / n.factorial * maierSaupePolarMoment n) (maierSaupeAngularZ x) := by
  sorry

/-- With positive field magnitude, the prolate partition function strictly exceeds the oblate one. -/
theorem maierSaupe_angularZ_neg_lt (x : ℝ) (hx : 0 < x) :
    maierSaupeAngularZ (-x) < maierSaupeAngularZ x := by
  sorry

private theorem maierSaupe_angularZ_pos_of_field (x : ℝ) : 0 < maierSaupeAngularZ x := by
  sorry

/-- Every negative field has strictly higher free energy than its positive reflection. -/
theorem maierSaupe_oblate_field_energy_gt (b x : ℝ) (hx : x < 0) :
    b * (-x) ^ 2 - Real.log (maierSaupeAngularZ (-x)) <
      b * x ^ 2 - Real.log (maierSaupeAngularZ x) := by
  sorry

/-- Coexistence is global over signed uniaxial fields, and no negative field minimizes there. -/
theorem maierSaupe_signed_uniaxial_coexistence :
    let F := fun b x : ℝ => b * x ^ 2 - Real.log (maierSaupeAngularZ x)
    ∃ b y : ℝ, 1 / 10 < b ∧ 0 < y ∧ F b 0 = 0 ∧ F b y = 0 ∧
      (∀ x, 0 ≤ F b x) ∧ (∀ x < 0, 0 < F b x) := by
  sorry

end Coelestis.SoftMatter
