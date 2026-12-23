import CoelestisStatements.SoftMatter.MaierSaupeAngularMoments
import CoelestisStatements.SoftMatter.MaierSaupeCoexistence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# PS-14 · Prolate coexistence from the continuum angular integral

A uniform fourth-order exponential remainder can be integrated over the
isotropic angular measure. Its first three moments fix the quadratic and
cubic terms. A logarithm remainder estimate then resolves the singularity
in log Z(x) / x² at zero and gives its positive derivative. The prolate
coexistence theorem applies to this actual quotient. The state space is
the nonnegative uniaxial molecular field.
-/

set_option autoImplicit false
open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace Coelestis.SoftMatter

private noncomputable def p₂ (u : ℝ) : ℝ := (3 * u ^ 2 - 1) / 2

/-- Uniform expansion of the continuum angular partition function through cubic order. -/
theorem maierSaupe_angular_cubic_bound (x : ℝ) (hx : |x| ≤ 1) :
    |maierSaupeAngularZ x - (1 + x ^ 2 / 10 + x ^ 3 / 105)| ≤ |x| ^ 4 := by
  sorry

/-- Removable extension of the logarithmic partition function divided by x². -/
noncomputable def maierSaupeLogQuotient (x : ℝ) : ℝ :=
  if x = 0 then 1 / 10 else Real.log (maierSaupeAngularZ x) / x ^ 2

/-- The angular partition integral fixes the derivative at the removable singularity. -/
theorem maierSaupe_logQuotient_derivative :
    HasDerivAt maierSaupeLogQuotient (1 / 105) 0 := by
  sorry

/-- Coexistence and a jump on the nonnegative uniaxial continuum branch. -/
theorem maierSaupe_continuum_prolate_coexistence :
    let F := fun b x : ℝ => b * x ^ 2 - Real.log (maierSaupeAngularZ x)
    ∃ b y : ℝ, 1 / 10 < b ∧ 0 < y ∧ F b 0 = 0 ∧ F b y = 0 ∧
      (∀ x, 0 ≤ x → 0 ≤ F b x) ∧
      (∀ c, b < c → ∀ x, 0 < x → 0 < F c x) ∧
      (∀ c, c < b → ∀ x ∈ Ico 0 y, F c y < F c x) := by
  sorry

end Coelestis.SoftMatter
