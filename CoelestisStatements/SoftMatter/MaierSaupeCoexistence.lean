import Mathlib

/-!
# PS-14 · Coexistence criterion for the uniaxial Maier–Saupe free energy

Use the molecular field x = a S and inverse coupling b = 1/(2a).
For log Z(x) = x² R(x), the free energy is x²(b − R(x)).
The positive isotropic cubic coefficient pushes the maximum of R away
from zero. The angular bound P₂ ≤ 1 gives the tail cutoff x = 10.
For a continuous extension R with R(0)=1/10 and R'(0)=1/105, prove
global coexistence and a uniform separation of ordered minimizers from
the isotropic state on the prolate branch. Deriving the removable
singularity and derivative from the continuum integral is a separate step.
-/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
namespace Coelestis.SoftMatter

noncomputable def maierSaupeAngularZ (x : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, Real.exp (x * ((3 * u ^ 2 - 1) / 2)) / 2

/-- Upper envelope from the actual orientational integral. -/
theorem maierSaupe_logZ_le (x : ℝ) (hx : 0 ≤ x) :
    Real.log (maierSaupeAngularZ x) ≤ x := by
  sorry

/-- At the critical inverse coupling the two global minima have equal
energy. Above it the isotropic state is strictly preferred; below it
all states between zero and the selected minimizer lose to that
minimizer. Here x is a molecular field, not the order parameter itself. -/
theorem maierSaupe_prolate_coexistence (R : ℝ → ℝ) (hc : Continuous R)
    (hr : ∀ x, 0 ≤ x → Real.log (maierSaupeAngularZ x) = x ^ 2 * R x)
    (h0 : R 0 = 1 / 10) (hd : HasDerivAt R (1 / 105) 0) :
    let F := fun b x : ℝ => b * x ^ 2 - Real.log (maierSaupeAngularZ x)
    ∃ b y : ℝ, 1 / 10 < b ∧ 0 < y ∧ F b 0 = 0 ∧ F b y = 0 ∧
      (∀ x, 0 ≤ x → 0 ≤ F b x) ∧
      (∀ c, b < c → ∀ x, 0 < x → 0 < F c x) ∧
      (∀ c, c < b → ∀ x ∈ Ico 0 y, F c y < F c x) := by
  sorry

end Coelestis.SoftMatter
