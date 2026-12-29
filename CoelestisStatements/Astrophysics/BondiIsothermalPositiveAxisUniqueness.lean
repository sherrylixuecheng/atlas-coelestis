import CoelestisStatements.Astrophysics.BondiIsothermalClassicalGlobal

/-!
# AC-16 · Uniqueness of the selected isothermal Bondi flow on positive radii

Positive-radius mass conservation with the critical flux determines density
from speed. Substituting this expression in the Bernoulli equation reduces
the physical fields to the selected isothermal Mach root, which is unique
at each positive radius. The previously constructed flow supplies existence.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

/-- The inward-accelerating branch crosses the sound speed at the sonic radius. -/
def IsBondiIsothermalTransonic (p : BondiPhysicalParameters) (v : ℝ → ℝ) : Prop :=
  (∀ r, 0 < r → r < p.sonicRadius → p.c < v r) ∧
  v p.sonicRadius = p.c ∧
  (∀ r, p.sonicRadius < r → v r < p.c)

/-- The selected isothermal Bondi solution exists and any other solution on
the same branch has the same density and speed on the positive radius axis. -/
theorem bondi_isothermal_positive_axis_exists_unique (p : BondiPhysicalParameters) :
    ∃ S : BondiGlobalSolution p,
      IsBondiIsothermalTransonic p S.v ∧
      (∀ r > 0, DifferentiableAt ℝ S.ρ r ∧ HasDerivAt S.v (S.vPrime r) r) ∧
      ∀ T : BondiGlobalSolution p, IsBondiIsothermalTransonic p T.v →
        Set.EqOn T.ρ S.ρ (Set.Ioi 0) ∧ Set.EqOn T.v S.v (Set.Ioi 0) := by
  sorry

end Coelestis.Astrophysics
