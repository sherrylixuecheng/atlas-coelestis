import CoelestisStatements.ClassicalMechanics.KAMQuadraticRecurrence

/-!
# CM-14 · Decay of Newton corrections

The quadratic majorant controls the total correction budget.  This small
assembly step records the pointwise consequence needed when passing from the
formal Newton iterates to a limiting correction sequence.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

/-- Absolutely summable Newton corrections converge pointwise to zero. -/
theorem kam_newton_correction_tendsto_zero
    (d : ℕ → ℝ) (hd : Summable (fun n => |d n|)) :
    Tendsto d atTop (𝓝 0) := by
  have hdn : Summable d := by
    apply summable_of_norm
    simpa [Real.norm_eq_abs] using hd
  exact hdn.tendsto_zero

end Coelestis.ClassicalMechanics
