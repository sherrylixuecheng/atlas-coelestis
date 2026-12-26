import Coelestis.QuantumInformation.ExtendedRelativeEntropy

/-!
On the compatible branch the extended value is the real one; the counterexample value is `log 2`.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation
open ContinuousLinearMap

/-- Equal arguments always have compatible support, so the value is real. -/
example (ρ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    extendedRelativeEntropy ρ ρ = ((quantumRelativeEntropy ρ ρ : ℝ) : EReal) :=
  if_pos (le_refl _)

/-- The scalar counterexample is strict. -/
example : ¬ (1 * (Real.log 1 - Real.log (2⁻¹ * 1 + 2⁻¹ * 0)) ≤
    2⁻¹ * (1 * (Real.log 1 - Real.log 1)) + 2⁻¹ * (1 * (Real.log 1 - Real.log 0))) :=
  not_le.mpr diagonal_support_defect

end Coelestis.QuantumInformation.Test
