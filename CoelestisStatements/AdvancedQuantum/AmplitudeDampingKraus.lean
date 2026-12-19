import CsdLean4.LF6.AmplitudeDamping
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Kraus operators of the qubit amplitude-damping map (QA-36)

For non-negative elapsed decay, the imported qubit map admits two explicit
Kraus operators, with probability transferred into the ground level. Their
adjoint products sum to identity. This supplies the operator-sum structure
underlying complete positivity for the given map.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open Matrix

/-- The imported formula is the two-Kraus amplitude-damping map with a normalized operator sum. -/
theorem amplitude_damping_has_kraus (γ t : ℝ) (hRateTime : 0 ≤ γ * t) :
    let e := Real.exp (-(γ * t) / 2)
    let s := Real.sqrt (1 - Real.exp (-(γ * t)))
    let K₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (e : ℂ)]
    let K₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, (s : ℂ); 0, 0]
    (∀ ρ, CSD.LF6.dampingChannel γ t ρ = K₀ * ρ * K₀ᴴ + K₁ * ρ * K₁ᴴ) ∧
      K₀ᴴ * K₀ + K₁ᴴ * K₁ = 1 := by
  sorry

end Coelestis.AdvancedQuantum
