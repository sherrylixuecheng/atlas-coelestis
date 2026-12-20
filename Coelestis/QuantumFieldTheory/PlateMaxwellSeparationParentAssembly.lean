import Coelestis.QuantumFieldTheory.PlateMaxwellSeparation
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory
/-- QF-26 parent assembly: separated scalar equations and conducting-wall reduction. -/
theorem plate_maxwell_parent_assembly (q ω : ℝ) (E H : ℝ → Fin 3 → ℂ)
    (hFaraday : ∀ z, plateFourierCurl q E z = (Complex.I * (ω : ℂ)) • H z)
    (hAmpere : ∀ z, plateFourierCurl q H z = (-Complex.I * (ω : ℂ)) • E z) (a : ℝ)
    (hω : ω ≠ 0) :
    (deriv (deriv (fun x => E x 1)) a = ((q : ℂ)^2 - (ω : ℂ)^2) * E a 1 ∧
      deriv (deriv (fun x => H x 1)) a = ((q : ℂ)^2 - (ω : ℂ)^2) * H a 1) ∧
    (E a 0 = 0 ∧ E a 1 = 0 ↔ E a 1 = 0 ∧ deriv (fun x => H x 1) a = 0) := by
  exact ⟨plate_maxwell_scalar_equations q ω E H hFaraday hAmpere a,
    plate_maxwell_conductor_boundary q ω E H a hω (hAmpere a)⟩
end Coelestis.QuantumFieldTheory
