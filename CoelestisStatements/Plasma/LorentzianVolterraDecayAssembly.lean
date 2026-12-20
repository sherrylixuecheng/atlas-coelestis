import CoelestisStatements.Plasma.LorentzianVolterraResponse
set_option autoImplicit false
namespace Coelestis.Plasma
 theorem lorentzian_response_eq_and_bound
    (E : ℝ → ℝ) (a ω C : ℝ) (hE : Continuous E)
    (hEq : ∀ t : ℝ, Real.exp (a * t) * E t =
      C - ω ^ 2 * (∫ s in 0..t, ∫ r in 0..s, Real.exp (a * r) * E r)) (t : ℝ) :
    E t = Real.exp (-a * t) * (C * Real.cos (ω * t)) ∧
      |E t| ≤ Real.exp (-a * t) * |C| := by sorry
end Coelestis.Plasma
