import Coelestis.Plasma.LorentzianVolterraDecayAssembly

/-!
# PL-08 · Conditional Landau bridge for the Lorentzian mode

This bridge isolates the exact point at which the restricted kinetic reduction
implies a damping envelope.  It assumes the real density has already been
reduced to the Lorentzian Volterra equation.  The reduction from a general
Vlasov--Poisson perturbation, and the extension beyond the Lorentzian profile,
remain outside this theorem.

The conditional implication is the classical Lorentzian calculation associated
with Landau's dispersion analysis (Landau, *Oscillations in an Electron Plasma*,
1965) and Mouhot--Villani, *On Landau damping*, Acta Math. 207 (2011),
29--201, https://doi.org/10.1007/s11511-011-0068-6.
-/
set_option autoImplicit false
namespace Coelestis.Plasma

/-- A real Lorentzian Volterra density has the conditional Landau damping
    envelope on nonnegative times. -/
theorem landau_damping_bound_of_lorentzian_volterra
    (E : ℝ → ℝ) (a ω C : ℝ) (hE : Continuous E)
    (ha : 0 < a)
    (hEq : ∀ t : ℝ, Real.exp (a * t) * E t =
      C - ω ^ 2 * (∫ s in 0..t, ∫ r in 0..s, Real.exp (a * r) * E r))
    {t : ℝ} (ht : 0 ≤ t) :
    |E t| ≤ Real.exp (-a * t) * |C| := by
  have h := (lorentzian_response_eq_and_bound E a ω C hE hEq t).2
  exact h

end Coelestis.Plasma
