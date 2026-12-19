import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# EC-25 · Marcus–Hush–Chidsey detailed balance

The reduction rate has a common prefactor and integrates a Gaussian with
positive reduced reorganisation energy against the occupied metal states of
a constant density of states. Here the dimensionless overpotential `η`
is positive for cathodic driving. The oxidation rate uses `−η` in this
formula. Reflection of the electronic energy
and the Fermi-factor identity show the forward-to-reverse Boltzmann factor.
Only the wide-band, symmetric single-step model is used.
-/
namespace Coelestis.Electrochemistry

open Real MeasureTheory

/-- Marcus–Hush–Chidsey reduction rate in thermal units, with cathodic-positive `η`. -/
noncomputable def mhcRate (A lam η : ℝ) : ℝ :=
  A * ∫ x : ℝ, exp (-(x - lam + η) ^ 2 / (4 * lam)) / (1 + exp x)

/-- Reflection of the integration variable produces detailed balance. -/
theorem mhc_detailed_balance (A : ℝ) {lam : ℝ} (hLam : 0 < lam) (η : ℝ) :
    mhcRate A lam η = exp η * mhcRate A lam (-η) := by
  sorry

end Coelestis.Electrochemistry
