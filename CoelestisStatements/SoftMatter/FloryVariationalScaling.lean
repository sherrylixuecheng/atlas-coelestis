import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Flory equilibrium radius (PS-22)

In d spatial dimensions use aR²/N+bN²/Rᵈ for the trial free energy with
a,b,N,R positive and natural d>0. The unique positive minimizer
satisfies R^(d+2)=d b N³/(2a), yielding the exponent 3/(d+2) with the usual
Flory model. This does not establish a polymer scaling limit.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Exact stationary scale in the elastic-plus-excluded-volume trial energy. -/
theorem flory_stationary_radius (a b N R : ℝ) (d : ℕ)
    (ha : 0 < a) (hN : 0 < N) (hR : 0 < R) :
    deriv (fun x : ℝ => a * x ^ 2 / N + b * N ^ 2 / x ^ (d + 1)) R = 0 ↔
      R ^ (d + 3) = ((d + 1 : ℕ) : ℝ) * b * N ^ 3 / (2 * a) := by
  sorry

/-- In dimension D=d+1, the unique positive global minimizer scales as N^(3/(D+2)). -/
theorem flory_global_minimum (a b N : ℝ) (d : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hN : 0 < N) :
    let R := (((d + 1 : ℕ) : ℝ) * b * N ^ 3 / (2 * a)) ^ (((d + 3 : ℕ) : ℝ)⁻¹)
    let F := fun x : ℝ => a * x ^ 2 / N + b * N ^ 2 / x ^ (d + 1)
    0 < R ∧ ∀ x : ℝ, 0 < x → x ≠ R → F R < F x := by
  sorry

end Coelestis.SoftMatter
