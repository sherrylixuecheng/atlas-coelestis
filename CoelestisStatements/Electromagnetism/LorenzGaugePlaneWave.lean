import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

/-!
# Lorenz gauge for a non-null Fourier mode (EL-46)

Write a contravariant real potential mode as Aμ = aμ cos(k·x). In mostly-plus
flat coordinates, its divergence is proportional to k·a. The gradient of
χ = −(k·a)/k² sin(k·x) removes its longitudinal component when k² ≠ 0.
The statement checks the coordinate derivatives of the transformed potential.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Finset

/-- Coordinate partial derivative along a unit coordinate line. -/
noncomputable def lorenzPartial {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  deriv (fun t : ℝ => f (x + t • Pi.single i 1)) 0

/-- Diagonal inverse Minkowski metric in the mostly-plus convention. -/
def lorenzSign {n : ℕ} (i : Fin n) : ℝ := if i.val = 0 then -1 else 1

/-- Every non-null real Fourier mode admits a sinusoidal Lorenz gauge correction. -/
theorem lorenz_gauge_nonnul_mode {n : ℕ} (k a : Fin n → ℝ)
    (hNonNull : (∑ i, lorenzSign i * k i ^ 2) ≠ 0) :
    let phase := fun x : Fin n → ℝ => ∑ i, k i * x i
    let gauge := fun x => (-(∑ i, k i * a i) / (∑ i, lorenzSign i * k i ^ 2)) *
      Real.sin (phase x)
    let transformed := fun i x => a i * Real.cos (phase x) + lorenzSign i * lorenzPartial gauge x i
    ∀ x, ∑ i, lorenzPartial (transformed i) x i = 0 := by
  sorry

end Coelestis.Electromagnetism
