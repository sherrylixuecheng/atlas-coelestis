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
  let phase := fun x : Fin n → ℝ => ∑ i, k i * x i
  let c : ℝ := -(∑ i, k i * a i) / (∑ i, lorenzSign i * k i ^ 2)
  let gauge := fun x => c * Real.sin (phase x)
  let transformed := fun i x => a i * Real.cos (phase x) + lorenzSign i * lorenzPartial gauge x i
  have hPhase (x : Fin n → ℝ) (i : Fin n) :
      HasDerivAt (fun t : ℝ => phase (x + t • Pi.single i 1)) (k i) 0 := by
    have hLine (t : ℝ) : phase (x + t • Pi.single i 1) = phase x + k i * t := by
      simp only [phase, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib]
      congr 1
      rw [sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    simp_rw [hLine]
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (k i)).const_add (phase x))
  have hGauge (x : Fin n → ℝ) (i : Fin n) :
      lorenzPartial gauge x i = c * (Real.cos (phase x) * k i) := by
    simpa only [lorenzPartial, gauge, zero_smul, add_zero] using
      (((hPhase x i).sin).const_mul c).deriv
  have hMode (i : Fin n) :
      transformed i = fun x => (a i + lorenzSign i * c * k i) * Real.cos (phase x) := by
    funext x
    simp only [transformed, hGauge]
    ring
  change ∀ x, ∑ i, lorenzPartial (transformed i) x i = 0
  intro x
  have hDiv (i : Fin n) :
      lorenzPartial (transformed i) x i =
        (-Real.sin (phase x)) * (k i * a i + c * (lorenzSign i * k i ^ 2)) := by
    rw [hMode]
    have h := (((hPhase x i).cos).const_mul (a i + lorenzSign i * c * k i)).deriv
    simp only [zero_smul, add_zero] at h
    rw [lorenzPartial, h]
    ring
  simp_rw [hDiv]
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  have hCancel : (∑ i, k i * a i) + c * (∑ i, lorenzSign i * k i ^ 2) = 0 := by
    dsimp [c]
    field_simp
    ring
  rw [hCancel, mul_zero]

end Coelestis.Electromagnetism
