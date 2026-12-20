import Coelestis.Nonequilibrium.NetworkCurrentPathMoments
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# NE-16 · Corrected current moments under a Poisson clock

A stationary discrete transition kernel with zero conditional current drift has a
centered accumulated current. Mixing the finite path sums over an independent
Poisson count gives a first moment of zero and a second moment equal to the
clock mean times the stationary one-step second moment. The series converge
also at a zero clock mean. This treats the corrected current at a fixed horizon.
-/

set_option autoImplicit false
open scoped NNReal

namespace Coelestis.Nonequilibrium

/-- Exact mixed moments of the centered current under Poisson sampling. -/
theorem network_poisson_clock_corrected_moments {V : Type*} [Fintype V]
    (P : V → V → ℝ) (π : V → ℝ) (d : V → V → ℝ)
    (hrow : ∀ i, (∑ j, P i j) = 1)
    (hstat : ∀ j, (∑ i, π i * P i j) = π j)
    (hcenter : ∀ i, (∑ j, P i j * d i j) = 0) (r : ℝ≥0) :
    HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure r).real {n} *
      networkPathExpectation P π d n (fun _ s => s)) 0 ∧
    HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure r).real {n} *
      networkPathExpectation P π d n (fun _ s => s ^ 2))
      ((r : ℝ) * ∑ i, π i * ∑ j, P i j * d i j ^ 2) := by
  have hcount : HasSum (fun n : ℕ =>
      (ProbabilityTheory.poissonMeasure r).real {n} * (n : ℝ)) (r : ℝ) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
    have hshift := (ProbabilityTheory.hasSum_one_poissonMeasure r).mul_right (r : ℝ)
    rw [one_mul] at hshift
    convert hshift using 1
    funext n
    rw [ProbabilityTheory.poissonMeasure_real_singleton, pow_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    have hsucc : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hsucc, hfac]
  have hfirst (n : ℕ) : networkPathExpectation P π d n (fun _ s => s) = 0 :=
    (network_path_corrected_moments P π d hrow hstat hcenter n).1
  have hsecond (n : ℕ) : networkPathExpectation P π d n (fun _ s => s ^ 2) =
      (n : ℝ) * ∑ i, π i * ∑ j, P i j * d i j ^ 2 :=
    (network_path_corrected_moments P π d hrow hstat hcenter n).2
  constructor
  · simp only [hfirst, mul_zero, hasSum_zero]
  · simpa only [hsecond, mul_assoc] using
      hcount.mul_right (∑ i, π i * ∑ j, P i j * d i j ^ 2)

end Coelestis.Nonequilibrium
