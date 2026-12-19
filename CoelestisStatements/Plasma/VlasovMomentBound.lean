import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Conditional velocity moment growth bound (PL-33)

For a positive m-th velocity moment M=Uᵐ, suppose differentiating the
transport equation has already given M′ ≤ m A Uᵐ⁻¹. This is the usual
moment differential inequality after Hölder, with a supplied uniform
field bound and with the conserved mass factor absorbed into A.
Cancel the positive chain-rule factor to obtain U′ ≤ A. An elementary
mean-value estimate gives M(t) ≤ (U(0)+At)ᵐ throughout the interval.
Derivation of the field bound from Poisson and the global classical
existence argument remain outside this result.
-/

set_option autoImplicit false

open Set

namespace Coelestis.Plasma

/-- A known bound on the rate of a velocity moment gives an explicit
polynomial bound once the positive moment root is differentiable. -/
theorem vlasov_moment_le_pow_of_rate
    (m : ℕ) (A T : ℝ) (U U' : ℝ → ℝ) (hm : m ≠ 0)
    (hU : ∀ t ∈ Icc 0 T, 0 < U t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt U (U' t) t)
    (hRate : ∀ t ∈ Icc 0 T, deriv (fun s ↦ U s ^ m) t ≤
      (m : ℝ) * A * U t ^ (m - 1))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    U t ^ m ≤ (U 0 + A * t) ^ m := by
  sorry

end Coelestis.Plasma
