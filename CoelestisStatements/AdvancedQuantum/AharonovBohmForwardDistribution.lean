import CoelestisStatements.AdvancedQuantum.AharonovBohmAbelScattering
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# QA-11 · Forward Abel distribution for Aharonov–Bohm scattering

Pair the two Abel ladders with opposite Fourier coefficients of a test function.
For absolutely summable coefficients, the limit contains a forward evaluation
term of weight cos(πα) − 1 and an antisymmetric ladder term of weight i sin(πα).
The zero mode belongs to the nonpositive ladder, as in the off-forward formula.
The scattering phase convention is the one used by that formula.
-/

set_option autoImplicit false

open Filter Complex
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- The Abel amplitude paired with a test in opposite-mode Fourier coordinates:
`u n` pairs with mode `-n` and `v n` with mode `n+1`. -/
noncomputable def abForwardPairing (α r : ℝ) (u v : ℕ → ℂ) : ℂ :=
  (∑' n : ℕ, (abPlanarCharacter α (-(n : ℤ)) - 1) * ((r : ℂ) ^ n * u n)) +
  (∑' n : ℕ, (abPlanarCharacter α (n + 1 : ℤ) - 1) * ((r : ℂ) ^ (n + 1) * v n))

/-- Abel convergence retains the forward evaluation on all tests with
absolutely summable Fourier coefficients, including tests supported at mode zero. -/
theorem ab_forward_pairing_limit {X : Type*} (F : Filter X)
    (α : ℝ) (hα : 0 ≤ α) (hα₁ : α ≤ 1) (r : X → ℝ) (u v : ℕ → ℂ)
    (hu : Summable (fun n => ‖u n‖)) (hv : Summable (fun n => ‖v n‖))
    (hr : ∀ᶠ x in F, 0 ≤ r x ∧ r x ≤ 1) (ht : Tendsto r F (𝓝 1)) :
    Tendsto (fun x => abForwardPairing α (r x) u v) F
      (𝓝 (((Real.cos (Real.pi * α) : ℂ) - 1) * ((∑' n, u n) + ∑' n, v n) +
        I * (Real.sin (Real.pi * α) : ℂ) * ((∑' n, v n) - ∑' n, u n))) := by sorry

end Coelestis.AdvancedQuantum
