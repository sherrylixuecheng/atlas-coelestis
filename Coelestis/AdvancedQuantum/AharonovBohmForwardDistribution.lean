import Coelestis.AdvancedQuantum.AharonovBohmAbelScattering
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
        I * (Real.sin (Real.pi * α) : ℂ) * ((∑' n, v n) - ∑' n, u n))) := by
  have hMinus (n : ℕ) : abPlanarCharacter α (-(n : ℤ)) =
      Complex.exp (-(↑(Real.pi * α) : ℂ) * I) := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    unfold abPlanarCharacter
    push_cast
    rw [abs_of_nonpos (show -(n : ℝ) ≤ 0 by linarith),
      abs_of_nonpos (show -(n : ℝ) - α ≤ 0 by linarith)]
    congr 1
    push_cast
    ring
  have hPlus (n : ℕ) : abPlanarCharacter α (n + 1 : ℤ) =
      Complex.exp ((↑(Real.pi * α) : ℂ) * I) := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    unfold abPlanarCharacter
    push_cast
    rw [abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by linarith),
      abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 - α by linarith)]
    congr 1
    push_cast
    ring
  have hcast : Tendsto (fun x => (r x : ℂ)) F (𝓝 1) := by
    exact (Complex.continuous_ofReal.tendsto' (1 : ℝ) 1 (by simp)).comp ht
  have hLadder (w : ℕ → ℂ) (hw : Summable (fun n => ‖w n‖)) (k : ℕ → ℕ) :
      Tendsto (fun x => ∑' n, (r x : ℂ) ^ k n * w n) F (𝓝 (∑' n, w n)) := by
    refine tendsto_tsum_of_dominated_convergence hw (fun n => ?_) ?_
    · simpa using (hcast.pow (k n)).mul_const (w n)
    · filter_upwards [hr] with x hx n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)
  have h := ((hLadder u hu id).const_mul
    (Complex.exp (-(↑(Real.pi * α) : ℂ) * I) - 1)).add
    ((hLadder v hv Nat.succ).const_mul
      (Complex.exp ((↑(Real.pi * α) : ℂ) * I) - 1))
  have hValue :
      (Complex.exp (-(↑(Real.pi * α) : ℂ) * I) - 1) * (∑' n, u n) +
        (Complex.exp ((↑(Real.pi * α) : ℂ) * I) - 1) * (∑' n, v n) =
      ((Real.cos (Real.pi * α) : ℂ) - 1) * ((∑' n, u n) + ∑' n, v n) +
        I * (Real.sin (Real.pi * α) : ℂ) * ((∑' n, v n) - ∑' n, u n) := by
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [← hValue]
  simpa only [abForwardPairing, hMinus, hPlus, tsum_mul_left, id_eq, Nat.succ_eq_add_one] using h

end Coelestis.AdvancedQuantum
