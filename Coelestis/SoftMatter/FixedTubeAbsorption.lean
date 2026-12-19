import Mathlib

/-!
# Absorbing nearest-neighbor dynamics in a fixed tube (extends PS-11)

The mean absorption time of a symmetric nearest-neighbor walk with mean
holding time δ obeys a discrete Poisson equation on the interior of a finite
interval, with zero values at the two absorbing ends. We take this
first-step recurrence as the stochastic-model input and prove existence and
uniqueness of its solution. At the midpoint of a tube with N steps to either
end, Rouse holding time proportional to N gives cubic disengagement time.
This setting omits tube motion and contour-length fluctuations.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- First-step equation for the mean absorption time on the sites 0 through m. -/
def IsTubeExitMean (m : ℕ) (δ : ℝ) (u : ℕ → ℝ) : Prop :=
  u 0 = 0 ∧ u m = 0 ∧
    ∀ k : ℕ, k + 2 ≤ m → u (k + 2) = 2 * u (k + 1) - u k - 2 * δ

/-- The unique interior solution is the quadratic δ i (m-i). -/
theorem tubeExitMean_iff (m : ℕ) (hm : 0 < m) (δ : ℝ) (u : ℕ → ℝ) :
    IsTubeExitMean m δ u ↔
      ∀ i : ℕ, i ≤ m → u i = δ * (i : ℝ) * ((m : ℝ) - i) := by
  constructor
  · rintro ⟨hzero, hend, hstep⟩
    let c : ℝ := u 1 - δ * ((m : ℝ) - 1)
    have formula (i : ℕ) (hi : i ≤ m) :
        u i = δ * (i : ℝ) * ((m : ℝ) - i) + (i : ℝ) * c := by
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        match i with
        | 0 => simpa using hzero
        | 1 =>
          push_cast
          dsimp [c]
          ring
        | k + 2 =>
          rw [hstep k hi, ih (k + 1) (by omega) (by omega),
            ih k (by omega) (by omega)]
          push_cast
          ring
    have hmc : (m : ℝ) * c = 0 := by
      simpa [hend] using (formula m le_rfl).symm
    have hmreal : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    have hc : c = 0 := (mul_eq_zero.mp hmc).resolve_left hmreal
    intro i hi
    simpa [hc] using formula i hi
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using h 0 (Nat.zero_le m)
    · simpa using h m le_rfl
    · intro k hk
      rw [h (k + 2) hk, h (k + 1) (by omega), h k (by omega)]
      push_cast
      ring

/-- A midpoint start with step length a and Rouse mobility gives an exact cubic time. -/
theorem tubeExitMean_midpoint_rouse (N : ℕ) (hN : 0 < N)
    (a ζ θ : ℝ) (u : ℕ → ℝ)
    (hmean : IsTubeExitMean (2 * N) (a ^ 2 * ζ * (N : ℝ) / (2 * θ)) u) :
    u N = (a ^ 2 * ζ / (2 * θ)) * (N : ℝ) ^ 3 := by
  rw [(tubeExitMean_iff (2 * N) (by omega) _ u).mp hmean N (by omega)]
  push_cast
  ring

end Coelestis.SoftMatter
