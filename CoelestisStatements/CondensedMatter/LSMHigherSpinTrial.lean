import CoelestisStatements.CondensedMatter.LSMHigherSpinLadder

/-!
# CD-09 · Orthogonal variational state for a higher-spin ring

On the finite occupation-basis Heisenberg ring, take an odd `q = 2S` and a
normalized reference state supported at zero magnetization. Its probability
weights are invariant under one-site translation. The two fundamental
twists preserve the norm and magnetization support. Their overlaps with the
reference vanish by the translation phase of `LSMHigherSpinTwist` and complex
conjugation of the real-weighted sum. The lower-energy twist then obeys the
explicit inverse-length estimate of `LSMHigherSpinLadder`.

Selecting the reference state from the full Hamiltonian ground space and
taking a thermodynamic limit are separate steps.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- A half-odd-integer ring admits a normalized orthogonal twist at the stated energy cost. -/
theorem lsm_higher_spin_heisenberg_ring_trial {n q : ℕ} (hn : 0 < n) (hq : Odd q) (J : ℝ)
    (ψ : LSMHigherSpinConfig n q → ℂ) (hNorm : (∑ σ, ‖ψ σ‖ ^ 2) = 1)
    (hProb : ∀ σ, ‖ψ (lsmSpinShift σ)‖ = ‖ψ σ‖)
    (hSector : ∀ σ, ψ σ ≠ 0 → 2 * lsmSpinOccupation σ = q * (n + 1)) :
    ∃ φ : LSMHigherSpinConfig n q → ℂ,
      (∑ σ, ‖φ σ‖ ^ 2) = 1 ∧
      (∀ σ, φ σ ≠ 0 → 2 * lsmSpinOccupation σ = q * (n + 1)) ∧
      (∑ σ, star (ψ σ) * φ σ) = 0 ∧
      lsmHigherSpinRingEnergy J φ - lsmHigherSpinRingEnergy J ψ ≤
        2 * Real.pi ^ 2 * (|J| * ((q : ℝ) + 1) ^ 2) / ((n + 1 : ℕ) : ℝ) := by
  sorry

end Coelestis.CondensedMatter
