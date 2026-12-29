import CoelestisStatements.CondensedMatter.LSMHigherSpinGroundSector
import CoelestisStatements.CondensedMatter.LSMHigherSpinTrial

/-!
# Half filling and a twist trial for a simple higher-spin ring ground ray (CD-104)

The occupation-basis Heisenberg ring energy is invariant under reversal of
all on-site occupations and under cyclic translation. A simple ground ray
is supported in a single occupation sector by the existing sector theorem.
The spin reversal preserves the ray and maps its sector to the complementary
one, forcing zero total magnetization. Translation likewise preserves the
ray and hence its probability weights. For odd twice-spin these are the inputs
to the orthogonal low-energy trial theorem.

This is a finite-ring result for the displayed occupation-basis energy. The
simple ground ray is assumed, and no thermodynamic spectral limit is asserted.
-/

set_option autoImplicit false
open scoped BigOperators ComplexConjugate

namespace Coelestis.CondensedMatter

/-- Spin reversal sends each local occupation `m` to `q - m`. -/
def lsmHigherSpinReverse {n q : ℕ} : LSMHigherSpinConfig n q ≃ LSMHigherSpinConfig n q :=
  Equiv.piCongrRight fun _ => Fin.revPerm

/-- The finite higher-spin Heisenberg ring energy is invariant under spin reversal. -/
theorem lsm_higher_spin_reversal_energy {n q : ℕ} (hn : 0 < n) (J : ℝ)
    (ψ : LSMHigherSpinConfig n q → ℂ) :
    lsmHigherSpinRingEnergy J (fun σ => ψ (lsmHigherSpinReverse σ)) =
      lsmHigherSpinRingEnergy J ψ := by
  sorry

/-- The finite higher-spin Heisenberg ring energy is invariant under cyclic translation. -/
theorem lsm_higher_spin_translation_energy {n q : ℕ} (J : ℝ)
    (ψ : LSMHigherSpinConfig n q → ℂ) :
    lsmHigherSpinRingEnergy J (fun σ => ψ (lsmSpinShift σ)) =
      lsmHigherSpinRingEnergy J ψ := by
  sorry

/-- A normalized simple ground ray is at zero magnetization and has
translation-invariant probabilities. -/
theorem lsm_higher_spin_simple_ground_half_filling {n q : ℕ} (hn : 0 < n) (J : ℝ)
    (ψ : LSMHigherSpinConfig n q → ℂ) (hNorm : (∑ σ, ‖ψ σ‖ ^ 2) = 1)
    (hGround : ∀ χ : LSMHigherSpinConfig n q → ℂ,
      lsmHigherSpinRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤ lsmHigherSpinRingEnergy J χ)
    (hSimple : ∀ χ : LSMHigherSpinConfig n q → ℂ,
      lsmHigherSpinRingEnergy J χ = lsmHigherSpinRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) →
        ∃ a : ℂ, χ = a • ψ) :
    (∀ σ, ψ σ ≠ 0 → 2 * lsmSpinOccupation σ = q * (n + 1)) ∧
      (∀ σ, ‖ψ (lsmSpinShift σ)‖ = ‖ψ σ‖) := by
  sorry

/-- A simple half-odd-integer ground ray has a normalized orthogonal twist
trial with nonnegative energy excess bounded by the inverse ring length. -/
theorem lsm_higher_spin_simple_ground_trial {n q : ℕ} (hn : 0 < n) (hq : Odd q) (J : ℝ)
    (ψ : LSMHigherSpinConfig n q → ℂ) (hNorm : (∑ σ, ‖ψ σ‖ ^ 2) = 1)
    (hGround : ∀ χ : LSMHigherSpinConfig n q → ℂ,
      lsmHigherSpinRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤ lsmHigherSpinRingEnergy J χ)
    (hSimple : ∀ χ : LSMHigherSpinConfig n q → ℂ,
      lsmHigherSpinRingEnergy J χ = lsmHigherSpinRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) →
        ∃ a : ℂ, χ = a • ψ) :
    ∃ φ : LSMHigherSpinConfig n q → ℂ,
      (∑ σ, ‖φ σ‖ ^ 2) = 1 ∧
      (∀ σ, φ σ ≠ 0 → 2 * lsmSpinOccupation σ = q * (n + 1)) ∧
      (∑ σ, star (ψ σ) * φ σ) = 0 ∧
      0 ≤ lsmHigherSpinRingEnergy J φ - lsmHigherSpinRingEnergy J ψ ∧
      lsmHigherSpinRingEnergy J φ - lsmHigherSpinRingEnergy J ψ ≤
        2 * Real.pi ^ 2 * (|J| * ((q : ℝ) + 1) ^ 2) / ((n + 1 : ℕ) : ℝ) := by
  sorry

end Coelestis.CondensedMatter
