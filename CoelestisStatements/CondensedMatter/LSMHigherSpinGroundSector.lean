import CoelestisStatements.CondensedMatter.LSMHigherSpinLadder

/-!
# CD-09 · Occupation sectors of the higher-spin ring energy

The finite periodic higher-spin Rayleigh form couples configurations by
one-site ladder transfers. Every admissible transfer preserves total
occupation. Projection onto a fixed total occupation therefore splits
both the squared norm and the energy. If a normalized global minimum
has a simple ground ray, a nonzero sector projection lies on that ray
and hence the ground vector is supported in a single sector.

The minimum and simplicity hypotheses in the final theorem are explicit.
Selection of half filling by spin flip, translation symmetry, and the
thermodynamic limit are separate steps.
Catalogue id: CD-09. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- Project a finite higher-spin state onto one total occupation. -/
noncomputable def lsmHigherSpinSectorProjection {n q : ℕ} (k : Fin (q * (n + 1) + 1))
    (ψ : LSMHigherSpinConfig n q → ℂ) (σ : LSMHigherSpinConfig n q) : ℂ :=
  if lsmSpinOccupation σ = k.val then ψ σ else 0

/-- An admissible periodic ladder transfer preserves total occupation. -/
theorem lsm_higher_spin_transfer_occupation {n q : ℕ} (hn : 0 < n)
    (i : Fin (n + 1)) (σ : LSMHigherSpinConfig n q)
    (hFrom : 0 < (σ i).val) (hTo : (σ (lsmLadderNext i)).val < q) :
    lsmSpinOccupation (lsmLadderTransfer i σ) = lsmSpinOccupation σ := by
  sorry

/-- The total occupation projections split the norm and Rayleigh energy. -/
theorem lsm_higher_spin_sector_decomposition {n q : ℕ} (hn : 0 < n) (J : ℝ)
    (ψ : LSMHigherSpinConfig n q → ℂ) :
    (∑ k : Fin (q * (n + 1) + 1), ∑ σ, ‖lsmHigherSpinSectorProjection k ψ σ‖ ^ 2) =
      (∑ σ, ‖ψ σ‖ ^ 2) ∧
    (∑ k : Fin (q * (n + 1) + 1), lsmHigherSpinRingEnergy J (lsmHigherSpinSectorProjection k ψ)) =
      lsmHigherSpinRingEnergy J ψ := by
  sorry

/-- Simplicity forces a normalized global minimizer to occupy one sector. -/
theorem lsm_higher_spin_simple_ground_sector {n q : ℕ} (hn : 0 < n) (J : ℝ)
    (ψ : LSMHigherSpinConfig n q → ℂ) (hNorm : (∑ σ, ‖ψ σ‖ ^ 2) = 1)
    (hGround : ∀ χ : LSMHigherSpinConfig n q → ℂ,
      lsmHigherSpinRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤ lsmHigherSpinRingEnergy J χ)
    (hSimple : ∀ χ : LSMHigherSpinConfig n q → ℂ,
      lsmHigherSpinRingEnergy J χ = lsmHigherSpinRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) →
        ∃ a : ℂ, χ = a • ψ) :
    ∃ k : Fin (q * (n + 1) + 1), ∀ σ, ψ σ ≠ 0 → lsmSpinOccupation σ = k.val := by
  sorry

end Coelestis.CondensedMatter
