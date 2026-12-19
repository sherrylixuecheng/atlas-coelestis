import CoelestisStatements.CondensedMatter.LSMExchangePhase

/-!
# CD-09 · Spectral gap from the two LSM trial states

In finite dimension write the two twisted energies as expectations in an
eigenbasis. If each normalized twisted state has zero weight in the
reference ground vector and the diagonal energy is twist independent, the
gap above that vector is bounded by the finite-chain exchange cost.
The required eigenbasis weights and their correspondence to both twists
are explicit hypotheses.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

theorem lsm_gap_of_twisted_weights {ι α : Type*} [Fintype ι] [Fintype α]
    {N : ℕ} (hN : 0 < N) (ψ : ι → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (e : Fin N → (ι ≃ ι)) (S : Fin N → Finset ι)
    (reference : α) (energy : α → ℝ) (gap diagonal : ℝ)
    (w : Bool → α → ℝ) (hw : ∀ b a, 0 ≤ w b a)
    (hwNorm : ∀ b, ∑ a, w b a = 1) (hwGround : ∀ b, w b reference = 0)
    (hGap : ∀ a ≠ reference, energy reference + gap ≤ energy a)
    (hGround : energy reference = diagonal + ∑ j, (lsmOrientedHopping ψ (e j) (S j)).re)
    (hTrial : ∀ b,
      (∑ a, w b a * energy a) = diagonal +
        ∑ j, (Complex.exp ((↑((if b then 2 * Real.pi / (N : ℝ)
          else -(2 * Real.pi / (N : ℝ))) : ℝ) : ℂ) * Complex.I) *
          lsmOrientedHopping ψ (e j) (S j)).re) :
    gap ≤ 2 * Real.pi ^ 2 / (N : ℝ) := by
  sorry

end Coelestis.CondensedMatter
