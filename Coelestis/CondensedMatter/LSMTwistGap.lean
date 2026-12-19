import Coelestis.CondensedMatter.LSMExchangePhase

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
  have lower (b : Bool) : energy reference + gap ≤ ∑ a, w b a * energy a := by
    calc
      _ = ∑ a, w b a * (energy reference + gap) := by
        rw [← Finset.sum_mul, hwNorm, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : a = reference
        · subst a
          simp [hwGround]
        · exact mul_le_mul_of_nonneg_left (hGap a ha) (hw b a)
  have hpos := lower true
  have hneg := lower false
  rw [hTrial, hGround] at hpos hneg
  simp only [if_true, Bool.false_eq_true, if_false] at hpos hneg
  have bound := lsm_twist_energy_normalized_exchange hN ψ hψ e S
  dsimp only at bound
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at bound
  have leCost : gap ≤
      min (∑ j, (Complex.exp ((↑(2 * Real.pi / (N : ℝ)) : ℂ) * Complex.I) *
        lsmOrientedHopping ψ (e j) (S j)).re)
      (∑ j, (Complex.exp ((↑(-(2 * Real.pi / (N : ℝ))) : ℂ) * Complex.I) *
        lsmOrientedHopping ψ (e j) (S j)).re) -
      ∑ j, (lsmOrientedHopping ψ (e j) (S j)).re := by
    rw [le_sub_iff_add_le, le_min_iff]
    exact ⟨by linarith, by linarith⟩
  exact leCost.trans bound

end Coelestis.CondensedMatter
