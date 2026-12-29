import CoelestisStatements.Elasticity.DislocationPileUpHallPetchLimit

/-!
# EA-13 · Width selection by the finite threshold pile-up staircase

At positive interaction A and prescribed positive leading stress τ★,
each positive mobile count has a unique ordered single-slip threshold
equilibrium at its specified applied drive. Given an imposed width L,
the fitting rule selects the greatest index whose actual threshold
extent fits. This finite-width interpretation requires at least one
fitting configuration. Extent divergence ensures that the selected
index is finite and that its successor fails to fit.

The selected index tends to infinity with width. The Hall–Petch
coefficient of the resulting staircase equals √(2Aτ★) by comparing
the selected threshold extent and its successor. The fitting rule is
a model selection assumption. Nucleation and transmission mechanisms
remain separate.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Elasticity

/-- The greatest index whose extent fits the available width, on the
domain with at least one fit and a bounded admissible set. -/
noncomputable def pileUpStaircaseIndex (d : ℕ → ℝ) (L : ℝ) : ℕ :=
  sSup {n | d n ≤ L}

/-- Whenever an extent fits, the maximal admissible index fits, its successor
exceeds the width, and every admissible index is at most the selected one. -/
theorem pileUp_staircase_index_fits (d : ℕ → ℝ) (hd : Tendsto d atTop atTop)
    (L : ℝ) (hfit : ∃ n, d n ≤ L) :
    d (pileUpStaircaseIndex d L) ≤ L ∧ L < d (pileUpStaircaseIndex d L + 1) ∧
      ∀ n, d n ≤ L → n ≤ pileUpStaircaseIndex d L := by
  sorry

/-- The uniquely determined actual threshold family gives a fitting staircase
with the resolved-shear Hall–Petch coefficient for large imposed widths. -/
theorem discretePileUp_threshold_staircase_limit (p A τstar : ℝ) (hA : 0 < A) (hτstar : 0 < τstar) :
    ∃! x : (n : ℕ) → Fin (n + 2) → ℝ,
      (∀ n, (x n) 0 = p ∧ StrictMono (x n) ∧
        ∀ i : Fin (n + 2), i ≠ 0 →
          discretePileUpDrive (x n) A (discretePileUpThresholdDrive τstar n) i = 0) ∧
      Tendsto (pileUpStaircaseIndex (fun n => discretePileUpExtent (x n))) atTop atTop ∧
      Tendsto (fun L => discretePileUpThresholdDrive τstar
          (pileUpStaircaseIndex (fun n => discretePileUpExtent (x n)) L) * √L)
        atTop (𝓝 (√(2 * A * τstar))) := by
  sorry

end Coelestis.Elasticity
