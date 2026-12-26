import CoelestisStatements.CriticalPhenomena.BerlinKacCriticalBeta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# When the condensed torus limit of the spherical model holds (CP-57)

Theory: at low temperature the per-site saddle action of the periodic hypercube tends to
`-∫ log g` (CP-57), under the hypothesis `∫ g⁻¹ ≤ β`.
Setting: `d ≥ 3`, `β > 0`, and any sequence of positive finite-volume saddles.
Proved: for `β` below the critical value the limit exists and is strictly smaller than
`-∫ log g`; hence the condensed limit formula holds exactly when `β` is at least critical.
Proof sketch: the quantitative cell estimate CP-58 gives the limit `F(m*)`; the variational
identity and strict inequality of CP-59 compare it with `-∫ log g`.
Not covered: `d ≤ 2`, where `g⁻¹` is not integrable and CP-57 fails for another reason.
Catalogue id: CP-57. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open MeasureTheory Filter

open scoped Topology

/-- Uncondensed torus limit of the saddle action along any sequence of finite saddles. -/
theorem berlinKac_torus_uncondensed_limit (d : ℕ) (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β)
    (hβc : β < (berlinKacCriticalBeta d).toReal) (m : ℕ → ℝ) (hm : ∀ L, 0 < m L)
    (hSaddle : ∀ L, berlinKacResolvent (berlinKacTorusGap d L) (m L) =
      (Fintype.card (Fin d → Fin (L + 1)) : ℝ) * β) :
    Tendsto (fun L => berlinKacSaddleAction (berlinKacTorusGap d L) β (m L) /
      (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (berlinKacVariationalFreeEnergy d β)) := by
  sorry

/-- The conclusion of CP-57 holds exactly at and above the critical inverse temperature. -/
theorem berlinKac_condensed_limit_iff (d : ℕ) (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β) :
    (∃ m : ℕ → ℝ, (∀ L, 0 < m L ∧ berlinKacResolvent (berlinKacTorusGap d L) (m L) =
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) * β) ∧
      Tendsto (fun L => berlinKacSaddleAction (berlinKacTorusGap d L) β (m L) /
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
        (𝓝 (-(∫ x in bkCube d, Real.log (bkCubeGap x))))) ↔
      ∫ x in bkCube d, (bkCubeGap x)⁻¹ ≤ β := by
  sorry

/-- CP-57 without `∫ g⁻¹ ≤ β` is false in three dimensions; all its other hypotheses hold. -/
theorem berlinKac_condensed_limit_counterexample :
    ∃ β : ℝ, 0 < β ∧
      (∀ᵐ x ∂volume.restrict (bkCube 3), 0 < bkCubeGap x) ∧
      IntegrableOn (fun x : Fin 3 → ℝ => Real.log (bkCubeGap x)) (bkCube 3) ∧
      IntegrableOn (fun x : Fin 3 → ℝ => (bkCubeGap x)⁻¹) (bkCube 3) ∧
      ¬ ∃ m : ℕ → ℝ, (∀ L, 0 < m L ∧ berlinKacResolvent (berlinKacTorusGap 3 L) (m L) =
          (Fintype.card (Fin 3 → Fin (L + 1)) : ℝ) * β) ∧
        Tendsto (fun L => berlinKacSaddleAction (berlinKacTorusGap 3 L) β (m L) /
          (Fintype.card (Fin 3 → Fin (L + 1)) : ℝ)) atTop
          (𝓝 (-(∫ x in bkCube 3, Real.log (bkCubeGap x)))) := by
  sorry

end Coelestis.CriticalPhenomena
