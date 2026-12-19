import AnalysisBase.HarmonicAnalysis.Cylinder.Trilinear.EnnEstimate

/-! # Homogeneity of the mixed extended L2 norm without measurability -/

namespace CylinderFourier
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- A finite constant factors out of the mixed extended L2 norm, without measurability. -/
theorem ennMixedL2_const_mul_of_ne_top {d n : ℕ} {r : ℝ≥0∞} (hr : r ≠ ⊤)
    (F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ennMixedL2 (fun k eta => r * F k eta) = r * ennMixedL2 F := by
  have hfib : ∀ k : Fin d → ℤ,
      ennFiberL2 (fun k eta => r * F k eta) k = r * ennFiberL2 F k := by
    intro k
    have hsq : ∀ eta : EuclideanSpace ℝ (Fin n),
        (r * F k eta) ^ 2 = r ^ 2 * F k eta ^ 2 := fun eta => by ring
    rw [ennFiberL2, ennFiberL2, lintegral_congr hsq,
      lintegral_const_mul' (r ^ 2) _ (ENNReal.pow_ne_top hr),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
      ← ENNReal.rpow_natCast r 2, ← ENNReal.rpow_mul]
    norm_num
  have hfun : (ennFiberL2 fun k eta => r * F k eta) =
      fun k => r * ennFiberL2 F k := funext hfib
  rw [ennMixedL2, ennMixedL2, hfun]
  exact ennL2_const_mul r _

end
end CylinderFourier
