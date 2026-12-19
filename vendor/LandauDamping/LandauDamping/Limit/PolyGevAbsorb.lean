import AnalysisBase.Analysis.PolyExpSharp

/-! # The named sharp polynomial/Gevrey absorption constant -/

namespace LandauDamping

namespace Limit

noncomputable section

/-- The sharp constant in `u^p exp (-lam * u^s)`. -/
def polyGevAbsorbConst (p lam s : ℝ) : ℝ :=
  (p / s / lam) ^ (p / s) * Real.exp (-(p / s))

theorem polyGevAbsorbConst_nonneg {p lam s : ℝ} (hp : 0 ≤ p) (hlam : 0 ≤ lam) (hs : 0 ≤ s) :
    0 ≤ polyGevAbsorbConst p lam s := by
  have hbase : (0 : ℝ) ≤ p / s / lam := by positivity
  have hrp : (0 : ℝ) ≤ (p / s / lam) ^ (p / s) := Real.rpow_nonneg hbase _
  rw [polyGevAbsorbConst]
  exact mul_nonneg hrp (Real.exp_pos _).le

end

end Limit

end LandauDamping
