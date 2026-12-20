import CoelestisStatements.CriticalPhenomena.FSSUniformLongRangeOrder

/-! CP-18 finite-volume assembly statement. -/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.CriticalPhenomena

variable {d L : ℕ}

theorem fssFiniteVolumeAssembly [NeZero L] (hd : 3 ≤ d) (hEven : Even L) (hL : 2 < L)
    {N : ℕ} {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀]
    [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 < β)
    (hLarge : 4 * N * fssUniConstant d ≤ β) :
    (1 / 2 ≤
      (∫ ω : (Fin d → ZMod L) → S, ∑ k, (∑ x, σ (ω x) k) ^ 2
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β))) /
        (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2) ∧
    (1 - 2 * N * fssUniConstant d / β ≤
      (∫ ω : (Fin d → ZMod L) → S, ∑ k, (∑ x, σ (ω x) k) ^ 2
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β))) /
        (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2) := by
  sorry

end Coelestis.CriticalPhenomena
