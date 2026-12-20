import Coelestis.ChemicalEngineering.GraetzModalLimit
namespace Coelestis.ChemicalEngineering
set_option autoImplicit false
/-- A uniformly positive gap gives vanishing exponential modal tails. -/
theorem graetz_uniform_gap_tail (a : ℕ → ℝ) (δ : ℝ) (ha : Summable a) (hδ : 0 < δ) :
    Tendsto (fun z : ℝ => ∑' j, a j * Real.exp (-(δ * z))) atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).const_mul
      (∑' j, a j)
  simpa [← tsum_mul_left] using h
end Coelestis.ChemicalEngineering
