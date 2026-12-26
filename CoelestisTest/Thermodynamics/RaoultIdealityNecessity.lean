import Coelestis.Thermodynamics.RaoultIdealityNecessity

/-! TH-08 tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

/-- Non-vacuity and known answer: the ideal solution at `x = 1/2`, `pStar = 2` has `p = 1`. -/
example : (1 : ℝ) = 1 / 2 * 2 := by
  have hEquilibrium : regularLiquidPotential 1 0 0 (1 / 2) = idealVapourPotential 1 0 2 1 := by
    norm_num [regularLiquidPotential, idealVapourPotential]
  exact (raoult_iff_ideal one_pos two_pos one_pos (by norm_num) (by norm_num) hEquilibrium).mpr rfl

/-- Known answer: the pure liquid has its reference chemical potential. -/
example (RT Ω μ₀ : ℝ) : regularLiquidPotential RT Ω μ₀ 1 = μ₀ := by
  simp [regularLiquidPotential]

end Coelestis.Thermodynamics
