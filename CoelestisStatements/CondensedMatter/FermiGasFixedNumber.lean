import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# CD-43 · Fixed-mean-number heat capacity from finite grand-canonical occupations

For finitely many one-particle levels εᵢ let pᵢ(T)=1/(1+exp((εᵢ−μ(T))/T))
in units k_B=1. If the mean particle number is stationary at positive T,
differentiation and elimination of μ′ give the weighted-variance form
C=(M₂−M₁²/M₀)/T² with Mₖ=Σ pᵢ(1−pᵢ)(εᵢ−μ)^k. This verifies the
derivative at a point before a density-of-states or Sommerfeld limit.
An exactly fixed particle number in the canonical ensemble is not assumed.
-/

namespace Coelestis.CondensedMatter

/-- Grand-canonical occupation of a one-particle level. -/
noncomputable def fermiOccupation (ε μ T : ℝ) : ℝ :=
  (1 + Real.exp ((ε - μ) / T))⁻¹

/-- Weight p(1-p), expressed in exponential form. -/
noncomputable def fermiThermalWeight (ε μ T : ℝ) : ℝ :=
  Real.exp ((ε - μ) / T) / (1 + Real.exp ((ε - μ) / T)) ^ 2

/-- Thermal moments of the finite set of levels about the chemical potential. -/
noncomputable def fermiThermalMoment {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ T : ℝ) (k : ℕ) : ℝ :=
  ∑ i, fermiThermalWeight (ε i) μ T * (ε i - μ) ^ k

/-- Eliminating the derivative of the chemical potential at fixed mean particle number. -/
theorem fermi_fixed_number_heat_capacity {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) {μ : ℝ → ℝ} {T μdot : ℝ} (hT : 0 < T)
    (hμ : HasDerivAt μ μdot T) (hM : fermiThermalMoment ε (μ T) T 0 ≠ 0)
    (hN : HasDerivAt (fun t => ∑ i, fermiOccupation (ε i) (μ t) t) 0 T) :
    HasDerivAt (fun t => ∑ i, ε i * fermiOccupation (ε i) (μ t) t)
      ((fermiThermalMoment ε (μ T) T 2 -
        fermiThermalMoment ε (μ T) T 1 ^ 2 / fermiThermalMoment ε (μ T) T 0) / T ^ 2) T := by
  sorry

end Coelestis.CondensedMatter
