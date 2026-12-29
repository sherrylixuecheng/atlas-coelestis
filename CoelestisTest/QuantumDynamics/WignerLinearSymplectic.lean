import CoelestisStatements.QuantumDynamics.WignerLinearSymplectic
import CoelestisStatements.QuantumDynamics.WignerGaussian

/-! Known Gaussian profiles for a vanishing-pivot stretch and a fully mixed transformation. -/

set_option autoImplicit false

noncomputable section

open SchwartzMap

namespace Coelestis.QuantumDynamics

/-- The diagonal symplectic stretch sends the inverse coordinates
`(2, 1/2)` to `(1, 1)`. Its unequal axis scalings detect inversion errors
and require the zero upper-right pivot branch. -/
example : ∃ ψ : 𝓢(ℝ, ℂ),
    (∀ x : ℝ, ψ x = (Real.exp (-(x ^ 2) / 2) : ℂ)) ∧
    wigner 1 (continuumLinearSymplecticCore 1 1 2 0 0 (1 / 2) ψ) 2 (1 / 2) =
      ((Real.exp (-2) / Real.sqrt Real.pi : ℝ) : ℂ) := by
  obtain ⟨ψ, hψ⟩ := exists_schwartz_gaussian
  refine ⟨ψ, hψ, ?_⟩
  rw [continuum_linear_symplectic_wigner 1 1 2 0 0 (1 / 2)
    zero_lt_one zero_lt_one (by norm_num), wigner_gaussian ψ hψ]
  norm_num

/-- The fully mixed determinant-one matrix with rows `(2,1)` and `(3,2)`
sends `(2,3)` to `(1,0)` under its inverse. Both momentum shears are nonzero. -/
example : ∃ ψ : 𝓢(ℝ, ℂ),
    (∀ x : ℝ, ψ x = (Real.exp (-(x ^ 2) / 2) : ℂ)) ∧
    wigner 1 (continuumLinearSymplecticCore 1 1 2 1 3 2 ψ) 2 3 =
      ((Real.exp (-1) / Real.sqrt Real.pi : ℝ) : ℂ) := by
  obtain ⟨ψ, hψ⟩ := exists_schwartz_gaussian
  refine ⟨ψ, hψ, ?_⟩
  rw [continuum_linear_symplectic_wigner 1 1 2 1 3 2
    zero_lt_one zero_lt_one (by norm_num), wigner_gaussian ψ hψ]
  norm_num

end Coelestis.QuantumDynamics
