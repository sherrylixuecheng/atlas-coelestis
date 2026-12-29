import CoelestisStatements.QuantumDynamics.EgorovContinuumShear
import CoelestisStatements.QuantumDynamics.WignerGaussian

/-! A nonzero continuous shear of an actual Gaussian distinguishes the momentum-shift sign. -/

set_option autoImplicit false

noncomputable section

open SchwartzMap

namespace Coelestis.QuantumDynamics

/-- For c=ħ=1, the two momenta +1 and −1 at x=1 probe the original Gaussian
Wigner function at 0 and −2 respectively. -/
example : ∃ ψ : 𝓢(ℝ, ℂ),
    (∀ x : ℝ, ψ x = (Real.exp (-(x ^ 2) / 2) : ℂ)) ∧
    wigner 1 (continuumShearKick 1 1 ψ) 1 1 =
      ((Real.exp (-1) / Real.sqrt Real.pi : ℝ) : ℂ) ∧
    wigner 1 (continuumShearKick 1 1 ψ) 1 (-1) =
      ((Real.exp (-5) / Real.sqrt Real.pi : ℝ) : ℂ) := by
  obtain ⟨ψ, hψ⟩ := exists_schwartz_gaussian
  refine ⟨ψ, hψ, ?_, ?_⟩
  · rw [egorov_continuum_shear_wigner 1 1 zero_lt_one,
      show (1 : ℝ) - 1 * 1 = 0 by norm_num, wigner_gaussian ψ hψ]
    norm_num
  · rw [egorov_continuum_shear_wigner 1 1 zero_lt_one,
      show (-1 : ℝ) - 1 * 1 = -2 by norm_num, wigner_gaussian ψ hψ]
    norm_num

end Coelestis.QuantumDynamics
