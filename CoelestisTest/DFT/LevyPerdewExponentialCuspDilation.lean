import Coelestis.DFT.LevyPerdewExponentialCuspDilation

/-! Concrete exponent and Euclidean-radius checks for the cusp dilation. -/

set_option autoImplicit false

namespace CoelestisTest.DFT

open MeasureTheory Coelestis.DFT QM.ManyBody.CoordinateScaling

example :
    ¬ DifferentiableAt ℝ (nuclearExponentialDensity 1) 0 ∧
    ∃ (u : ℝ → (Site 3 →₁[volume] ℝ))
      (hTangent : Integrable (nuclearExponentialDilationTangent 1)),
      (∀ γ : ℝ, 0 < γ → ⇑(u γ) =ᵐ[volume] scaleDensity γ (nuclearExponentialDensity 1)) ∧
        HasDerivAt u (hTangent.toL1 (nuclearExponentialDilationTangent 1)) 1 :=
  ⟨nuclearExponentialDensity_not_differentiableAt_zero 1 zero_lt_one,
    exists_scaleDensity_hasDerivAt_L1_of_nuclearExponential 1 zero_lt_one⟩

example : nuclearExponentialDilationTangent 1 0 = 3 := by
  simp [nuclearExponentialDilationTangent, nuclearExponentialDensity]

-- The Euclidean radius is 3, while the default product norm of these coordinates is 2.
example : nuclearExponentialDilationTangent 1 ![1, 2, 2] = 0 := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![1, 2, 2] : Site 3)
  have hSquare : ‖x‖ ^ 2 = 9 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num [x]
  have hRadius : ‖x‖ = 3 := by nlinarith [norm_nonneg x]
  change (3 - 1 * ‖x‖) * nuclearExponentialDensity 1 ![1, 2, 2] = 0
  rw [hRadius]
  ring

end CoelestisTest.DFT
