import Coelestis.QuantumFieldTheory.SchwingerDiracFourScattering

/-! In the massless mode at positive longitudinal momentum, a coherent spinor
with two nonzero positive-energy spin channels of squared masses 9/25 and
16/25 has unit norm and unit positive-energy weight. -/

set_option autoImplicit false

open Matrix Complex

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory

example : ∃ ψ : Fin 4 → ℂ, schwingerDiracFourNormSq ψ = 1 ∧
    schwingerDiracFourPositiveWeight 0 0 0 2 ψ = 1 := by
  obtain ⟨U, hL, hR, hC⟩ := schwinger_dirac_two_equivalent_spin_blocks 0 0 0
  let x : Fin 4 → ℂ := ![((3 / 5 : ℝ) : ℂ), 0, ((4 / 5 : ℝ) : ℂ) * I, 0]
  let ψ := U *ᵥ x
  have hx : Uᴴ *ᵥ ψ = x := by
    change Uᴴ *ᵥ (U *ᵥ x) = x
    rw [mulVec_mulVec, hL, one_mulVec]
  have h := schwinger_dirac_four_norm_weight_split 0 0 0 2 ψ U hL hR (hC 2)
  dsimp only at h
  rw [hx] at h
  have hRoot : Real.sqrt (4 : ℝ) = 2 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨ψ, ?_, ?_⟩
  · rw [h.1]
    norm_num [x, Matrix.cons_val_two, Matrix.cons_val_three, Complex.normSq_ofReal, Complex.normSq_mul]
  · rw [h.2]
    norm_num [x, Matrix.cons_val_two, Matrix.cons_val_three, schwingerPositiveEnergyWeight,
      Complex.normSq_ofReal, Complex.normSq_mul, hRoot]

example (m : ℝ) (hm : 0 < m) :
    (schwingerDiracFourPositiveProjector m 0 0 0)ᴴ = schwingerDiracFourPositiveProjector m 0 0 0 :=
  (schwinger_dirac_four_positive_projector m 0 0 0 (by positivity)).1

end CoelestisTest.QuantumFieldTheory
