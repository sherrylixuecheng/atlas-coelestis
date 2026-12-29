import CoelestisStatements.CriticalPhenomena.YangMagnetizationConcavity

/-!
# CP-06 · Interpolation between two distinct ordered couplings

The couplings with sinh(2K) equal to two and three have known
magnetizations. At their midpoint the value is strictly above the
arithmetic mean and strictly below the upper endpoint value.
-/

set_option autoImplicit false

open Set

namespace CoelestisTest.CriticalPhenomena

open Coelestis.CriticalPhenomena

example :
    let K₂ := Real.arsinh 2 / 2
    let K₃ := Real.arsinh 3 / 2
    let Kmid := (K₂ + K₃) / 2
    ((15 / 16 : ℝ) ^ (1 / 8 : ℝ) + (80 / 81 : ℝ) ^ (1 / 8 : ℝ)) / 2 <
        yangOrderedMagnetization Kmid ∧
      yangOrderedMagnetization Kmid < (80 / 81 : ℝ) ^ (1 / 8 : ℝ) := by
  let K₂ := Real.arsinh 2 / 2
  let K₃ := Real.arsinh 3 / 2
  have hS₂ : Real.sinh (2 * K₂) = 2 := by
    rw [show 2 * K₂ = Real.arsinh 2 by dsimp only [K₂]; ring, Real.sinh_arsinh]
  have hS₃ : Real.sinh (2 * K₃) = 3 := by
    rw [show 2 * K₃ = Real.arsinh 3 by dsimp only [K₃]; ring, Real.sinh_arsinh]
  have h₂ : criticalCoupling < K₂ := by
    have h := Real.sinh_lt_sinh.mp (show Real.sinh (2 * criticalCoupling) < Real.sinh (2 * K₂) by
      rw [sinh_two_mul_criticalCoupling, hS₂]
      norm_num)
    linarith
  have h₂₃ : K₂ < K₃ := by
    have h := Real.sinh_lt_sinh.mp (show Real.sinh (2 * K₂) < Real.sinh (2 * K₃) by
      rw [hS₂, hS₃]
      norm_num)
    linarith
  have hValue₂ : yangOrderedMagnetization K₂ = (15 / 16 : ℝ) ^ (1 / 8 : ℝ) := by
    norm_num [yangOrderedMagnetization, hS₂]
  have hValue₃ : yangOrderedMagnetization K₃ = (80 / 81 : ℝ) ^ (1 / 8 : ℝ) := by
    norm_num [yangOrderedMagnetization, hS₃]
  obtain ⟨hMono, hConcave⟩ := yang_ordered_magnetization_monotone_concave
  have hMem₂ : K₂ ∈ Ici criticalCoupling := h₂.le
  have hMem₃ : K₃ ∈ Ici criticalCoupling := (h₂.trans h₂₃).le
  have hConc : (1 / 2 : ℝ) • yangOrderedMagnetization K₂ +
      (1 / 2 : ℝ) • yangOrderedMagnetization K₃ <
      yangOrderedMagnetization ((1 / 2 : ℝ) • K₂ + (1 / 2 : ℝ) • K₃) :=
    hConcave.2 hMem₂ hMem₃ h₂₃.ne (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul, hValue₂, hValue₃] at hConc
  rw [show (1 / 2 : ℝ) * K₂ + (1 / 2 : ℝ) * K₃ = (K₂ + K₃) / 2 by ring] at hConc
  change _ < yangOrderedMagnetization ((K₂ + K₃) / 2) ∧ _ < _
  refine ⟨?_, ?_⟩
  · linarith only [hConc]
  · rw [← hValue₃]
    exact hMono (show (K₂ + K₃) / 2 ∈ Ici criticalCoupling by
      change criticalCoupling ≤ (K₂ + K₃) / 2
      linarith) hMem₃ (by linarith)

end CoelestisTest.CriticalPhenomena
