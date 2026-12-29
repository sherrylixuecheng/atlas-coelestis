import Coelestis.CriticalPhenomena.YangPlusStateMagnetization

/-!
An ordered square-lattice witness with positive coupling and inverse temperature, and an
exact check of the diagonal observable at zero lag. The physical Szegő limit at this
coupling is the premise of the conditional conclusion.
-/

set_option autoImplicit false

open Filter MeasureTheory MeasureTheory.GibbsMeasure
open scoped Topology

namespace Coelestis.CriticalPhenomena

private theorem ordered_example : 1 < Real.sinh (2 * (Real.arsinh 2 / 2) * 1) := by
  rw [show 2 * (Real.arsinh 2 / 2) * 1 = Real.arsinh 2 by ring, Real.sinh_arsinh]
  norm_num

example : 0 ≤ Real.arsinh 2 / 2 ∧ 0 ≤ (1 : ℝ) ∧
    1 < Real.sinh (2 * (Real.arsinh 2 / 2) * 1) := by
  refine ⟨?_, zero_le_one, ordered_example⟩
  exact div_nonneg (Real.arsinh_nonneg_iff.2 (by norm_num)) (by norm_num)

example (hSzego : Tendsto (fun n : ℕ =>
    ∫ σ : (Fin 2 → ℤ) → Bool, spin (σ 0) * spin (σ (fun _ : Fin 2 => (n : ℤ)))
      ∂(plusState (latticeGraph 2) 1 0 (Real.arsinh 2 / 2) : Measure ((Fin 2 → ℤ) → Bool)))
    atTop (𝓝 (Real.exp (∑' j, isingDiagonalSzegoTerm (1 / 4) j)))) :
    plusMag (latticeGraph 2) 1 0 (Real.arsinh 2 / 2) 0 = (15 / 16 : ℝ) ^ (1 / 8 : ℝ) := by
  have hSinh : Real.sinh (2 * (Real.arsinh 2 / 2) * 1) = 2 := by
    rw [show 2 * (Real.arsinh 2 / 2) * 1 = Real.arsinh 2 by ring, Real.sinh_arsinh]
  have hβ : 0 ≤ Real.arsinh 2 / 2 :=
    div_nonneg (Real.arsinh_nonneg_iff.2 (by norm_num)) (by norm_num)
  have hParameter : ((2 : ℝ)⁻¹) ^ 2 = 1 / 4 := by norm_num
  have hBase : 1 - ((2 : ℝ)⁻¹) ^ 4 = 15 / 16 := by norm_num
  have h := yang_plusState_magnetization_of_diagonal_szego_limit (Real.arsinh 2 / 2) 1
    hβ zero_le_one ordered_example (by rwa [hSinh, hParameter])
  rw [hSinh, hBase] at h
  exact h

example (J β : ℝ) :
    (∫ σ : (Fin 2 → ℤ) → Bool, spin (σ 0) * spin (σ 0)
      ∂(plusState (latticeGraph 2) J 0 β : Measure ((Fin 2 → ℤ) → Bool))) = 1 := by
  simp only [spin_mul_self, integral_const, probReal_univ, one_smul]

end Coelestis.CriticalPhenomena
