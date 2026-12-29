import Coelestis.Plasma.LandauPositionSobolev
import LandauDamping.Book.Independent.PhysicalCompetitorBridge
import LandauDamping.Book.IndependentComparator
import LandauDamping.Physical.BoxTranslation
import LandauDamping.Book.Independent.Core
import LandauDamping.Physical.Analysis

/-!
# Position L² bound for the Vlasov force (PL-16)

A Coulomb-order Fourier interaction has a bounded
density-to-force map in the position `L²` norm. The result is stated componentwise
in the same position box and Fourier normalization as the classical equation.
The proof uses Parseval and the nonzero integer lattice radius bound.

Catalogue id: PL-16. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open LandauDamping.IndepMV LandauDamping.Limit MeasureTheory PeriodicBox
open CylinderFourier.Internal.TorusBox

private theorem hasSum_sq_synthesisCoeff {d : ℕ} {c : (Fin d → ℤ) → ℂ}
    {u : (Fin d → ℝ) → ℂ} (hsyn : IsTorusSynthesis c u)
    (hsum : Summable fun k => ‖c k‖) :
    HasSum (fun k => ‖c k‖ ^ 2) (((2 * Real.pi) ^ d)⁻¹ *
      ∫ x, ‖u x‖ ^ 2 ∂boxMeasure d) := by
  have hContinuous : Continuous u := by
    rw [show u = fun x => ∑' k, c k * posChar k x from funext hsyn]
    refine continuous_tsum (u := fun k => ‖c k‖) (fun k => ?_) hsum (fun k x => ?_)
    · unfold posChar
      fun_prop
    · simp
  have hPeriodic : PeriodicX2pi u := by
    intro l x
    rw [hsyn, hsyn]
    refine tsum_congr fun k => ?_
    change c k * latticeChar k _ = c k * latticeChar k _
    rw [periodicX2pi_latticeChar]
  refine (landauPosition_hasSum_sq_massOneCoeff hContinuous hPeriodic).congr_fun fun k => ?_
  rw [massOneCoeff_eq_of_torusSynthesis hsyn hsum]

/-- The squared `L²` norm of the field component is bounded by `C_W²` times the
squared `L²` norm of the density that generates it. The zero mode gives no force. -/
theorem landauField_sqIntegral_le {d : ℕ} {C_W : ℝ} (hCW : 0 ≤ C_W)
    {W : (Fin d → ℤ) → ℂ} (hW : ∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * freqNorm k ^ (-2 : ℝ))
    {rhoHat : (Fin d → ℤ) → ℂ} {rho : (Fin d → ℝ) → ℂ}
    (hSynthesis : IsTorusSynthesis rhoHat rho) (hSum : Summable fun k => ‖rhoHat k‖)
    (j : Fin d) :
    (∫ x, ‖∑' k : Fin d → ℤ,
      Complex.I * ((k j : ℝ) : ℂ) * W k * rhoHat k * posChar k x‖ ^ 2 ∂boxMeasure d) ≤
        C_W ^ 2 * ∫ x, ‖rho x‖ ^ 2 ∂boxMeasure d := by
  let c (k : Fin d → ℤ) := Complex.I * ((k j : ℝ) : ℂ) * W k * rhoHat k
  have hmode (k : Fin d → ℤ) : ‖c k‖ ≤ C_W * ‖rhoHat k‖ := by
    by_cases hk : k = 0
    · subst k
      simpa [c] using mul_nonneg hCW (norm_nonneg (rhoHat 0))
    have hk1 : 1 ≤ freqNorm k := by
      rw [freqNorm_eq_latticeNorm]
      exact CylinderFourier.one_le_latticeNorm hk
    have hkjSq : ((k j : ℝ)) ^ 2 ≤ freqSq k :=
      Finset.single_le_sum (fun i _ => sq_nonneg (k i : ℝ)) (Finset.mem_univ j)
    have hkj : |(k j : ℝ)| ≤ freqNorm k := by
      rw [freqNorm]
      exact Real.le_sqrt_of_sq_le (by rwa [sq_abs])
    have hWf : freqNorm k * ‖W k‖ ≤ C_W := by
      calc
        freqNorm k * ‖W k‖ ≤ freqNorm k * (C_W * freqNorm k ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hW k hk) (freqNorm_nonneg _)
        _ = C_W / freqNorm k := by
          rw [Real.rpow_neg (freqNorm_nonneg _), Real.rpow_two]
          have hkpos : 0 < freqNorm k := zero_lt_one.trans_le hk1
          field_simp
        _ ≤ C_W := div_le_self hCW hk1
    rw [show ‖c k‖ = (|(k j : ℝ)| * ‖W k‖) * ‖rhoHat k‖ by
      simp [c]]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hkj (norm_nonneg _)).trans hWf) (norm_nonneg _)
  have hcSum : Summable fun k => ‖c k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmode (hSum.mul_left C_W)
  let E (x : Fin d → ℝ) := ∑' k : Fin d → ℤ, c k * posChar k x
  have hE := hasSum_sq_synthesisCoeff (u := E) (fun _ => rfl) hcSum
  have hRho := hasSum_sq_synthesisCoeff hSynthesis hSum
  have hSq (k : Fin d → ℤ) : ‖c k‖ ^ 2 ≤ C_W ^ 2 * ‖rhoHat k‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmode k) 2
  have hLe := hE.summable.tsum_le_tsum hSq (hRho.summable.mul_left (C_W ^ 2))
  rw [hE.tsum_eq, tsum_mul_left, hRho.tsum_eq] at hLe
  have hp : 0 < ((2 * Real.pi) ^ d : ℝ)⁻¹ := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  convert hLe using 1 <;> ring

end Coelestis.Plasma
