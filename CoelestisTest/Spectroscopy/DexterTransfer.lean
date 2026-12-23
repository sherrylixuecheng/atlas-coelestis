import Coelestis.Spectroscopy.DexterTransfer
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Tests for SP-14 · Dexter exchange energy transfer

1. **The hypotheses of `dexter_golden_rule` can hold together** (the statement is not vacuous):
   donor and acceptor spectra both equal to the Gaussian `e^{−E²}` (non-negative, integrable,
   continuous, bounded by 1), and the exchange element `V_ex(R) = exp(−R/L)` with `K₀ = 1`.
2. **Known answer**: for these resonant Gaussian spectra (unit-area versions `e^{−E²}/√π`),
   `J = ∫ e^{−2E²}/π dE = √(π/2)/π`; and the Dexter rate with `K = 2`, `J = 3` at `R = 0` is `6`,
   with `k(R + L/2)/k(R) = e^{−1}`.
-/

namespace Coelestis.Spectroscopy.Test

open MeasureTheory Real

/-- Gaussian line shape `e^{−E²}`. -/
private noncomputable def gauss (E : ℝ) : ℝ := Real.exp (-1 * E ^ 2)

private theorem gauss_integrable : Integrable gauss := integrable_exp_neg_mul_sq one_pos

private theorem gauss_nonneg (E : ℝ) : 0 ≤ gauss E := (Real.exp_pos _).le

private theorem gauss_continuous : Continuous gauss := by unfold gauss; fun_prop

private theorem gauss_bdd : BddAbove (Set.range fun E => |gauss E|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨E, rfl⟩
  show |gauss E| ≤ 1
  rw [abs_of_nonneg (gauss_nonneg E)]
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg E])

/-- Exchange matrix element `V_ex(R) = exp(−R/L)`, so `|V_ex|² = exp(−2R/L)`. -/
private theorem Vex_sq (L R : ℝ) :
    ‖((Real.exp (-R / L) : ℝ) : ℂ)‖ ^ 2 = 1 * Real.exp (-2 * R / L) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add,
    one_mul]
  congr 1; ring

/-- Test 1: the hypotheses of `dexter_golden_rule` are satisfiable. -/
example (L : ℝ) :
    ∃ (Vex : ℝ → ℂ) (fD εA : ℝ → ℝ), (∀ R, ‖Vex R‖ ^ 2 = 1 * Real.exp (-2 * R / L)) ∧
      Integrable fD ∧ (∀ E, 0 ≤ fD E) ∧ Integrable εA ∧ (∀ E, 0 ≤ εA E) ∧ Continuous εA ∧
      BddAbove (Set.range fun E => |εA E|) :=
  ⟨fun R => ((Real.exp (-R / L) : ℝ) : ℂ), gauss, gauss, Vex_sq L, gauss_integrable,
    gauss_nonneg, gauss_integrable, gauss_nonneg, gauss_continuous, gauss_bdd⟩

/-- Test 1': the theorem applies to this witness (with `ħ = 1`). -/
example (L R : ℝ) :=
  dexter_golden_rule one_pos (fun R => ((Real.exp (-R / L) : ℝ) : ℂ)) (Vex_sq L)
    gauss gauss gauss_integrable gauss_nonneg gauss_integrable gauss_nonneg gauss_continuous
    gauss_bdd R

/-- Test 2a: the area of `e^{−E²}` is `√π`. -/
private theorem integral_gauss : ∫ E, gauss E = Real.sqrt π := by
  unfold gauss; rw [integral_gaussian]; simp

/-- Test 2b (known answer): `J = √(π/2)/π` for two resonant Gaussians `e^{−E²}`. -/
private theorem dexterOverlap_gauss : dexterOverlap gauss gauss = Real.sqrt (π / 2) / π := by
  unfold dexterOverlap dexterNormalize
  rw [integral_gauss]
  have hpi : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt pi_pos.le
  have h : ∀ E, gauss E / Real.sqrt π * (gauss E / Real.sqrt π) =
      Real.exp (-2 * E ^ 2) / π := by
    intro E
    rw [div_mul_div_comm, hpi, gauss, ← Real.exp_add]
    congr 2; ring
  simp_rw [h]
  rw [integral_div, integral_gaussian]

/-- Test 2c (known answer): `k(0) = K J = 6` for `K = 2`, `J = 3`. -/
example (L : ℝ) : dexterRate 2 3 L 0 = 6 := by
  simp [dexterRate]; norm_num

/-- Test 2d (known answer): moving the pair apart by `L/2` divides the rate by `e`. -/
example (R : ℝ) : dexterRate 2 3 1 (R + 1 / 2) / dexterRate 2 3 1 R = Real.exp (-1) := by
  rw [dexterRate_div _ _ _ _ _ (by norm_num)]
  congr 1; ring

/-- Test 2e: the strength invariance applied to the Gaussian (oscillator strengths 5 and 7). -/
example : dexterOverlap (fun E => 5 * gauss E) (fun E => 7 * gauss E) = Real.sqrt (π / 2) / π := by
  rw [dexterOverlap_smul _ _ (by norm_num) (by norm_num), dexterOverlap_gauss]

end Coelestis.Spectroscopy.Test
