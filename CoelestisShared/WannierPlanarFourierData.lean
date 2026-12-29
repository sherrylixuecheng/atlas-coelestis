import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Shared planar Fourier data

The zero extension and momentum bound are part of the definitions of the
planar graph operators in both theorem trees.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Matrix Set
open scoped Classical ENNReal

namespace Coelestis.SolidElectronic

/-- The Hilbert space of Fourier coefficients of the two-dimensional
unit cell. -/
noncomputable abbrev WannierPlanarFourierCoefficients := lp (fun _ : Fin 2 → ℤ => ℂ) 2

/-- Embed the two-dimensional reciprocal lattice at zero transverse mode. -/
def wannierPlanarMode (n : Fin 2 → ℤ) : Fin 3 → ℤ := ![n 0, n 1, 0]

private lemma planarMode_injective : Function.Injective wannierPlanarMode := by
  intro a b h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1

def WannierPlanarFourier.extendCoefficient (f : WannierPlanarFourierCoefficients) (n : Fin 3 → ℤ) : ℂ :=
  if n 2 = 0 then f ![n 0, n 1] else 0

private lemma planarCoefficientExtend_on_mode (f : WannierPlanarFourierCoefficients) (n : Fin 2 → ℤ) :
    WannierPlanarFourier.extendCoefficient f (wannierPlanarMode n) = f n := by
  have he : (![n 0, n 1] : Fin 2 → ℤ) = n := by funext i; fin_cases i <;> rfl
  simp [WannierPlanarFourier.extendCoefficient, wannierPlanarMode, he, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]

private lemma planarCoefficientExtend_sums (f : WannierPlanarFourierCoefficients) :
    HasSum (fun n => ‖WannierPlanarFourier.extendCoefficient f n‖ ^ (2 : ℝ)) (‖f‖ ^ (2 : ℝ)) := by
  have he := lp.hasSum_norm (p := 2) (by norm_num) f
  have hOutside (n : Fin 3 → ℤ) (hn : n ∉ range wannierPlanarMode) :
      ‖WannierPlanarFourier.extendCoefficient f n‖ ^ (2 : ℝ) = 0 := by
    have h₂ : n 2 ≠ 0 := by
      intro h
      apply hn
      refine ⟨![n 0, n 1], ?_⟩
      funext i
      fin_cases i <;> simp [wannierPlanarMode, h, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
    simp [WannierPlanarFourier.extendCoefficient, h₂]
  apply (planarMode_injective.hasSum_iff hOutside).mp
  change HasSum (fun n => ‖WannierPlanarFourier.extendCoefficient f (wannierPlanarMode n)‖ ^ (2 : ℝ)) (‖f‖ ^ (2 : ℝ))
  simpa only [planarCoefficientExtend_on_mode, ENNReal.toReal_ofNat] using he

/-- Zero extension identifies two-dimensional Fourier coefficients
isometrically with the third-direction zero mode. -/
noncomputable def wannierPlanarFourierZeroExtension :
    WannierPlanarFourierCoefficients →ₗᵢ[ℂ] lp (fun _ : Fin 3 → ℤ => ℂ) 2 where
  toFun f := ⟨WannierPlanarFourier.extendCoefficient f, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat] using (planarCoefficientExtend_sums f).summable)⟩
  map_add' := by
    intro f g
    apply lp.ext
    funext n
    change WannierPlanarFourier.extendCoefficient (f + g) n = WannierPlanarFourier.extendCoefficient f n + WannierPlanarFourier.extendCoefficient g n
    by_cases h : n 2 = 0 <;> simp [WannierPlanarFourier.extendCoefficient, h, lp.coeFn_add, Pi.add_apply]
  map_smul' := by
    intro c f
    apply lp.ext
    funext n
    change WannierPlanarFourier.extendCoefficient (c • f) n = c • WannierPlanarFourier.extendCoefficient f n
    by_cases h : n 2 = 0 <;> simp [WannierPlanarFourier.extendCoefficient, h, lp.coeFn_smul, Pi.smul_apply]
  norm_map' := by
    intro f
    let g : lp (fun _ : Fin 3 → ℤ => ℂ) 2 :=
      ⟨WannierPlanarFourier.extendCoefficient f, memℓp_gen (by
        simpa only [ENNReal.toReal_ofNat] using (planarCoefficientExtend_sums f).summable)⟩
    change ‖g‖ = ‖f‖
    have hg := (lp.hasSum_norm (p := 2) (by norm_num) g).unique
      (show HasSum (fun n => ‖g n‖ ^ (2 : ℝ≥0∞).toReal) (‖f‖ ^ (2 : ℝ)) from by
        simpa only [ENNReal.toReal_ofNat] using planarCoefficientExtend_sums f)
    have hs : 0 ≤ ‖g‖ := norm_nonneg _
    have hf : 0 ≤ ‖f‖ := norm_nonneg _
    simp only [ENNReal.toReal_ofNat] at hg
    have hTwo (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := Real.rpow_natCast x 2
    exact (sq_eq_sq₀ hs hf).mp (by simpa only [hTwo] using hg)

/-- Free planar dispersion for real momentum. -/
noncomputable def wannierPlanarEnergy (k : ℝ × ℝ) (n : Fin 2 → ℤ) : ℝ :=
  (2 * Real.pi * (n 0 : ℝ) + k.1)^2 + (2 * Real.pi * (n 1 : ℝ) + k.2)^2

lemma WannierPlanarFourier.energy_nonneg (k : ℝ × ℝ) (n : Fin 2 → ℤ) :
    0 ≤ wannierPlanarEnergy k n := by unfold wannierPlanarEnergy; positivity

lemma WannierPlanarFourier.momentum_weight_bound (m : ℝ) (hm : 0 < m) (j : Fin 2) (n : Fin 2 → ℤ) :
    ‖(((2 * Real.pi * (n j : ℝ)) / (m + wannierPlanarEnergy (0, 0) n) : ℝ) : ℂ)‖ ≤ 1 + m⁻¹ := by
  let q := 2 * Real.pi * (n j : ℝ)
  let d := wannierPlanarEnergy (0, 0) n
  have hd : 0 ≤ d := WannierPlanarFourier.energy_nonneg _ _
  have hp : 0 < m + d := by linarith
  have hq : q^2 ≤ d := by
    fin_cases j <;> simp [q, d, wannierPlanarEnergy] <;> nlinarith [sq_nonneg (2 * Real.pi * (n 0 : ℝ)), sq_nonneg (2 * Real.pi * (n 1 : ℝ))]
  have hAbs : |q| ≤ 1 + d := by
    nlinarith [sq_abs q, sq_nonneg (|q| - 1)]
  change ‖((q / (m + d) : ℝ) : ℂ)‖ ≤ 1 + m⁻¹
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  have hmi : m * m⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
  have hdi := mul_nonneg hd (inv_nonneg.mpr hm.le)
  nlinarith

end Coelestis.SolidElectronic
