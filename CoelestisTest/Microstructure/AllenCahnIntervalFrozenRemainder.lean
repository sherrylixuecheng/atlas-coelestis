import Coelestis.Microstructure.AllenCahnIntervalFrozenRemainder

/-! MK-14 · A linearly ramped unit Fourier force has a summable frozen remainder. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped Interval

example :
    let g : ℝ → AllenCahnIntervalL2 := fun s => s • AddCircle.fourierBasis (1 : ℤ)
    Summable (fun k : ℤ => ‖∫ s in (0 : ℝ)..1,
      (((k : ℝ) * Real.pi) ^ 2 : ℝ) * (Real.exp (-((k : ℝ) * Real.pi) ^ 2 * (1 - s)) : ℂ) *
        (allenCahnIntervalFourier (g s) k - allenCahnIntervalFourier (g 1) k)‖) := by
  let e : AllenCahnIntervalL2 := AddCircle.fourierBasis (1 : ℤ)
  let g : ℝ → AllenCahnIntervalL2 := fun s => s • e
  have hg : Continuous g := continuous_id.smul continuous_const
  have hNorm : ‖e‖ = 1 :=
    (AddCircle.fourierBasis (T := (2 : ℝ))).orthonormal.norm_eq_one (1 : ℤ)
  have hHolder (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hst : s ≤ t) : ‖g s - g t‖ ≤ 1 * Real.sqrt (t - s) := by
    change ‖s • e - t • e‖ ≤ _
    rw [← sub_smul, norm_smul, hNorm, mul_one, one_mul, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    have hRange : t - s ≤ 1 := by linarith [hs.1, ht.2]
    have hRoot : Real.sqrt (t - s) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hRange
    calc
      t - s = Real.sqrt (t - s) * Real.sqrt (t - s) := by
        rw [← pow_two, Real.sq_sqrt (sub_nonneg.mpr hst)]
      _ ≤ Real.sqrt (t - s) := mul_le_of_le_one_right (Real.sqrt_nonneg _) hRoot
  obtain ⟨K, hK, h⟩ := allenCahn_interval_frozen_remainder_sum_le 1 1 1
    (by norm_num) (by norm_num) g hg hHolder
  have hSum := (h 1 (by constructor <;> norm_num)).1
  simpa only [div_one] using hSum

end Coelestis.Microstructure
