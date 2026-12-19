import Coelestis.SolidElectronic.EffectiveMassContinuumWindow

open Coelestis.SolidElectronic
open Set MeasureTheory

-- Constant Fourier kernel and constant envelope on a window of length two.
example :
    continuumEnvelopeAction (-1) 1 (fun _ => 3) (fun _ => 2) (fun _ => 1) 0 = 7 := by
  rw [continuumEnvelopeAction, setIntegral_const, Real.volume_real_Icc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
  norm_num [Complex.real_smul]

-- A flat zero band with the constant unit Bloch state admits a nonzero solution.
example :
    (0 : ℂ →ₗ[ℂ] ℂ) (1 : ℂ) + (∫ q in Icc (-1 : ℝ) 1, (0 : ℂ) • (1 : ℂ)) =
      (0 : ℂ) • (1 : ℂ) := by simp
