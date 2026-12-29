import Coelestis.Microstructure.AllenCahnIntervalMild
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# MK-14 · Exact norm of real odd interval extension

The normalized Haar measure on the period-two circle gives half the
Lebesgue norm-squared integral over a fundamental interval. The odd
reflection duplicates the positive-half integral, so these two factors
cancel. Odd extension is consequently an isometry from the real
unit-interval `L²` classes into the Fourier circle. Its Fourier
coordinates are those of the real odd sector used by the heat integral.

The proof concerns the measure-theoretic representation of the interval
and does not require values at either endpoint.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal NNReal Topology Interval ComplexConjugate

namespace Coelestis.Microstructure

local notation "PositiveIntervalL2" => Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))

/-- Odd extension of a real interval equivalence class to the Fourier circle. -/
noncomputable def allenCahnOddExtend (v : PositiveIntervalL2) : AllenCahnIntervalL2 :=
  oddIntervalL2 v (Lp.memLp v)

set_option maxHeartbeats 1000000 in
/-- The real interval norm is preserved exactly by odd extension
with normalized Haar measure on the period-two circle. -/
theorem allenCahn_odd_interval_norm (g : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    ‖oddIntervalL2 g hg‖ = ‖hg.toLp g‖ := by
  let G := oddZeroExtension g
  let Q := fun x : ℝ => ‖G x‖ ^ 2
  have hG : MemLp G 2 volume := memLp_oddZeroExtension hg
  have hQ : Integrable Q volume :=
    (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  have hNeg : (∫ x in (-1 : ℝ)..0, Q x) = ∫ x in (0 : ℝ)..1, Q x := by
    rw [← show (∫ x in (0 : ℝ)..1, Q (-x)) = ∫ x in (-1 : ℝ)..0, Q x from by
      simpa only [neg_zero] using
        (intervalIntegral.integral_comp_neg (f := Q) (a := (0 : ℝ)) (b := 1))]
    simp only [Q, G, oddZeroExtension_neg, norm_neg]
  have hPos : (∫ x in (0 : ℝ)..1, Q x) = ∫ x, ‖g x‖ ^ 2 ∂volume.restrict (Ioc (0 : ℝ) 1) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    simp only [Q, G, oddZeroExtension_of_mem ⟨hx.1, hx.2.le⟩]
  have hBoth :
      (∫ x : AddCircle (2 : ℝ), ‖oddIntervalFunction g x‖ ^ 2) = ∫ x in (-1 : ℝ)..1, Q x := by
    rw [← AddCircle.intervalIntegral_preimage (2 : ℝ) (-1)]
    rw [show (-1 : ℝ) + 2 = 1 by norm_num]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    change ‖AddCircle.liftIoc 2 (-1) (fun y => (G y : ℂ)) (x : AddCircle (2 : ℝ))‖ ^ 2 = Q x
    have hMem : x ∈ Ioc (-1 : ℝ) (-1 + 2) := ⟨hx.1, by norm_num; exact hx.2.le⟩
    rw [AddCircle.liftIoc_coe_apply hMem, Complex.norm_real]
  have hHaar :
      (∫ x : AddCircle (2 : ℝ), ‖oddIntervalFunction g x‖ ^ 2 ∂haarAddCircle) =
        ∫ x, ‖g x‖ ^ 2 ∂volume.restrict (Ioc (0 : ℝ) 1) := by
    rw [AddCircle.integral_haarAddCircle, hBoth,
      ← intervalIntegral.integral_add_adjacent_intervals (hQ.intervalIntegrable (a := -1) (b := 0))
        (hQ.intervalIntegrable (a := 0) (b := 1)), hNeg, hPos]
    rw [smul_eq_mul]
    ring
  have hOdd := memLp_oddIntervalFunction hg
  change ‖hOdd.toLp (oddIntervalFunction g)‖ = ‖hg.toLp g‖
  rw [Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hOdd.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, hHaar]

private theorem odd_interval_map_sub (v w : PositiveIntervalL2) :
    allenCahnOddExtend (v - w) = allenCahnOddExtend v - allenCahnOddExtend w := by
  apply AddCircle.fourierBasis.repr.injective
  ext k
  simp only [map_sub, lp.coeFn_sub, Pi.sub_apply, AddCircle.fourierBasis_repr, allenCahnOddExtend,
    fourierCoeff_oddIntervalL2]
  let K := fun x : ℝ => Real.sin ((k : ℝ) * Real.pi * x)
  have hK : Continuous K := by unfold K; fun_prop
  have hInt (u : PositiveIntervalL2) :
      IntervalIntegrable (fun x => u x * K x) volume 0 1 := by
    have hU : IntervalIntegrable (fun x => u x) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ((Lp.memLp u).integrable (by norm_num))
    simpa only [mul_comm] using hU.continuousOn_mul hK.continuousOn
  have hDiff :
      (∫ x in (0 : ℝ)..1, (v - w) x * K x) =
        (∫ x in (0 : ℝ)..1, v x * K x) - ∫ x in (0 : ℝ)..1, w x * K x := by
    rw [← intervalIntegral.integral_sub (hInt v) (hInt w)]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le zero_le_one]
    filter_upwards [Lp.coeFn_sub v w] with x hx
    simp only [hx, Pi.sub_apply, sub_mul]
  change -Complex.I * (((∫ x in (0 : ℝ)..1, (v - w) x * K x) : ℝ) : ℂ) =
    -Complex.I * (((∫ x in (0 : ℝ)..1, v x * K x) : ℝ) : ℂ) -
      -Complex.I * (((∫ x in (0 : ℝ)..1, w x * K x) : ℝ) : ℂ)
  rw [hDiff, Complex.ofReal_sub, mul_sub]

/-- The odd-extension map on real interval classes preserves distances. -/
theorem allenCahn_odd_interval_isometry : Isometry allenCahnOddExtend := by
  apply Isometry.of_dist_eq
  intro v w
  rw [dist_eq_norm, dist_eq_norm, ← odd_interval_map_sub]
  change ‖oddIntervalL2 (⇑(v - w)) (Lp.memLp (v - w))‖ = ‖v - w‖
  rw [allenCahn_odd_interval_norm, Lp.toLp_coeFn]

/-- Odd extension of a real interval state supplies precisely the
Fourier symmetry required of inputs to the real sine evolution. -/
theorem allenCahn_odd_interval_sector (v : PositiveIntervalL2) :
    allenCahnIntervalOddReal (allenCahnOddExtend v) := by
  intro k
  have hCoef (j : ℤ) : allenCahnIntervalFourier (allenCahnOddExtend v) j =
      -Complex.I * (∫ x in (0 : ℝ)..1, v x * Real.sin ((j : ℝ) * Real.pi * x) : ℝ) := by
    unfold allenCahnIntervalFourier allenCahnOddExtend
    rw [AddCircle.fourierBasis_repr, fourierCoeff_oddIntervalL2]
  constructor
  · rw [hCoef (-k), hCoef k]
    have hNeg : (∫ x in (0 : ℝ)..1, v x * Real.sin (((-k : ℤ) : ℝ) * Real.pi * x)) =
        -(∫ x in (0 : ℝ)..1, v x * Real.sin ((k : ℝ) * Real.pi * x)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [show (((-k : ℤ) : ℝ) * Real.pi * x) = -((k : ℝ) * Real.pi * x) by push_cast; ring,
        Real.sin_neg, mul_neg]
    rw [hNeg, Complex.ofReal_neg, mul_neg]
  · rw [hCoef k]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring

end Coelestis.Microstructure
