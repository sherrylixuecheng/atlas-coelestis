import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import PhotoLean.Forster.Basic

/-!
# SP-07 · Isotropic average of the orientation factor and static against dynamic averaging

**Theory.** Donor and acceptor dipoles have independent isotropic directions, described by polar
angles `θD, θA` from the separation axis and a relative azimuth `φ`, with weight
`sin θD sin θA dθD dθA dφ / (8π)`. The orientation factor is PhotoLean's `kappaSq`.

**Results.** The average of `kappaSq` is exactly `2/3` (`kappaSq_isotropic_average`). For a
finite ensemble of fixed orientations the mean transfer efficiency is at most the efficiency at
the mean `κ²` (`static_efficiency_le_dynamic`), so `2/3` belongs to the fast-rotation (dynamic)
regime; `static_efficiency_lt_witness` shows that the inequality can be strict.

**Proof sketch.** Three applications of the fundamental theorem of calculus with explicit
antiderivatives; the second result is the tangent-line bound for the concave function
`k ↦ C k/(C k + R⁶)`.

**Not covered.** Restricted orientation ranges, orientational correlation, rotation at
intermediate rates.
Catalogue id: SP-07 (extension). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Spectroscopy

open PhotoLean.Forster

private lemma integral_azimuth (s c w : ℝ) :
    ∫ φ in (0 : ℝ)..2 * Real.pi, (s * Real.cos φ - c) ^ 2 * w =
      (Real.pi * s ^ 2 + 2 * Real.pi * c ^ 2) * w := by
  have hDeriv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun y : ℝ => (s ^ 2 * ((y + Real.sin y * Real.cos y) / 2) -
        2 * s * c * Real.sin y + c ^ 2 * y) * w) ((s * Real.cos φ - c) ^ 2 * w) φ := by
    intro φ _
    have h1 : HasDerivAt (fun y : ℝ => Real.sin y * Real.cos y)
        (Real.cos φ * Real.cos φ + Real.sin φ * (-Real.sin φ)) φ :=
      (Real.hasDerivAt_sin φ).mul (Real.hasDerivAt_cos φ)
    have h2 : HasDerivAt (fun y : ℝ => s ^ 2 * ((y + Real.sin y * Real.cos y) / 2))
        (s ^ 2 * ((1 + (Real.cos φ * Real.cos φ + Real.sin φ * (-Real.sin φ))) / 2)) φ :=
      (((hasDerivAt_id' φ).add h1).div_const 2).const_mul (s ^ 2)
    have h3 : HasDerivAt (fun y : ℝ => 2 * s * c * Real.sin y) (2 * s * c * Real.cos φ) φ :=
      (Real.hasDerivAt_sin φ).const_mul (2 * s * c)
    have h4 : HasDerivAt (fun y : ℝ => c ^ 2 * y) (c ^ 2 * 1) φ :=
      (hasDerivAt_id' φ).const_mul (c ^ 2)
    refine (((h2.sub h3).add h4).mul_const w).congr_deriv ?_
    have hSq : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq φ]
    linear_combination (-(s ^ 2 * w / 2)) * hSq
  have hCont : Continuous fun φ : ℝ => (s * Real.cos φ - c) ^ 2 * w := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hCont.intervalIntegrable _ _)]
  simp only [Real.sin_two_pi, Real.sin_zero]
  ring

private lemma integral_polar (P Q : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi,
      (P * Real.sin θ ^ 3 + Q * (Real.cos θ ^ 2 * Real.sin θ)) = P * (4 / 3) + Q * (2 / 3) := by
  have hDeriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun y : ℝ => P * (Real.cos y ^ 3 / 3 - Real.cos y) + Q * (-(Real.cos y ^ 3 / 3)))
        (P * Real.sin θ ^ 3 + Q * (Real.cos θ ^ 2 * Real.sin θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun y : ℝ => Real.cos y ^ 3 / 3)
        (-(Real.cos θ ^ 2 * Real.sin θ)) θ :=
      (((Real.hasDerivAt_cos θ).fun_pow 3).div_const 3).congr_deriv (by
        first | (norm_num; ring1) | (push_cast; ring1))
    refine (((h1.sub (Real.hasDerivAt_cos θ)).const_mul P).add
      (h1.neg.const_mul Q)).congr_deriv ?_
    have hSq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    linear_combination (-(P * Real.sin θ)) * hSq
  have hCont : Continuous fun θ : ℝ =>
      P * Real.sin θ ^ 3 + Q * (Real.cos θ ^ 2 * Real.sin θ) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hCont.intervalIntegrable _ _)]
  simp only [Real.cos_pi, Real.cos_zero]
  ring

/-- The isotropic average of the orientation factor is `2/3`. -/
theorem kappaSq_isotropic_average :
    1 / (8 * Real.pi) * (∫ θD in (0 : ℝ)..Real.pi, ∫ θA in (0 : ℝ)..Real.pi,
      ∫ φ in (0 : ℝ)..2 * Real.pi, kappaSq θD θA φ * (Real.sin θD * Real.sin θA)) = 2 / 3 := by
  have hPhi : ∀ θD θA : ℝ,
      (∫ φ in (0 : ℝ)..2 * Real.pi, kappaSq θD θA φ * (Real.sin θD * Real.sin θA)) =
        Real.pi * Real.sin θD ^ 3 * Real.sin θA ^ 3 +
          8 * Real.pi * (Real.cos θD ^ 2 * Real.sin θD) * (Real.cos θA ^ 2 * Real.sin θA) := by
    intro θD θA
    have h := integral_azimuth (Real.sin θD * Real.sin θA) (2 * Real.cos θD * Real.cos θA)
      (Real.sin θD * Real.sin θA)
    simp only [kappaSq]
    rw [h]
    ring
  have hA : ∀ θD : ℝ, (∫ θA in (0 : ℝ)..Real.pi,
      (Real.pi * Real.sin θD ^ 3 * Real.sin θA ^ 3 +
        8 * Real.pi * (Real.cos θD ^ 2 * Real.sin θD) * (Real.cos θA ^ 2 * Real.sin θA))) =
      4 / 3 * Real.pi * Real.sin θD ^ 3 +
        16 / 3 * Real.pi * (Real.cos θD ^ 2 * Real.sin θD) := by
    intro θD
    rw [integral_polar]
    ring
  simp only [hPhi, hA]
  rw [integral_polar]
  have hPi : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring1) | field_simp

/-- Mean efficiency of fixed orientations is at most the efficiency at the mean `κ²`. -/
theorem static_efficiency_le_dynamic {ι : Type*} [Fintype ι] {w κ : ι → ℝ} {C R : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hSum : ∑ i, w i = 1) (hκ : ∀ i, 0 ≤ κ i) (hC : 0 < C) (hR : 0 < R) :
    ∑ i, w i * fretEff6 (C * κ i) R ≤ fretEff6 (C * ∑ i, w i * κ i) R := by
  set m := ∑ i, w i * κ i with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hκ i)
  have hρ : 0 < R ^ 6 := pow_pos hR 6
  have hD : 0 < C * m + R ^ 6 := add_pos_of_nonneg_of_pos (mul_nonneg hC.le hm0) hρ
  have hTangent : ∀ i, fretEff6 (C * κ i) R ≤
      fretEff6 (C * m) R + C * R ^ 6 / (C * m + R ^ 6) ^ 2 * (κ i - m) := by
    intro i
    have hDi : 0 < C * κ i + R ^ 6 :=
      add_pos_of_nonneg_of_pos (mul_nonneg hC.le (hκ i)) hρ
    have hDiff : fretEff6 (C * m) R + C * R ^ 6 / (C * m + R ^ 6) ^ 2 * (κ i - m) -
        fretEff6 (C * κ i) R =
        C ^ 2 * R ^ 6 * (κ i - m) ^ 2 / ((C * m + R ^ 6) ^ 2 * (C * κ i + R ^ 6)) := by
      unfold fretEff6
      have h1 := hD.ne'
      have h2 := hDi.ne'
      first | (field_simp; ring1) | field_simp
    have hNonneg : 0 ≤ C ^ 2 * R ^ 6 * (κ i - m) ^ 2 /
        ((C * m + R ^ 6) ^ 2 * (C * κ i + R ^ 6)) := by positivity
    linarith
  have hZero : ∑ i, w i * (κ i - m) = 0 := by
    have h : ∑ i, w i * (κ i - m) = ∑ i, w i * κ i - (∑ i, w i) * m := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h, hSum, ← hm]
    ring
  calc ∑ i, w i * fretEff6 (C * κ i) R
      ≤ ∑ i, w i * (fretEff6 (C * m) R + C * R ^ 6 / (C * m + R ^ 6) ^ 2 * (κ i - m)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hTangent i) (hw i)
    _ = (∑ i, w i) * fretEff6 (C * m) R +
          C * R ^ 6 / (C * m + R ^ 6) ^ 2 * ∑ i, w i * (κ i - m) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = fretEff6 (C * m) R := by
        rw [hSum, hZero]
        ring

/-- Half of the pairs at `κ² = 0` and half at `κ² = 4`: the static mean is `2/5`, the value at
the mean `κ² = 2` is `2/3` (`C = R = 1`). -/
theorem static_efficiency_lt_witness :
    1 / 2 * fretEff6 (1 * 0) 1 + 1 / 2 * fretEff6 (1 * 4) 1 = 2 / 5 ∧
      fretEff6 (1 * (1 / 2 * 0 + 1 / 2 * 4)) 1 = 2 / 3 := by
  constructor <;> norm_num [fretEff6]

end Coelestis.Spectroscopy
