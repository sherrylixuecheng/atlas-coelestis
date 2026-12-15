import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp

/-!
# Spherical cotangents and the phase minimum

Trigonometric inequalities yield monotonicity of the minimum over the elliptope as the mixing angle varies.
-/

namespace A4Proof.P06c

open Real Set Filter Topology

/-! ## 1. Spherical Cotangent Identity (`P06-L5`) and Cotangent Sum Formula -/

/-- The spherical cosine quantity `C(r₁, r₂, r₃) = (r₁² + r₂² + r₃² - 1) / (2 r₁ r₂ r₃)`. -/
noncomputable def sphC (r1 r2 r3 : ℝ) : ℝ :=
  (r1 ^ 2 + r2 ^ 2 + r3 ^ 2 - 1) / (2 * r1 * r2 * r3)

/-- The spherical cotangent argument `D₁ = (r₁ - C r₂ r₃) / (s r₂ r₃)`. -/
noncomputable def sphD (r1 r2 r3 : ℝ) : ℝ :=
  let C := sphC r1 r2 r3
  let s := Real.sqrt (1 - C ^ 2)
  (r1 - C * r2 * r3) / (s * r2 * r3)

/-- The spherical angle `β(D) = π/2 - arctan(D) ∈ (0, π)`. -/
noncomputable def sphBeta (D : ℝ) : ℝ :=
  Real.pi / 2 - Real.arctan D

lemma sphBeta_pos (D : ℝ) : 0 < sphBeta D := by
  unfold sphBeta
  linarith [Real.arctan_lt_pi_div_two D]

lemma sphBeta_lt_pi (D : ℝ) : sphBeta D < Real.pi := by
  unfold sphBeta
  linarith [Real.neg_pi_div_two_lt_arctan D]

lemma sin_sphBeta (D : ℝ) : Real.sin (sphBeta D) = 1 / Real.sqrt (1 + D ^ 2) := by
  unfold sphBeta
  rw [Real.sin_pi_div_two_sub, Real.cos_arctan]

lemma cos_sphBeta (D : ℝ) : Real.cos (sphBeta D) = D / Real.sqrt (1 + D ^ 2) := by
  unfold sphBeta
  rw [Real.cos_pi_div_two_sub, Real.sin_arctan]

lemma sin_add_add (a b c : ℝ) :
    Real.sin (a + b + c) =
      Real.sin a * Real.cos b * Real.cos c +
      Real.cos a * Real.sin b * Real.cos c +
      Real.cos a * Real.cos b * Real.sin c -
      Real.sin a * Real.sin b * Real.sin c := by
  rw [Real.sin_add, Real.sin_add, Real.cos_add]
  ring

lemma cos_add_add (a b c : ℝ) :
    Real.cos (a + b + c) =
      Real.cos a * Real.cos b * Real.cos c -
      Real.cos a * Real.sin b * Real.sin c -
      Real.sin a * Real.cos b * Real.sin c -
      Real.sin a * Real.sin b * Real.cos c := by
  rw [Real.cos_add, Real.cos_add, Real.sin_add]
  ring

lemma sphD_eq_alt {r1 r2 r3 : ℝ} (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (hr3 : r3 ≠ 0) :
    sphD r1 r2 r3 =
      (1 + r1 ^ 2 - r2 ^ 2 - r3 ^ 2) /
        (2 * r1 * r2 * r3 * Real.sqrt (1 - (sphC r1 r2 r3) ^ 2)) := by
  unfold sphD sphC
  by_cases hs : Real.sqrt (1 - ((r1 ^ 2 + r2 ^ 2 + r3 ^ 2 - 1) / (2 * r1 * r2 * r3)) ^ 2) = 0
  · simp [hs]
  · field_simp [hr1, hr2, hr3, hs]
    ring

lemma sphD_sq_add_one {r1 r2 r3 : ℝ}
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3)
    (hC1 : -1 < sphC r1 r2 r3) (hC2 : sphC r1 r2 r3 < 1) :
    (sphD r1 r2 r3) ^ 2 + 1 =
      (1 - r2 ^ 2) * (1 - r3 ^ 2) /
        (r2 ^ 2 * r3 ^ 2 * (1 - (sphC r1 r2 r3) ^ 2)) := by
  have hs2_pos : 0 < 1 - (sphC r1 r2 r3) ^ 2 := by nlinarith
  have hs_pos : 0 < Real.sqrt (1 - (sphC r1 r2 r3) ^ 2) := Real.sqrt_pos.mpr hs2_pos
  have hs_sq : (Real.sqrt (1 - (sphC r1 r2 r3) ^ 2)) ^ 2 = 1 - (sphC r1 r2 r3) ^ 2 :=
    Real.sq_sqrt hs2_pos.le
  rw [sphD_eq_alt hr1.ne' hr2.ne' hr3.ne']
  rw [div_pow, mul_pow, hs_sq]
  unfold sphC at hs2_pos ⊢
  set Δ := 4 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2 - (r1 ^ 2 + r2 ^ 2 + r3 ^ 2 - 1) ^ 2
  have hq : 1 - ((r1 ^ 2 + r2 ^ 2 + r3 ^ 2 - 1) / (2 * r1 * r2 * r3)) ^ 2 =
      Δ / (4 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2) := by
    dsimp only [Δ]; field_simp [hr1.ne', hr2.ne', hr3.ne']; ring
  have hden_pos : 0 < Δ := by
    rw [hq] at hs2_pos
    have h4 : 0 < 4 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2 := by positivity
    exact ((div_pos_iff.mp hs2_pos).resolve_right (fun h => by linarith [h.2])).1
  rw [hq]
  have hclean :
      (1 + r1 ^ 2 - r2 ^ 2 - r3 ^ 2) ^ 2 /
        ((2 * r1 * r2 * r3) ^ 2 * (Δ / (4 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2))) + 1 =
      ((1 + r1 ^ 2 - r2 ^ 2 - r3 ^ 2) ^ 2 + Δ) / Δ := by
    field_simp [hr1.ne', hr2.ne', hr3.ne', hden_pos.ne']; ring
  have hclean2 :
      (1 - r2 ^ 2) * (1 - r3 ^ 2) / (r2 ^ 2 * r3 ^ 2 * (Δ / (4 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2))) =
      4 * r1 ^ 2 * (1 - r2 ^ 2) * (1 - r3 ^ 2) / Δ := by
    field_simp [hr1.ne', hr2.ne', hr3.ne', hden_pos.ne']
  rw [hclean, hclean2]
  congr 1
  dsimp only [Δ]; ring

lemma sphC_symm2 (r1 r2 r3 : ℝ) : sphC r2 r3 r1 = sphC r1 r2 r3 := by
  unfold sphC; ring

lemma sphC_symm3 (r1 r2 r3 : ℝ) : sphC r3 r1 r2 = sphC r1 r2 r3 := by
  unfold sphC; ring

lemma sphD_pair_sum_sub_one {r1 r2 r3 : ℝ}
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3)
    (hC1 : -1 < sphC r1 r2 r3) (hC2 : sphC r1 r2 r3 < 1) :
    let D1 := sphD r1 r2 r3
    let D2 := sphD r2 r3 r1
    let D3 := sphD r3 r1 r2
    D1 * D2 + D2 * D3 + D3 * D1 - 1 =
      (1 - r1 ^ 2) * (1 - r2 ^ 2) * (1 - r3 ^ 2) /
        (r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * (1 - (sphC r1 r2 r3) ^ 2)) := by
  have hs2_pos : 0 < 1 - (sphC r1 r2 r3) ^ 2 := by nlinarith
  have hs_sq : (Real.sqrt (1 - (sphC r1 r2 r3) ^ 2)) ^ 2 = 1 - (sphC r1 r2 r3) ^ 2 :=
    Real.sq_sqrt hs2_pos.le
  dsimp only
  rw [sphD_eq_alt hr1.ne' hr2.ne' hr3.ne',
      sphD_eq_alt hr2.ne' hr3.ne' hr1.ne',
      sphD_eq_alt hr3.ne' hr1.ne' hr2.ne',
      sphC_symm2 r1 r2 r3, sphC_symm3 r1 r2 r3]
  set s := Real.sqrt (1 - (sphC r1 r2 r3) ^ 2)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hs2_pos).ne'
  have h1 :
      (1 + r1 ^ 2 - r2 ^ 2 - r3 ^ 2) / (2 * r1 * r2 * r3 * s) *
        ((1 + r2 ^ 2 - r3 ^ 2 - r1 ^ 2) / (2 * r2 * r3 * r1 * s)) +
      (1 + r2 ^ 2 - r3 ^ 2 - r1 ^ 2) / (2 * r2 * r3 * r1 * s) *
        ((1 + r3 ^ 2 - r1 ^ 2 - r2 ^ 2) / (2 * r3 * r1 * r2 * s)) +
      (1 + r3 ^ 2 - r1 ^ 2 - r2 ^ 2) / (2 * r3 * r1 * r2 * s) *
        ((1 + r1 ^ 2 - r2 ^ 2 - r3 ^ 2) / (2 * r1 * r2 * r3 * s)) - 1 =
      ((1 + r1 ^ 2 - r2 ^ 2 - r3 ^ 2) * (1 + r2 ^ 2 - r3 ^ 2 - r1 ^ 2) +
       (1 + r2 ^ 2 - r3 ^ 2 - r1 ^ 2) * (1 + r3 ^ 2 - r1 ^ 2 - r2 ^ 2) +
       (1 + r3 ^ 2 - r1 ^ 2 - r2 ^ 2) * (1 + r1 ^ 2 - r2 ^ 2 - r3 ^ 2) -
       4 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * s ^ 2) / (4 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * s ^ 2) := by
    field_simp [hr1.ne', hr2.ne', hr3.ne', hs_ne]
    ring
  rw [h1, hs_sq]
  unfold sphC at hs2_pos ⊢
  set Δ := 4 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2 - (r1 ^ 2 + r2 ^ 2 + r3 ^ 2 - 1) ^ 2
  have hq : 1 - ((r1 ^ 2 + r2 ^ 2 + r3 ^ 2 - 1) / (2 * r1 * r2 * r3)) ^ 2 =
      Δ / (4 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2) := by
    dsimp only [Δ]; field_simp [hr1.ne', hr2.ne', hr3.ne']; ring
  have hden_pos : 0 < Δ := by
    rw [hq] at hs2_pos
    have h4 : 0 < 4 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2 := by positivity
    exact ((div_pos_iff.mp hs2_pos).resolve_right (fun h => by linarith [h.2])).1
  rw [hq]
  have hlhs :
      ((1 + r1 ^ 2 - r2 ^ 2 - r3 ^ 2) * (1 + r2 ^ 2 - r3 ^ 2 - r1 ^ 2) +
       (1 + r2 ^ 2 - r3 ^ 2 - r1 ^ 2) * (1 + r3 ^ 2 - r1 ^ 2 - r2 ^ 2) +
       (1 + r3 ^ 2 - r1 ^ 2 - r2 ^ 2) * (1 + r1 ^ 2 - r2 ^ 2 - r3 ^ 2) -
       4 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * (Δ / (4 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2))) /
        (4 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * (Δ / (4 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2))) =
      ((1 + r1 ^ 2 - r2 ^ 2 - r3 ^ 2) * (1 + r2 ^ 2 - r3 ^ 2 - r1 ^ 2) +
       (1 + r2 ^ 2 - r3 ^ 2 - r1 ^ 2) * (1 + r3 ^ 2 - r1 ^ 2 - r2 ^ 2) +
       (1 + r3 ^ 2 - r1 ^ 2 - r2 ^ 2) * (1 + r1 ^ 2 - r2 ^ 2 - r3 ^ 2) - Δ) / Δ := by
    field_simp [hr1.ne', hr2.ne', hr3.ne', hden_pos.ne']
  have hrhs :
      (1 - r1 ^ 2) * (1 - r2 ^ 2) * (1 - r3 ^ 2) /
        (r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * (Δ / (4 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2))) =
      4 * (1 - r1 ^ 2) * (1 - r2 ^ 2) * (1 - r3 ^ 2) / Δ := by
    field_simp [hr1.ne', hr2.ne', hr3.ne', hden_pos.ne']
  rw [hlhs, hrhs]
  congr 1
  dsimp only [Δ]; ring

lemma sphD_prod_sub_sum {r1 r2 r3 : ℝ}
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3)
    (hC1 : -1 < sphC r1 r2 r3) (hC2 : sphC r1 r2 r3 < 1) :
    let C := sphC r1 r2 r3
    let s := Real.sqrt (1 - C ^ 2)
    let D1 := sphD r1 r2 r3
    let D2 := sphD r2 r3 r1
    let D3 := sphD r3 r1 r2
    D1 * D2 * D3 - (D1 + D2 + D3) =
      -((1 - r1 ^ 2) * (1 - r2 ^ 2) * (1 - r3 ^ 2) * C) /
        (r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * s ^ 3) := by
  have hs2_pos : 0 < 1 - (sphC r1 r2 r3) ^ 2 := by nlinarith
  have hs_sq : (Real.sqrt (1 - (sphC r1 r2 r3) ^ 2)) ^ 2 = 1 - (sphC r1 r2 r3) ^ 2 :=
    Real.sq_sqrt hs2_pos.le
  dsimp only
  rw [sphD_eq_alt hr1.ne' hr2.ne' hr3.ne',
      sphD_eq_alt hr2.ne' hr3.ne' hr1.ne',
      sphD_eq_alt hr3.ne' hr1.ne' hr2.ne',
      sphC_symm2 r1 r2 r3, sphC_symm3 r1 r2 r3]
  set s := Real.sqrt (1 - (sphC r1 r2 r3) ^ 2)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hs2_pos).ne'
  have h1 :
      (1 + r1 ^ 2 - r2 ^ 2 - r3 ^ 2) / (2 * r1 * r2 * r3 * s) *
        ((1 + r2 ^ 2 - r3 ^ 2 - r1 ^ 2) / (2 * r2 * r3 * r1 * s)) *
        ((1 + r3 ^ 2 - r1 ^ 2 - r2 ^ 2) / (2 * r3 * r1 * r2 * s)) -
      ((1 + r1 ^ 2 - r2 ^ 2 - r3 ^ 2) / (2 * r1 * r2 * r3 * s) +
       (1 + r2 ^ 2 - r3 ^ 2 - r1 ^ 2) / (2 * r2 * r3 * r1 * s) +
       (1 + r3 ^ 2 - r1 ^ 2 - r2 ^ 2) / (2 * r3 * r1 * r2 * s)) =
      ((1 + r1 ^ 2 - r2 ^ 2 - r3 ^ 2) * (1 + r2 ^ 2 - r3 ^ 2 - r1 ^ 2) *
        (1 + r3 ^ 2 - r1 ^ 2 - r2 ^ 2) -
       4 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * s ^ 2 *
        ((1 + r1 ^ 2 - r2 ^ 2 - r3 ^ 2) + (1 + r2 ^ 2 - r3 ^ 2 - r1 ^ 2) +
         (1 + r3 ^ 2 - r1 ^ 2 - r2 ^ 2))) / (8 * r1 ^ 3 * r2 ^ 3 * r3 ^ 3 * s ^ 3) := by
    field_simp [hr1.ne', hr2.ne', hr3.ne', hs_ne]
    ring
  rw [h1]
  have hnum :
      (1 + r1 ^ 2 - r2 ^ 2 - r3 ^ 2) * (1 + r2 ^ 2 - r3 ^ 2 - r1 ^ 2) *
        (1 + r3 ^ 2 - r1 ^ 2 - r2 ^ 2) -
      4 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * s ^ 2 *
        ((1 + r1 ^ 2 - r2 ^ 2 - r3 ^ 2) + (1 + r2 ^ 2 - r3 ^ 2 - r1 ^ 2) +
         (1 + r3 ^ 2 - r1 ^ 2 - r2 ^ 2)) =
      -8 * r1 * r2 * r3 * ((1 - r1 ^ 2) * (1 - r2 ^ 2) * (1 - r3 ^ 2) * sphC r1 r2 r3) := by
    rw [hs_sq]
    unfold sphC
    field_simp [hr1.ne', hr2.ne', hr3.ne']
    ring
  rw [hnum]
  field_simp [hr1.ne', hr2.ne', hr3.ne', hs_ne]

/-- **Lemma `P06-L5` (Spherical Cotangent Sum Identity)**:
For `r₁, r₂, r₃ ∈ (0, 1)` with `C = (r₁² + r₂² + r₃² - 1) / (2 r₁ r₂ r₃) ∈ (-1, 1)`,
letting `β_k = π/2 - arctan(D_k) ∈ (0, π)`, we have `β₁ + β₂ + β₃ = π/2 + arcsin C`. -/
theorem spherical_cotangent_sum {r1 r2 r3 : ℝ}
    (hr1 : 0 < r1) (hr1' : r1 < 1)
    (hr2 : 0 < r2) (hr2' : r2 < 1)
    (hr3 : 0 < r3) (hr3' : r3 < 1)
    (hC1 : -1 < sphC r1 r2 r3) (hC2 : sphC r1 r2 r3 < 1) :
    sphBeta (sphD r1 r2 r3) + sphBeta (sphD r2 r3 r1) + sphBeta (sphD r3 r1 r2) =
      Real.pi / 2 + Real.arcsin (sphC r1 r2 r3) := by
  set C := sphC r1 r2 r3
  set s := Real.sqrt (1 - C ^ 2)
  set D1 := sphD r1 r2 r3
  set D2 := sphD r2 r3 r1
  set D3 := sphD r3 r1 r2
  set b1 := sphBeta D1
  set b2 := sphBeta D2
  set b3 := sphBeta D3
  have hs2_pos : 0 < 1 - C ^ 2 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs2_pos
  have hq1 : 0 < 1 - r1 ^ 2 := by nlinarith
  have hq2 : 0 < 1 - r2 ^ 2 := by nlinarith
  have hq3 : 0 < 1 - r3 ^ 2 := by nlinarith
  have hP_pos : 0 < (1 - r1 ^ 2) * (1 - r2 ^ 2) * (1 - r3 ^ 2) := by positivity
  have h1sq : 1 + D1 ^ 2 = (1 - r2 ^ 2) * (1 - r3 ^ 2) / (r2 ^ 2 * r3 ^ 2 * (1 - C ^ 2)) := by
    linarith [sphD_sq_add_one hr1 hr2 hr3 hC1 hC2]
  have h2sq : 1 + D2 ^ 2 = (1 - r3 ^ 2) * (1 - r1 ^ 2) / (r3 ^ 2 * r1 ^ 2 * (1 - C ^ 2)) := by
    have h := sphD_sq_add_one hr2 hr3 hr1 (by rwa [sphC_symm2]) (by rwa [sphC_symm2])
    rw [sphC_symm2] at h; linarith
  have h3sq : 1 + D3 ^ 2 = (1 - r1 ^ 2) * (1 - r2 ^ 2) / (r1 ^ 2 * r2 ^ 2 * (1 - C ^ 2)) := by
    have h := sphD_sq_add_one hr3 hr1 hr2 (by rwa [sphC_symm3]) (by rwa [sphC_symm3])
    rw [sphC_symm3] at h; linarith
  have hrad_prod :
      Real.sqrt (1 + D1 ^ 2) * Real.sqrt (1 + D2 ^ 2) * Real.sqrt (1 + D3 ^ 2) =
        (1 - r1 ^ 2) * (1 - r2 ^ 2) * (1 - r3 ^ 2) / (r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * s ^ 3) := by
    have hsq_eq :
        (Real.sqrt (1 + D1 ^ 2) * Real.sqrt (1 + D2 ^ 2) * Real.sqrt (1 + D3 ^ 2)) ^ 2 =
        ((1 - r1 ^ 2) * (1 - r2 ^ 2) * (1 - r3 ^ 2) / (r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * s ^ 3)) ^ 2 := by
      have hd1 : 0 ≤ 1 + D1 ^ 2 := by positivity
      have hd2 : 0 ≤ 1 + D2 ^ 2 := by positivity
      have hd3 : 0 ≤ 1 + D3 ^ 2 := by positivity
      calc
        (Real.sqrt (1 + D1 ^ 2) * Real.sqrt (1 + D2 ^ 2) * Real.sqrt (1 + D3 ^ 2)) ^ 2
            = (1 + D1 ^ 2) * (1 + D2 ^ 2) * (1 + D3 ^ 2) := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hd1, Real.sq_sqrt hd2, Real.sq_sqrt hd3]
        _ = ((1 - r1 ^ 2) * (1 - r2 ^ 2) * (1 - r3 ^ 2)) ^ 2 /
              (r1 ^ 4 * r2 ^ 4 * r3 ^ 4 * (1 - C ^ 2) ^ 3) := by
              rw [h1sq, h2sq, h3sq]; field_simp [hr1.ne', hr2.ne', hr3.ne', hs2_pos.ne']
        _ = ((1 - r1 ^ 2) * (1 - r2 ^ 2) * (1 - r3 ^ 2) / (r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * s ^ 3)) ^ 2 := by
              have hss : (s ^ 3) ^ 2 = (1 - C ^ 2) ^ 3 := by
                have := Real.sq_sqrt hs2_pos.le
                calc (s ^ 3) ^ 2 = (s ^ 2) ^ 3 := by ring
                  _ = (1 - C ^ 2) ^ 3 := by rw [this]
              rw [div_pow, mul_pow, mul_pow, mul_pow, hss]; ring
    have hlhs_nn : 0 ≤ Real.sqrt (1 + D1 ^ 2) * Real.sqrt (1 + D2 ^ 2) * Real.sqrt (1 + D3 ^ 2) := by
      positivity
    have hrhs_nn : 0 ≤ (1 - r1 ^ 2) * (1 - r2 ^ 2) * (1 - r3 ^ 2) /
        (r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * s ^ 3) := by positivity
    nlinarith
  have hsin_prod :
      Real.sin b1 * Real.sin b2 * Real.sin b3 =
        r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * s ^ 3 / ((1 - r1 ^ 2) * (1 - r2 ^ 2) * (1 - r3 ^ 2)) := by
    rw [sin_sphBeta, sin_sphBeta, sin_sphBeta]
    have hdenom_pos : 0 < Real.sqrt (1 + D1 ^ 2) * Real.sqrt (1 + D2 ^ 2) * Real.sqrt (1 + D3 ^ 2) := by
      positivity
    calc 1 / Real.sqrt (1 + D1 ^ 2) * (1 / Real.sqrt (1 + D2 ^ 2)) * (1 / Real.sqrt (1 + D3 ^ 2))
        = 1 / (Real.sqrt (1 + D1 ^ 2) * Real.sqrt (1 + D2 ^ 2) * Real.sqrt (1 + D3 ^ 2)) := by
          field_simp [hdenom_pos.ne']
      _ = r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * s ^ 3 / ((1 - r1 ^ 2) * (1 - r2 ^ 2) * (1 - r3 ^ 2)) := by
          rw [hrad_prod]; field_simp [hP_pos.ne', hr1.ne', hr2.ne', hr3.ne', hs_pos.ne']
  have hsin_sum : Real.sin (b1 + b2 + b3) = s := by
    rw [sin_add_add, sin_sphBeta, sin_sphBeta, sin_sphBeta, cos_sphBeta, cos_sphBeta, cos_sphBeta]
    have hfac :
        1 / Real.sqrt (1 + D1 ^ 2) * (D2 / Real.sqrt (1 + D2 ^ 2)) * (D3 / Real.sqrt (1 + D3 ^ 2)) +
        D1 / Real.sqrt (1 + D1 ^ 2) * (1 / Real.sqrt (1 + D2 ^ 2)) * (D3 / Real.sqrt (1 + D3 ^ 2)) +
        D1 / Real.sqrt (1 + D1 ^ 2) * (D2 / Real.sqrt (1 + D2 ^ 2)) * (1 / Real.sqrt (1 + D3 ^ 2)) -
        1 / Real.sqrt (1 + D1 ^ 2) * (1 / Real.sqrt (1 + D2 ^ 2)) * (1 / Real.sqrt (1 + D3 ^ 2)) =
        (Real.sin b1 * Real.sin b2 * Real.sin b3) * (D1 * D2 + D2 * D3 + D3 * D1 - 1) := by
      rw [sin_sphBeta, sin_sphBeta, sin_sphBeta]; ring
    rw [hfac, hsin_prod, sphD_pair_sum_sub_one hr1 hr2 hr3 hC1 hC2]
    have hs_sq : s ^ 2 = 1 - C ^ 2 := Real.sq_sqrt hs2_pos.le
    rw [← hs_sq]
    field_simp [hP_pos.ne', hr1.ne', hr2.ne', hr3.ne', hs_pos.ne']
  have hcos_sum : Real.cos (b1 + b2 + b3) = -C := by
    rw [cos_add_add, sin_sphBeta, sin_sphBeta, sin_sphBeta, cos_sphBeta, cos_sphBeta, cos_sphBeta]
    have hfac :
        D1 / Real.sqrt (1 + D1 ^ 2) * (D2 / Real.sqrt (1 + D2 ^ 2)) * (D3 / Real.sqrt (1 + D3 ^ 2)) -
        D1 / Real.sqrt (1 + D1 ^ 2) * (1 / Real.sqrt (1 + D2 ^ 2)) * (1 / Real.sqrt (1 + D3 ^ 2)) -
        1 / Real.sqrt (1 + D1 ^ 2) * (D2 / Real.sqrt (1 + D2 ^ 2)) * (1 / Real.sqrt (1 + D3 ^ 2)) -
        1 / Real.sqrt (1 + D1 ^ 2) * (1 / Real.sqrt (1 + D2 ^ 2)) * (D3 / Real.sqrt (1 + D3 ^ 2)) =
        (Real.sin b1 * Real.sin b2 * Real.sin b3) * (D1 * D2 * D3 - (D1 + D2 + D3)) := by
      rw [sin_sphBeta, sin_sphBeta, sin_sphBeta]; ring
    rw [hfac, hsin_prod, sphD_prod_sub_sum hr1 hr2 hr3 hC1 hC2]
    change r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * s ^ 3 / ((1 - r1 ^ 2) * (1 - r2 ^ 2) * (1 - r3 ^ 2)) *
      (-((1 - r1 ^ 2) * (1 - r2 ^ 2) * (1 - r3 ^ 2) * C) /
        (r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * s ^ 3)) = -C
    field_simp [hP_pos.ne', hr1.ne', hr2.ne', hr3.ne', hs_pos.ne']
  -- Quadrant check: at most one D_k < 0, hence b1 + b2 + b3 < 2π
  have hsum_pos : 0 < b1 + b2 + b3 := by linarith [sphBeta_pos D1, sphBeta_pos D2, sphBeta_pos D3]
  have hnum_neg : ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 < c → -1 < sphC a b c → sphC a b c < 1 →
      sphD a b c < 0 → 1 + a ^ 2 - b ^ 2 - c ^ 2 < 0 := by
    intro a b c ha hb hc h1 h2 hD
    rw [sphD_eq_alt ha.ne' hb.ne' hc.ne'] at hD
    have hden : 0 < 2 * a * b * c * Real.sqrt (1 - (sphC a b c) ^ 2) := by
      have : 0 < 1 - (sphC a b c) ^ 2 := by nlinarith
      positivity
    by_contra h
    push Not at h
    linarith [div_nonneg h hden.le]
  have hnot_neg12 : ¬(D1 < 0 ∧ D2 < 0) := by
    rintro ⟨h1, h2⟩
    have hn1 := hnum_neg hr1 hr2 hr3 hC1 hC2 h1
    have hn2 := hnum_neg hr2 hr3 hr1 (by rwa [sphC_symm2 r1 r2 r3]) (by rwa [sphC_symm2 r1 r2 r3]) h2
    nlinarith
  have hnot_neg23 : ¬(D2 < 0 ∧ D3 < 0) := by
    rintro ⟨h2, h3⟩
    have hn2 := hnum_neg hr2 hr3 hr1 (by rwa [sphC_symm2 r1 r2 r3]) (by rwa [sphC_symm2 r1 r2 r3]) h2
    have hn3 := hnum_neg hr3 hr1 hr2 (by rwa [sphC_symm3 r1 r2 r3]) (by rwa [sphC_symm3 r1 r2 r3]) h3
    nlinarith
  have hnot_neg31 : ¬(D3 < 0 ∧ D1 < 0) := by
    rintro ⟨h3, h1⟩
    have hn3 := hnum_neg hr3 hr1 hr2 (by rwa [sphC_symm3 r1 r2 r3]) (by rwa [sphC_symm3 r1 r2 r3]) h3
    have hn1 := hnum_neg hr1 hr2 hr3 hC1 hC2 h1
    nlinarith
  have hle_half_of_nonneg : ∀ D : ℝ, 0 ≤ D → sphBeta D ≤ Real.pi / 2 := by
    intro D hD; unfold sphBeta
    have : 0 ≤ Real.arctan D := Real.arctan_nonneg.mpr hD
    linarith
  have hsum_lt_2pi : b1 + b2 + b3 < 2 * Real.pi := by
    by_cases h1 : 0 ≤ D1
    · by_cases h2 : 0 ≤ D2
      · linarith [hle_half_of_nonneg D1 h1, hle_half_of_nonneg D2 h2, sphBeta_lt_pi D3]
      · have h3 : 0 ≤ D3 := not_lt.mp (fun h3 => hnot_neg23 ⟨not_le.mp h2, h3⟩)
        linarith [hle_half_of_nonneg D1 h1, sphBeta_lt_pi D2, hle_half_of_nonneg D3 h3]
    · have h2 : 0 ≤ D2 := not_lt.mp (fun h2 => hnot_neg12 ⟨not_le.mp h1, h2⟩)
      have h3 : 0 ≤ D3 := not_lt.mp (fun h3 => hnot_neg31 ⟨h3, not_le.mp h1⟩)
      linarith [sphBeta_lt_pi D1, hle_half_of_nonneg D2 h2, hle_half_of_nonneg D3 h3]
  have hsum_le_pi : b1 + b2 + b3 ≤ Real.pi := by
    by_contra hgt
    push Not at hgt
    have hsin_neg : Real.sin (b1 + b2 + b3) < 0 := by
      have hsub : 0 < b1 + b2 + b3 - Real.pi := by linarith
      have hsub' : b1 + b2 + b3 - Real.pi < Real.pi := by linarith
      have hpos := Real.sin_pos_of_pos_of_lt_pi hsub hsub'
      have heq : Real.sin (b1 + b2 + b3 - Real.pi) = -Real.sin (b1 + b2 + b3) := by
        rw [Real.sin_sub_pi]
      linarith
    linarith
  have hrhs_mem : Real.pi / 2 + Real.arcsin C ∈ Set.Icc 0 Real.pi := by
    constructor
    · linarith [Real.neg_pi_div_two_le_arcsin C]
    · linarith [Real.arcsin_le_pi_div_two C]
  have hcos_rhs : Real.cos (Real.pi / 2 + Real.arcsin C) = -C := by
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_arcsin hC1.le hC2.le]
    ring
  exact Real.injOn_cos ⟨hsum_pos.le, hsum_le_pi⟩ hrhs_mem (by rw [hcos_sum, hcos_rhs])

/-! ## 2. Cotangent Sum Identity and 3-Term Jensen Inequalities for `arctan` & `tan` -/

lemma sin_eq_zero_of_mem_Ioo_neg_pi_pi {x : ℝ} (h1 : -Real.pi < x) (h2 : x < Real.pi)
    (hs : Real.sin x = 0) : x = 0 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hpos' : 0 < -x := by linarith
    have hlt' : -x < Real.pi := by linarith
    have := Real.sin_pos_of_pos_of_lt_pi hpos' hlt'
    rw [Real.sin_neg] at this
    linarith
  · rfl
  · linarith [Real.sin_pos_of_pos_of_lt_pi hpos h2]

/-- Cotangent sum identity: for `A, B > 0` with `A + B = 1` and `θ ∈ (0, π/2)`,
if `D = B * (cos θ / sin θ) - A * (sin θ / cos θ)` then
`sphBeta D - θ = arctan ((A / B) * tan θ)`. -/
theorem sphBeta_sub_eq_arctan {A B θ D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hAB : A + B = 1)
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hD : D = B * (Real.cos θ / Real.sin θ) - A * (Real.sin θ / Real.cos θ)) :
    sphBeta D - θ = Real.arctan ((A / B) * Real.tan θ) := by
  set φ := θ + Real.arctan ((A / B) * Real.tan θ)
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have htan_pos : 0 < Real.tan θ := by rw [Real.tan_eq_sin_div_cos]; positivity
  have harg_pos : 0 < (A / B) * Real.tan θ := by positivity
  have harc_pos : 0 < Real.arctan ((A / B) * Real.tan θ) := Real.arctan_pos.mpr harg_pos
  have harc_lt : Real.arctan ((A / B) * Real.tan θ) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hφ0 : 0 < φ := by linarith
  have hφ1 : φ < Real.pi := by linarith
  have hsin_diff : Real.sin (sphBeta D - φ) = 0 := by
    rw [Real.sin_sub, sin_sphBeta, cos_sphBeta]
    have hrad_pos : 0 < Real.sqrt (1 + D ^ 2) := by positivity
    have hrad2_pos : 0 < Real.sqrt (1 + ((A / B) * Real.tan θ) ^ 2) := by positivity
    have hcos_φ : Real.cos φ =
        (Real.cos θ - Real.sin θ * ((A / B) * Real.tan θ)) /
          Real.sqrt (1 + ((A / B) * Real.tan θ) ^ 2) := by
      dsimp only [φ]
      rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan]
      field_simp [hrad2_pos.ne']
    have hsin_φ : Real.sin φ =
        (Real.sin θ + Real.cos θ * ((A / B) * Real.tan θ)) /
          Real.sqrt (1 + ((A / B) * Real.tan θ) ^ 2) := by
      dsimp only [φ]
      rw [Real.sin_add, Real.cos_arctan, Real.sin_arctan]
      field_simp [hrad2_pos.ne']
    rw [hcos_φ, hsin_φ, hD, Real.tan_eq_sin_div_cos]
    field_simp [hrad_pos.ne', hrad2_pos.ne', hB.ne', hsin_pos.ne', hcos_pos.ne']
    have hB_eq : B = 1 - A := by linarith
    rw [hB_eq]; ring
  have hdiff_eq : sphBeta D - φ = 0 :=
    sin_eq_zero_of_mem_Ioo_neg_pi_pi (by linarith [sphBeta_pos D]) (by linarith [sphBeta_lt_pi D])
      hsin_diff
  dsimp only [φ] at hdiff_eq
  linarith

/-- Tangent-line lower bound from a monotone derivative on an interval. -/
lemma tangent_le_of_monotone_deriv {f f' : ℝ → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S)
    (hderiv : ∀ x ∈ S, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' S)
    {m x : ℝ} (hm : m ∈ S) (hx : x ∈ S) :
    f m + f' m * (x - m) ≤ f x := by
  rcases lt_trichotomy m x with hmx | rfl | hxm
  · have hsub : Set.Icc m x ⊆ S := hS.ordConnected.out hm hx
    have hcont : ContinuousOn f (Set.Icc m x) := fun y hy => (hderiv y (hsub hy)).continuousAt.continuousWithinAt
    have hd : ∀ y ∈ Set.Ioo m x, HasDerivAt f (f' y) y := fun y hy => hderiv y (hsub ⟨hy.1.le, hy.2.le⟩)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hmx hcont hd
    have hfc : f' m ≤ f' c := hmono hm (hsub ⟨hc.1.le, hc.2.le⟩) hc.1.le
    have hpos : 0 < x - m := by linarith
    have : f' m * (x - m) ≤ (f x - f m) := by
      rw [hslope] at hfc
      exact (le_div_iff₀ hpos).mp hfc
    linarith
  · linarith
  · have hsub : Set.Icc x m ⊆ S := hS.ordConnected.out hx hm
    have hcont : ContinuousOn f (Set.Icc x m) := fun y hy => (hderiv y (hsub hy)).continuousAt.continuousWithinAt
    have hd : ∀ y ∈ Set.Ioo x m, HasDerivAt f (f' y) y := fun y hy => hderiv y (hsub ⟨hy.1.le, hy.2.le⟩)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxm hcont hd
    have hfc : f' c ≤ f' m := hmono (hsub ⟨hc.1.le, hc.2.le⟩) hm hc.2.le
    have hpos : 0 < m - x := by linarith
    have : f m - f x ≤ f' m * (m - x) := by
      rw [hslope] at hfc
      exact (div_le_iff₀ hpos).mp hfc
    linarith

/-- **3-term Jensen inequality for concave `arctan` on `[0, ∞)`**:
`(arctan x₁ + arctan x₂ + arctan x₃) / 3 ≤ arctan ((x₁ + x₂ + x₃) / 3)`. -/
theorem arctan_jensen3 {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) :
    (Real.arctan x1 + Real.arctan x2 + Real.arctan x3) / 3 ≤
      Real.arctan ((x1 + x2 + x3) / 3) := by
  let m := (x1 + x2 + x3) / 3
  have hm : m ∈ Set.Ici (0 : ℝ) := by change 0 ≤ (x1 + x2 + x3) / 3; linarith
  have hS : Convex ℝ (Set.Ici (0 : ℝ)) := convex_Ici 0
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t => -Real.arctan t) (-(1 / (1 + x ^ 2))) x :=
    fun x _ => (Real.hasDerivAt_arctan x).neg
  have hmono : MonotoneOn (fun x : ℝ => -(1 / (1 + x ^ 2))) (Set.Ici 0) := by
    intro a ha b hb hab
    have ha' : 0 ≤ a := ha
    have hb' : 0 ≤ b := hb
    have h1 : 0 < 1 + a ^ 2 := by positivity
    have h2 : 1 + a ^ 2 ≤ 1 + b ^ 2 := by nlinarith
    have hdiv : 1 / (1 + b ^ 2) ≤ 1 / (1 + a ^ 2) := one_div_le_one_div_of_le h1 h2
    linarith
  have h1 := tangent_le_of_monotone_deriv hS hderiv hmono hm hx1
  have h2 := tangent_le_of_monotone_deriv hS hderiv hmono hm hx2
  have h3 := tangent_le_of_monotone_deriv hS hderiv hmono hm hx3
  have hsum : (-(1 / (1 + m ^ 2))) * (x1 - m) + (-(1 / (1 + m ^ 2))) * (x2 - m) +
      (-(1 / (1 + m ^ 2))) * (x3 - m) = 0 := by
    dsimp only [m]; ring
  linarith

/-- **3-term Jensen inequality for convex `tan` on `[0, π/2)`**:
`tan ((θ₁ + θ₂ + θ₃) / 3) ≤ (tan θ₁ + tan θ₂ + tan θ₃) / 3`. -/
theorem tan_jensen3 {t1 t2 t3 : ℝ}
    (h10 : 0 ≤ t1) (h11 : t1 < Real.pi / 2)
    (h20 : 0 ≤ t2) (h21 : t2 < Real.pi / 2)
    (h30 : 0 ≤ t3) (h31 : t3 < Real.pi / 2) :
    Real.tan ((t1 + t2 + t3) / 3) ≤ (Real.tan t1 + Real.tan t2 + Real.tan t3) / 3 := by
  let m := (t1 + t2 + t3) / 3
  have hm : m ∈ Set.Ico 0 (Real.pi / 2) := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have hS : Convex ℝ (Set.Ico 0 (Real.pi / 2)) := convex_Ico 0 (Real.pi / 2)
  have hcos_pos : ∀ x ∈ Set.Ico 0 (Real.pi / 2), 0 < Real.cos x :=
    fun x hx => Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hderiv : ∀ x ∈ Set.Ico 0 (Real.pi / 2), HasDerivAt Real.tan (1 / Real.cos x ^ 2) x :=
    fun x hx => Real.hasDerivAt_tan (hcos_pos x hx).ne'
  have hmono : MonotoneOn (fun x => 1 / Real.cos x ^ 2) (Set.Ico 0 (Real.pi / 2)) := by
    intro a ha b hb hab
    have hca : 0 < Real.cos a := hcos_pos a ha
    have hcb : 0 < Real.cos b := hcos_pos b hb
    have hcle : Real.cos b ≤ Real.cos a :=
      Real.strictAntiOn_cos.antitoneOn ⟨ha.1, by linarith [ha.2, Real.pi_pos]⟩
        ⟨hb.1, by linarith [hb.2, Real.pi_pos]⟩ hab
    have hsq : Real.cos b ^ 2 ≤ Real.cos a ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) hsq
  have h1 := tangent_le_of_monotone_deriv hS hderiv hmono hm ⟨h10, h11⟩
  have h2 := tangent_le_of_monotone_deriv hS hderiv hmono hm ⟨h20, h21⟩
  have h3 := tangent_le_of_monotone_deriv hS hderiv hmono hm ⟨h30, h31⟩
  have hsum : (1 / Real.cos m ^ 2) * (t1 - m) + (1 / Real.cos m ^ 2) * (t2 - m) +
      (1 / Real.cos m ^ 2) * (t3 - m) = 0 := by
    dsimp only [m]; ring
  linarith

/-! ## 3. Coefficient `K(t, δ)`: `C¹` Smoothness and Log-Derivative Bounds -/

/-- Shifted angle `α(δ) = δ + π/6`. -/
noncomputable def alphaC (δ : ℝ) : ℝ := δ + Real.pi / 6

/-- Complementary angle `β₀(δ) = π/6 - δ`. -/
noncomputable def betaC (δ : ℝ) : ℝ := Real.pi / 6 - δ

/-- Regime-switching threshold `t_*(δ) = 2 cos(δ + π/6) / cos(π/6 - δ)`. -/
noncomputable def tStarC (δ : ℝ) : ℝ := 2 * Real.cos (alphaC δ) / Real.cos (betaC δ)

/-- Regime I coefficient `K_C(t, δ) = σ_C(t, δ) + t = (t - 1) / sin²(π/6 - δ)`. -/
noncomputable def K_C (t δ : ℝ) : ℝ := (t - 1) / (Real.sin (betaC δ)) ^ 2

/-- Regime II/III coefficient `K_{t₂}(t, δ) = σ_{t₂}(t, δ) + t = t(4 - t) / (4 cos²(δ + π/6) - t)`. -/
noncomputable def K_T2 (t δ : ℝ) : ℝ := t * (4 - t) / (4 * (Real.cos (alphaC δ)) ^ 2 - t)

/-- Piecewise `C¹` coefficient `K(t, δ) = σ_min(t, δ) + t`. -/
noncomputable def K_val (t δ : ℝ) : ℝ := if t ≤ tStarC δ then K_C t δ else K_T2 t δ

/-- Derivative `∂_δ K_C(t, δ) = 2 (t - 1) cos(π/6 - δ) / sin³(π/6 - δ)`. -/
noncomputable def K_C_deriv (t δ : ℝ) : ℝ :=
  2 * (t - 1) * Real.cos (betaC δ) / (Real.sin (betaC δ)) ^ 3

/-- Derivative `∂_δ K_{t₂}(t, δ) = 8 t (4 - t) sin α cos α / (4 cos² α - t)²`. -/
noncomputable def K_T2_deriv (t δ : ℝ) : ℝ :=
  8 * t * (4 - t) * Real.sin (alphaC δ) * Real.cos (alphaC δ) /
    (4 * (Real.cos (alphaC δ)) ^ 2 - t) ^ 2

/-- Derivative `∂_δ K(t, δ)`. -/
noncomputable def K_deriv (t δ : ℝ) : ℝ :=
  if t ≤ tStarC δ then K_C_deriv t δ else K_T2_deriv t δ

lemma K_C_eq_sigmaC_add (t δ : ℝ) (hsin : Real.sin (betaC δ) ≠ 0) :
    K_C t δ = (t * (Real.cos (betaC δ)) ^ 2 - 1) / (Real.sin (betaC δ)) ^ 2 + t := by
  unfold K_C
  have hcs : (Real.cos (betaC δ)) ^ 2 = 1 - (Real.sin (betaC δ)) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (betaC δ)]
  field_simp [hsin]
  rw [hcs]; ring

lemma K_T2_eq_sigmaT2_add (t δ : ℝ) (hden : 4 * (Real.cos (alphaC δ)) ^ 2 - t ≠ 0) :
    K_T2 t δ = 4 * t * (Real.sin (alphaC δ)) ^ 2 / (4 * (Real.cos (alphaC δ)) ^ 2 - t) + t := by
  unfold K_T2
  have hcs : (Real.sin (alphaC δ)) ^ 2 = 1 - (Real.cos (alphaC δ)) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (alphaC δ)]
  field_simp [hden]
  rw [hcs]; ring

lemma trig_alpha_beta_ids (δ : ℝ) :
    Real.cos (alphaC δ) * Real.cos (betaC δ) - Real.sin (alphaC δ) * Real.sin (betaC δ) = 1 / 2 ∧
    Real.sin (alphaC δ) * Real.cos (betaC δ) + Real.cos (alphaC δ) * Real.sin (betaC δ) =
      Real.sqrt 3 / 2 := by
  have hsum : alphaC δ + betaC δ = Real.pi / 3 := by unfold alphaC betaC; ring
  constructor
  · rw [← Real.cos_add, hsum, Real.cos_pi_div_three]
  · rw [← Real.sin_add, hsum, Real.sin_pi_div_three]

lemma two_cos_alpha_sub_cos_beta (δ : ℝ) :
    2 * Real.cos (alphaC δ) - Real.cos (betaC δ) = Real.sqrt 3 * Real.sin (betaC δ) := by
  have h : alphaC δ = Real.pi / 3 - betaC δ := by unfold alphaC betaC; ring
  rw [h, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

lemma four_cos_beta_sub_two_cos_alpha (δ : ℝ) :
    4 * Real.cos (betaC δ) - 2 * Real.cos (alphaC δ) = 2 * Real.sqrt 3 * Real.sin (alphaC δ) := by
  have h : betaC δ = Real.pi / 3 - alphaC δ := by unfold alphaC betaC; ring
  rw [h, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

lemma alphaC_trig_pos {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < Real.pi / 6) :
    0 < Real.sin (alphaC δ) ∧ 0 < Real.cos (alphaC δ) ∧
    0 < Real.sin (betaC δ) ∧ 0 < Real.cos (betaC δ) := by
  have ha0 : 0 < alphaC δ := by unfold alphaC; linarith [Real.pi_pos]
  have ha1 : alphaC δ < Real.pi / 2 := by unfold alphaC; linarith [Real.pi_pos]
  have hb0 : 0 < betaC δ := by unfold betaC; linarith
  have hb1 : betaC δ < Real.pi / 2 := by unfold betaC; linarith [Real.pi_pos]
  refine ⟨Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith),
          Real.cos_pos_of_mem_Ioo ⟨by linarith, ha1⟩,
          Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith),
          Real.cos_pos_of_mem_Ioo ⟨by linarith, hb1⟩⟩

lemma four_cos_sq_sub_tStar (δ : ℝ) (hcb : Real.cos (betaC δ) ≠ 0) :
    4 * (Real.cos (alphaC δ)) ^ 2 - tStarC δ =
      4 * Real.sin (alphaC δ) * Real.cos (alphaC δ) * Real.sin (betaC δ) / Real.cos (betaC δ) := by
  unfold tStarC
  have hid := (trig_alpha_beta_ids δ).1
  field_simp [hcb]
  linear_combination 4 * Real.cos (alphaC δ) * hid

lemma K_C_eq_K_T2_at_tStar {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < Real.pi / 6) :
    K_C (tStarC δ) δ = K_T2 (tStarC δ) δ := by
  obtain ⟨hsa, hca, hsb, hcb⟩ := alphaC_trig_pos h0 h1
  have hden := four_cos_sq_sub_tStar δ hcb.ne'
  have hsub1 : tStarC δ - 1 = Real.sqrt 3 * Real.sin (betaC δ) / Real.cos (betaC δ) := by
    unfold tStarC; field_simp [hcb.ne']; exact two_cos_alpha_sub_cos_beta δ
  have hsub4 : 4 - tStarC δ = 2 * Real.sqrt 3 * Real.sin (alphaC δ) / Real.cos (betaC δ) := by
    unfold tStarC; field_simp [hcb.ne']; exact four_cos_beta_sub_two_cos_alpha δ
  unfold K_C K_T2
  rw [hsub1, hsub4, hden]
  unfold tStarC
  field_simp [hsa.ne', hca.ne', hsb.ne', hcb.ne']
  ring

lemma K_C_deriv_eq_K_T2_deriv_at_tStar {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < Real.pi / 6) :
    K_C_deriv (tStarC δ) δ = K_T2_deriv (tStarC δ) δ := by
  obtain ⟨hsa, hca, hsb, hcb⟩ := alphaC_trig_pos h0 h1
  have hden := four_cos_sq_sub_tStar δ hcb.ne'
  have hsub1 : tStarC δ - 1 = Real.sqrt 3 * Real.sin (betaC δ) / Real.cos (betaC δ) := by
    unfold tStarC; field_simp [hcb.ne']; exact two_cos_alpha_sub_cos_beta δ
  have hsub4 : 4 - tStarC δ = 2 * Real.sqrt 3 * Real.sin (alphaC δ) / Real.cos (betaC δ) := by
    unfold tStarC; field_simp [hcb.ne']; exact four_cos_beta_sub_two_cos_alpha δ
  unfold K_C_deriv K_T2_deriv
  rw [hsub1, hsub4, hden]
  unfold tStarC
  field_simp [hsa.ne', hca.ne', hsb.ne', hcb.ne']
  ring

lemma hasDerivAt_ite_of_eq {P : ℝ → Prop} [DecidablePred P] {f1 f2 : ℝ → ℝ} {d x0 : ℝ}
    (heq : f1 x0 = f2 x0) (h1 : HasDerivAt f1 d x0) (h2 : HasDerivAt f2 d x0) :
    HasDerivAt (fun x => if P x then f1 x else f2 x) d x0 := by
  rw [hasDerivAt_iff_tendsto_slope] at h1 h2 ⊢
  rw [Metric.tendsto_nhds] at h1 h2 ⊢
  intro ε hε
  filter_upwards [h1 ε hε, h2 ε hε] with x hx1 hx2
  by_cases hp : P x <;> by_cases hp0 : P x0 <;>
    simp only [slope_def_field, hp, hp0, ↓reduceIte, heq] at hx1 hx2 ⊢
  · exact hx1
  · exact hx1
  · exact hx2
  · exact hx2

lemma hasDerivAt_K_C {t δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < Real.pi / 6) :
    HasDerivAt (K_C t) (K_C_deriv t δ) δ := by
  obtain ⟨_, _, hsb, _⟩ := alphaC_trig_pos h0 h1
  have hbeta : HasDerivAt betaC (-1) δ := by
    have h : HasDerivAt (fun x => Real.pi / 6 - x) (0 - 1) δ :=
      (hasDerivAt_const δ (Real.pi / 6)).sub (hasDerivAt_id' δ)
    rw [zero_sub] at h; exact h
  have hsin : HasDerivAt (fun x => Real.sin (betaC x)) (Real.cos (betaC δ) * (-1)) δ :=
    (Real.hasDerivAt_sin (betaC δ)).comp δ hbeta
  have hsq : HasDerivAt (fun x => (Real.sin (betaC x)) ^ 2)
      (2 * Real.sin (betaC δ) * (Real.cos (betaC δ) * (-1))) δ := by
    have h := hsin.pow 2
    rw [show (↑(2 : ℕ) : ℝ) * Real.sin (betaC δ) ^ (2 - 1) * (Real.cos (betaC δ) * (-1)) =
      2 * Real.sin (betaC δ) * (Real.cos (betaC δ) * (-1)) by norm_num] at h
    exact h
  have hdiv : HasDerivAt (fun x => (t - 1) / (Real.sin (betaC x)) ^ 2)
      ((0 * (Real.sin (betaC δ)) ^ 2 - (t - 1) * (2 * Real.sin (betaC δ) * (Real.cos (betaC δ) * (-1)))) /
        ((Real.sin (betaC δ)) ^ 2) ^ 2) δ :=
    (hasDerivAt_const δ (t - 1)).div hsq (by positivity)
  have hEq :
      (0 * (Real.sin (betaC δ)) ^ 2 - (t - 1) * (2 * Real.sin (betaC δ) * (Real.cos (betaC δ) * (-1)))) /
        ((Real.sin (betaC δ)) ^ 2) ^ 2 = K_C_deriv t δ := by
    unfold K_C_deriv; field_simp [hsb.ne']; ring
  rw [hEq] at hdiv
  exact hdiv

lemma hasDerivAt_K_T2 {t δ : ℝ} (ht_den : 4 * (Real.cos (alphaC δ)) ^ 2 - t ≠ 0) :
    HasDerivAt (K_T2 t) (K_T2_deriv t δ) δ := by
  have halpha : HasDerivAt alphaC 1 δ := by
    have h : HasDerivAt (fun x => x + Real.pi / 6) (1 + 0) δ :=
      (hasDerivAt_id' δ).add (hasDerivAt_const δ (Real.pi / 6))
    rw [add_zero] at h; exact h
  have hcos : HasDerivAt (fun x => Real.cos (alphaC x)) (-Real.sin (alphaC δ) * 1) δ :=
    (Real.hasDerivAt_cos (alphaC δ)).comp δ halpha
  have hsq : HasDerivAt (fun x => (Real.cos (alphaC x)) ^ 2)
      (2 * Real.cos (alphaC δ) * (-Real.sin (alphaC δ) * 1)) δ := by
    have h := hcos.pow 2
    rw [show (↑(2 : ℕ) : ℝ) * Real.cos (alphaC δ) ^ (2 - 1) * (-Real.sin (alphaC δ) * 1) =
      2 * Real.cos (alphaC δ) * (-Real.sin (alphaC δ) * 1) by norm_num] at h
    exact h
  have hden : HasDerivAt (fun x => 4 * (Real.cos (alphaC x)) ^ 2 - t)
      (4 * (2 * Real.cos (alphaC δ) * (-Real.sin (alphaC δ) * 1)) - 0) δ :=
    (hsq.const_mul 4).sub (hasDerivAt_const δ t)
  have hdiv : HasDerivAt (fun x => t * (4 - t) / (4 * (Real.cos (alphaC x)) ^ 2 - t))
      ((0 * (4 * (Real.cos (alphaC δ)) ^ 2 - t) -
          t * (4 - t) * (4 * (2 * Real.cos (alphaC δ) * (-Real.sin (alphaC δ) * 1)) - 0)) /
        (4 * (Real.cos (alphaC δ)) ^ 2 - t) ^ 2) δ :=
    (hasDerivAt_const δ (t * (4 - t))).div hden ht_den
  have hEq :
      (0 * (4 * (Real.cos (alphaC δ)) ^ 2 - t) -
          t * (4 - t) * (4 * (2 * Real.cos (alphaC δ) * (-Real.sin (alphaC δ) * 1)) - 0)) /
        (4 * (Real.cos (alphaC δ)) ^ 2 - t) ^ 2 = K_T2_deriv t δ := by
    unfold K_T2_deriv; field_simp [ht_den]; ring
  rw [hEq] at hdiv
  exact hdiv

lemma hasDerivAt_K_val {t δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < Real.pi / 6)
    (ht_ub : t < 4 * (Real.cos (alphaC δ)) ^ 2) :
    HasDerivAt (K_val t) (K_deriv t δ) δ := by
  obtain ⟨_, _, _, hcb⟩ := alphaC_trig_pos h0 h1
  have htStar_cont : ContinuousAt tStarC δ := by
    unfold tStarC alphaC betaC
    exact ContinuousAt.div
      (continuousAt_const.mul ((Real.continuous_cos.continuousAt).comp
        (continuousAt_id.add continuousAt_const)))
      ((Real.continuous_cos.continuousAt).comp (continuousAt_const.sub continuousAt_id))
      hcb.ne'
  rcases lt_trichotomy t (tStarC δ) with hlt | heq | hgt
  · have hev : ∀ᶠ x in nhds δ, K_val t x = K_C t x := by
      have hopen : ∀ᶠ x in nhds δ, t < tStarC x :=
        htStar_cont.eventually (Ioi_mem_nhds hlt)
      filter_upwards [hopen] with x hx
      unfold K_val; simp [hx.le]
    have hK' : K_deriv t δ = K_C_deriv t δ := by unfold K_deriv; simp [hlt.le]
    rw [hK']
    exact (hasDerivAt_K_C h0 h1).congr_of_eventuallyEq hev
  · have hK' : K_deriv t δ = K_C_deriv t δ := by unfold K_deriv; simp [heq.le]
    rw [hK']
    have hval_eq : K_C t δ = K_T2 t δ := by rw [heq]; exact K_C_eq_K_T2_at_tStar h0 h1
    have hder_eq : K_C_deriv t δ = K_T2_deriv t δ := by
      rw [heq]; exact K_C_deriv_eq_K_T2_deriv_at_tStar h0 h1
    have h2 : HasDerivAt (K_T2 t) (K_C_deriv t δ) δ := by
      rw [hder_eq]; exact hasDerivAt_K_T2 (by linarith)
    exact hasDerivAt_ite_of_eq hval_eq (hasDerivAt_K_C h0 h1) h2
  · have hev : ∀ᶠ x in nhds δ, K_val t x = K_T2 t x := by
      have hopen : ∀ᶠ x in nhds δ, tStarC x < t :=
        htStar_cont.eventually (Iio_mem_nhds hgt)
      filter_upwards [hopen] with x hx
      unfold K_val; simp [not_le.mpr hx]
    have hK' : K_deriv t δ = K_T2_deriv t δ := by unfold K_deriv; simp [not_le.mpr hgt]
    rw [hK']
    exact (hasDerivAt_K_T2 (by linarith)).congr_of_eventuallyEq hev

lemma K_val_pos {t δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < Real.pi / 6)
    (ht1 : 1 < t) (ht_ub : t < 4 * (Real.cos (alphaC δ)) ^ 2) :
    0 < K_val t δ := by
  obtain ⟨_, hca, hsb, _⟩ := alphaC_trig_pos h0 h1
  have ht4 : t < 4 := by
    have hcos_le : Real.cos (alphaC δ) ≤ 1 := Real.cos_le_one _
    nlinarith
  unfold K_val K_C K_T2
  split_ifs
  · positivity
  · have hden : 0 < 4 * (Real.cos (alphaC δ)) ^ 2 - t := by linarith
    have h4t : 0 < 4 - t := by linarith
    positivity

lemma K_log_deriv_ge_cot_beta {t δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < Real.pi / 6)
    (ht1 : 1 < t) (ht_ub : t < 4 * (Real.cos (alphaC δ)) ^ 2) :
    Real.cos (betaC δ) / Real.sin (betaC δ) ≤ K_deriv t δ / (2 * K_val t δ) := by
  obtain ⟨hsa, hca, hsb, hcb⟩ := alphaC_trig_pos h0 h1
  have ht4 : t < 4 := by nlinarith [Real.cos_le_one (alphaC δ)]
  unfold K_deriv K_val
  split_ifs with hle
  · unfold K_C_deriv K_C
    have htm1 : 0 < t - 1 := by linarith
    have heq : 2 * (t - 1) * Real.cos (betaC δ) / Real.sin (betaC δ) ^ 3 /
        (2 * ((t - 1) / Real.sin (betaC δ) ^ 2)) = Real.cos (betaC δ) / Real.sin (betaC δ) := by
      field_simp [htm1.ne', hsb.ne']
    linarith
  · push Not at hle
    unfold K_T2_deriv K_T2
    have hden_pos : 0 < 4 * (Real.cos (alphaC δ)) ^ 2 - t := by linarith
    have h4t : 0 < 4 - t := by linarith
    have heq : 8 * t * (4 - t) * Real.sin (alphaC δ) * Real.cos (alphaC δ) /
        (4 * Real.cos (alphaC δ) ^ 2 - t) ^ 2 /
        (2 * (t * (4 - t) / (4 * Real.cos (alphaC δ) ^ 2 - t))) =
        4 * Real.sin (alphaC δ) * Real.cos (alphaC δ) / (4 * Real.cos (alphaC δ) ^ 2 - t) := by
      field_simp [ht1.ne', (show t ≠ 0 by linarith), h4t.ne', hden_pos.ne']
      ring
    rw [heq]
    have hstar_den := four_cos_sq_sub_tStar δ hcb.ne'
    have hstar_pos : 0 < 4 * (Real.cos (alphaC δ)) ^ 2 - tStarC δ := by
      rw [hstar_den]; positivity
    have hdiv_le : 4 * Real.sin (alphaC δ) * Real.cos (alphaC δ) /
          (4 * (Real.cos (alphaC δ)) ^ 2 - tStarC δ) ≤
        4 * Real.sin (alphaC δ) * Real.cos (alphaC δ) /
          (4 * (Real.cos (alphaC δ)) ^ 2 - t) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
    have hstar_eq : 4 * Real.sin (alphaC δ) * Real.cos (alphaC δ) /
        (4 * (Real.cos (alphaC δ)) ^ 2 - tStarC δ) = Real.cos (betaC δ) / Real.sin (betaC δ) := by
      rw [hstar_den]; field_simp [hsa.ne', hca.ne', hsb.ne', hcb.ne']
    linarith

lemma K_log_deriv_ge_AB_cot_alpha {t δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < Real.pi / 6)
    (ht1 : 1 < t) (ht_ub : t < 4 * (Real.cos (alphaC δ)) ^ 2) :
    let B := t / K_val t δ
    let A := 1 - B
    (A / B) * (Real.cos (alphaC δ) / Real.sin (alphaC δ)) ≤ K_deriv t δ / (2 * K_val t δ) := by
  obtain ⟨hsa, hca, hsb, hcb⟩ := alphaC_trig_pos h0 h1
  have ht4 : t < 4 := by nlinarith [Real.cos_le_one (alphaC δ)]
  have ht0 : 0 < t := by linarith
  have hKpos := K_val_pos h0 h1 ht1 ht_ub
  dsimp only
  unfold K_deriv K_val
  split_ifs with hle
  · unfold K_C_deriv K_C
    have htm1 : 0 < t - 1 := by linarith
    have hrhs : 2 * (t - 1) * Real.cos (betaC δ) / Real.sin (betaC δ) ^ 3 /
        (2 * ((t - 1) / Real.sin (betaC δ) ^ 2)) = Real.cos (betaC δ) / Real.sin (betaC δ) := by
      field_simp [htm1.ne', hsb.ne']
    rw [hrhs]
    have hB_pos : 0 < t / ((t - 1) / Real.sin (betaC δ) ^ 2) := by positivity
    have hid := (trig_alpha_beta_ids δ).1
    have hsub_nn : 0 ≤ Real.cos (alphaC δ) - t * Real.cos (betaC δ) / 2 := by
      unfold tStarC at hle
      have : t * Real.cos (betaC δ) ≤ 2 * Real.cos (alphaC δ) := (le_div_iff₀ hcb).mp hle
      linarith
    have hdiff :
        Real.cos (betaC δ) / Real.sin (betaC δ) -
          (1 - t / ((t - 1) / Real.sin (betaC δ) ^ 2)) / (t / ((t - 1) / Real.sin (betaC δ) ^ 2)) *
            (Real.cos (alphaC δ) / Real.sin (alphaC δ)) =
        (Real.cos (alphaC δ) - t * Real.cos (betaC δ) / 2) /
          (t * Real.sin (alphaC δ) * Real.sin (betaC δ) ^ 2) := by
      have hcs := Real.sin_sq_add_cos_sq (betaC δ)
      field_simp [ht0.ne', htm1.ne', hsa.ne', hsb.ne']
      linear_combination 2 * t * Real.cos (alphaC δ) * hcs - 2 * t * Real.cos (betaC δ) * hid
    have hnn : 0 ≤ (Real.cos (alphaC δ) - t * Real.cos (betaC δ) / 2) /
        (t * Real.sin (alphaC δ) * Real.sin (betaC δ) ^ 2) := by positivity
    linarith
  · unfold K_T2_deriv K_T2
    have hden_pos : 0 < 4 * (Real.cos (alphaC δ)) ^ 2 - t := by linarith
    have h4t : 0 < 4 - t := by linarith
    have hcs := Real.sin_sq_add_cos_sq (alphaC δ)
    have heq :
        (1 - t / (t * (4 - t) / (4 * Real.cos (alphaC δ) ^ 2 - t))) /
          (t / (t * (4 - t) / (4 * Real.cos (alphaC δ) ^ 2 - t))) *
            (Real.cos (alphaC δ) / Real.sin (alphaC δ)) =
        8 * t * (4 - t) * Real.sin (alphaC δ) * Real.cos (alphaC δ) /
          (4 * Real.cos (alphaC δ) ^ 2 - t) ^ 2 /
          (2 * (t * (4 - t) / (4 * Real.cos (alphaC δ) ^ 2 - t))) := by
      field_simp [ht0.ne', h4t.ne', hden_pos.ne', hsa.ne']
      nlinarith
    linarith

/-! ## 4. Compact Elliptope Parameterization `ellK` and Objective `ellJ` -/

/-- Parameter point `((r₁, r₂, r₃), (φ₁, φ₂, φ₃)) ∈ ℝ³ × ℝ³` of the 3×3 correlation elliptope. -/
abbrev EllPoint := (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)

/-- Determinant polynomial `1 + 2 r₁ r₂ r₃ cos(φ₁ + φ₂ + φ₃) - (r₁² + r₂² + r₃²)`. -/
noncomputable def ellDet (Z : EllPoint) : ℝ :=
  1 + 2 * Z.1.1 * Z.1.2.1 * Z.1.2.2 * Real.cos (Z.2.1 + Z.2.2.1 + Z.2.2.2) -
    (Z.1.1 ^ 2 + Z.1.2.1 ^ 2 + Z.1.2.2 ^ 2)

/-- Ambient compact box `[0, 1]³ × [0, 2π]³`. -/
noncomputable def ellBox : Set EllPoint :=
  (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) ×ˢ
    (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ
      (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)))

/-- Compact elliptope set `K = {Z ∈ [0, 1]³ × [0, 2π]³ : ellDet Z ≥ 0}`. -/
noncomputable def ellK : Set EllPoint := {Z | Z ∈ ellBox ∧ 0 ≤ ellDet Z}

lemma ellDet_continuous : Continuous ellDet := by
  unfold ellDet
  fun_prop

lemma ellK_isCompact : IsCompact ellK := by
  have hbox : IsCompact ellBox :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hclosed : IsClosed {Z : EllPoint | 0 ≤ ellDet Z} :=
    isClosed_le continuous_const ellDet_continuous
  exact hbox.inter_right hclosed

lemma ellK_nonempty : ellK.Nonempty := by
  refine ⟨((0, 0, 0), (0, 0, 0)), ?_, ?_⟩
  · refine ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩,
            ⟨⟨le_rfl, by positivity⟩, ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩⟩⟩
  · unfold ellDet; norm_num

/-- Elliptope objective `J(r, φ; w, t, δ) = ∑ w_k r_k² (-t + K(t, δ) cos²(φ_k + δ))`. -/
noncomputable def ellJ (w1 w2 w3 t δ : ℝ) (Z : EllPoint) : ℝ :=
  w1 * Z.1.1 ^ 2 * (-t + K_val t δ * (Real.cos (Z.2.1 + δ)) ^ 2) +
  w2 * Z.1.2.1 ^ 2 * (-t + K_val t δ * (Real.cos (Z.2.2.1 + δ)) ^ 2) +
  w3 * Z.1.2.2 ^ 2 * (-t + K_val t δ * (Real.cos (Z.2.2.2 + δ)) ^ 2)

/-- Partial derivative `∂_δ J(r, φ; w, t, δ)`. -/
noncomputable def ellJ_deriv (w1 w2 w3 t δ : ℝ) (Z : EllPoint) : ℝ :=
  K_deriv t δ *
    (w1 * Z.1.1 ^ 2 * (Real.cos (Z.2.1 + δ)) ^ 2 +
     w2 * Z.1.2.1 ^ 2 * (Real.cos (Z.2.2.1 + δ)) ^ 2 +
     w3 * Z.1.2.2 ^ 2 * (Real.cos (Z.2.2.2 + δ)) ^ 2) -
  K_val t δ *
    (w1 * Z.1.1 ^ 2 * Real.sin (2 * (Z.2.1 + δ)) +
     w2 * Z.1.2.1 ^ 2 * Real.sin (2 * (Z.2.2.1 + δ)) +
     w3 * Z.1.2.2 ^ 2 * Real.sin (2 * (Z.2.2.2 + δ)))

lemma ellJ_continuous (w1 w2 w3 t δ : ℝ) : Continuous (ellJ w1 w2 w3 t δ) := by
  unfold ellJ
  fun_prop

lemma hasDerivAt_cos_sq_shift (φ δ : ℝ) :
    HasDerivAt (fun x => (Real.cos (φ + x)) ^ 2) (-Real.sin (2 * (φ + δ))) δ := by
  have h1 : HasDerivAt (fun x => φ + x) 1 δ := by
    have h := (hasDerivAt_const δ φ).add (hasDerivAt_id' δ)
    rw [zero_add] at h; exact h
  have h2 : HasDerivAt (fun x => Real.cos (φ + x)) (-Real.sin (φ + δ) * 1) δ :=
    (Real.hasDerivAt_cos (φ + δ)).comp δ h1
  have h3 := h2.pow 2
  have hEq : (↑(2 : ℕ) : ℝ) * Real.cos (φ + δ) ^ (2 - 1) * (-Real.sin (φ + δ) * 1) =
      -Real.sin (2 * (φ + δ)) := by
    rw [Real.sin_two_mul]; norm_num; ring
  rw [hEq] at h3
  exact h3

lemma hasDerivAt_ellJ {w1 w2 w3 t δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < Real.pi / 6)
    (ht_ub : t < 4 * (Real.cos (alphaC δ)) ^ 2) (Z : EllPoint) :
    HasDerivAt (fun x => ellJ w1 w2 w3 t x Z) (ellJ_deriv w1 w2 w3 t δ Z) δ := by
  have hK := hasDerivAt_K_val h0 h1 ht_ub
  have hterm : ∀ (w r φ : ℝ),
      HasDerivAt (fun x => w * r ^ 2 * (-t + K_val t x * (Real.cos (φ + x)) ^ 2))
        (w * r ^ 2 * (K_deriv t δ * (Real.cos (φ + δ)) ^ 2 +
          K_val t δ * (-Real.sin (2 * (φ + δ))))) δ := by
    intro w r φ
    have hc := hasDerivAt_cos_sq_shift φ δ
    have hmul := hK.mul hc
    have hadd := (hasDerivAt_const δ (-t)).add hmul
    rw [zero_add] at hadd
    exact hadd.const_mul (w * r ^ 2)
  have htot := ((hterm w1 Z.1.1 Z.2.1).add (hterm w2 Z.1.2.1 Z.2.2.1)).add
    (hterm w3 Z.1.2.2 Z.2.2.2)
  have hEq :
      w1 * Z.1.1 ^ 2 * (K_deriv t δ * Real.cos (Z.2.1 + δ) ^ 2 +
          K_val t δ * -Real.sin (2 * (Z.2.1 + δ))) +
      w2 * Z.1.2.1 ^ 2 * (K_deriv t δ * Real.cos (Z.2.2.1 + δ) ^ 2 +
          K_val t δ * -Real.sin (2 * (Z.2.2.1 + δ))) +
      w3 * Z.1.2.2 ^ 2 * (K_deriv t δ * Real.cos (Z.2.2.2 + δ) ^ 2 +
          K_val t δ * -Real.sin (2 * (Z.2.2.2 + δ))) = ellJ_deriv w1 w2 w3 t δ Z := by
    unfold ellJ_deriv; ring
  rw [hEq] at htot
  exact htot

/-- Periodicity reduction of any angle `φ ∈ ℝ` into `[0, 2π]` modulo `2π`. -/
lemma exists_angle_mod_two_pi (φ : ℝ) :
    ∃ (φ' : ℝ) (k : ℤ), φ' ∈ Set.Icc 0 (2 * Real.pi) ∧ φ' = φ - k * (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊φ / (2 * Real.pi)⌋
  refine ⟨φ - k * (2 * Real.pi), k, ?_, rfl⟩
  have hle : (k : ℝ) ≤ φ / (2 * Real.pi) := Int.floor_le _
  have hlt : φ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : (k : ℝ) * (2 * Real.pi) ≤ φ := (le_div_iff₀ h2pi).mp hle
  have h2 : φ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt
  exact ⟨by linarith, by linarith⟩

/-- A minimizer of `ellJ` over `ellK` is also minimal over unrestricted angles `φ ∈ ℝ³`. -/
lemma isMinOn_ellK_unrestricted {w1 w2 w3 t δ : ℝ} {Zstar : EllPoint}
    (hmin : IsMinOn (ellJ w1 w2 w3 t δ) ellK Zstar)
    {r1 r2 r3 φ1 φ2 φ3 : ℝ}
    (hr1 : r1 ∈ Set.Icc (0 : ℝ) 1) (hr2 : r2 ∈ Set.Icc (0 : ℝ) 1) (hr3 : r3 ∈ Set.Icc (0 : ℝ) 1)
    (hdet : 0 ≤ ellDet ((r1, r2, r3), (φ1, φ2, φ3))) :
    ellJ w1 w2 w3 t δ Zstar ≤ ellJ w1 w2 w3 t δ ((r1, r2, r3), (φ1, φ2, φ3)) := by
  obtain ⟨φ1', k1, hφ1', heq1⟩ := exists_angle_mod_two_pi φ1
  obtain ⟨φ2', k2, hφ2', heq2⟩ := exists_angle_mod_two_pi φ2
  obtain ⟨φ3', k3, hφ3', heq3⟩ := exists_angle_mod_two_pi φ3
  have hcos_shift : ∀ (u : ℝ) (k : ℤ), Real.cos (u - k * (2 * Real.pi)) = Real.cos u := by
    intro u k
    have : u - k * (2 * Real.pi) = u + (-k : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have hdet' : ellDet ((r1, r2, r3), (φ1', φ2', φ3')) = ellDet ((r1, r2, r3), (φ1, φ2, φ3)) := by
    unfold ellDet
    have hsum : φ1' + φ2' + φ3' = (φ1 + φ2 + φ3) - ((k1 + k2 + k3 : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [heq1, heq2, heq3]; push_cast; ring
    rw [hsum, hcos_shift]
  have hJ' : ellJ w1 w2 w3 t δ ((r1, r2, r3), (φ1', φ2', φ3')) =
      ellJ w1 w2 w3 t δ ((r1, r2, r3), (φ1, φ2, φ3)) := by
    unfold ellJ
    have h1 : φ1' + δ = (φ1 + δ) - (k1 : ℝ) * (2 * Real.pi) := by rw [heq1]; ring
    have h2 : φ2' + δ = (φ2 + δ) - (k2 : ℝ) * (2 * Real.pi) := by rw [heq2]; ring
    have h3 : φ3' + δ = (φ3 + δ) - (k3 : ℝ) * (2 * Real.pi) := by rw [heq3]; ring
    rw [h1, h2, h3, hcos_shift, hcos_shift, hcos_shift]
  have hmem : ((r1, r2, r3), (φ1', φ2', φ3')) ∈ ellK :=
    ⟨⟨⟨hr1, ⟨hr2, hr3⟩⟩, ⟨hφ1', ⟨hφ2', hφ3'⟩⟩⟩, by linarith⟩
  rw [← hJ']
  exact hmin hmem

/-! ## 5. Unified Phase Minimization Lemma (Positive Branch & 1D Fermat) -/

lemma cos_sq_pi_div_two_sub_add_int_pi (θ : ℝ) (m : ℤ) :
    (Real.cos (Real.pi / 2 - θ + m * Real.pi)) ^ 2 = (Real.sin θ) ^ 2 := by
  rw [Real.cos_add_int_mul_pi, mul_pow, Real.cos_pi_div_two_sub]
  have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [sq, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    exact Even.neg_one_zpow ⟨m, rfl⟩
  rw [hsq, one_mul]

lemma sin_two_pi_div_two_sub_add_int_pi (θ : ℝ) (m : ℤ) :
    Real.sin (2 * (Real.pi / 2 - θ + m * Real.pi)) = Real.sin (2 * θ) := by
  have heq : 2 * (Real.pi / 2 - θ + m * Real.pi) = (Real.pi - 2 * θ) + m * (2 * Real.pi) := by ring
  rw [heq, Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]

lemma angle_decomp_mod_pi (u : ℝ) :
    ∃ (θ : ℝ) (m : ℤ), θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      u = Real.pi / 2 - θ + m * Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let m : ℤ := ⌊u / Real.pi⌋
  refine ⟨Real.pi / 2 - (u - m * Real.pi), m, ?_, by ring⟩
  have h1 : (m : ℝ) * Real.pi ≤ u := (le_div_iff₀ hpi).mp (Int.floor_le _)
  have h2 : u < ((m : ℝ) + 1) * Real.pi := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one _)
  exact ⟨by linarith, by linarith⟩

lemma angle_decomp_mod_two_pi_symm (Φ : ℝ) :
    ∃ (γ : ℝ) (q : ℤ), γ ∈ Set.Icc (-Real.pi) Real.pi ∧ Φ = γ + q * (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let q : ℤ := ⌊(Φ + Real.pi) / (2 * Real.pi)⌋
  refine ⟨Φ - q * (2 * Real.pi), q, ?_, by ring⟩
  have h1 : (q : ℝ) * (2 * Real.pi) ≤ Φ + Real.pi := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have h2 : Φ + Real.pi < ((q : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  exact ⟨by linarith, by linarith⟩

lemma hasDerivAt_pair_phase (a1 a2 θ1 θ2 : ℝ) :
    HasDerivAt (fun ε => a1 * (Real.sin (θ1 + ε)) ^ 2 + a2 * (Real.sin (θ2 - ε)) ^ 2)
      (a1 * Real.sin (2 * θ1) - a2 * Real.sin (2 * θ2)) 0 := by
  have h1a : HasDerivAt (fun ε => θ1 + ε) 1 0 := by
    have h := (hasDerivAt_const (0 : ℝ) θ1).add (hasDerivAt_id' 0)
    rw [zero_add] at h; exact h
  have h1b : HasDerivAt (fun ε => Real.sin (θ1 + ε)) (Real.cos θ1 * 1) 0 := by
    have h := (Real.hasDerivAt_sin (θ1 + 0)).comp 0 h1a
    rw [add_zero] at h; exact h
  have h1c := (h1b.pow 2).const_mul a1
  have h2a : HasDerivAt (fun ε => θ2 - ε) (-1) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) θ2).sub (hasDerivAt_id' 0)
    rw [zero_sub] at h; exact h
  have h2b : HasDerivAt (fun ε => Real.sin (θ2 - ε)) (Real.cos θ2 * (-1)) 0 := by
    have h := (Real.hasDerivAt_sin (θ2 - 0)).comp 0 h2a
    rw [sub_zero] at h; exact h
  have h2c := (h2b.pow 2).const_mul a2
  have hsum := h1c.add h2c
  have hEq :
      a1 * (↑(2 : ℕ) * Real.sin (θ1 + 0) ^ (2 - 1) * (Real.cos θ1 * 1)) +
      a2 * (↑(2 : ℕ) * Real.sin (θ2 - 0) ^ (2 - 1) * (Real.cos θ2 * -1)) =
      a1 * Real.sin (2 * θ1) - a2 * Real.sin (2 * θ2) := by
    rw [Real.sin_two_mul, Real.sin_two_mul]; norm_num; ring
  rw [hEq] at hsum
  exact hsum

/-- **Unified Phase Minimization Lemma** (covers both Branches B and C, excludes the negative
phase branch, and derives `a_k sin(2 θ_k) = μ > 0` via 1D Fermat without KKT). -/
theorem unified_phase_min {a1 a2 a3 δ Ψ φ1 φ2 φ3 : ℝ}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 6)
    (hΨ0 : 3 * δ < Ψ) (hΨ1 : Ψ ≤ Real.pi / 2)
    (hfeas : Real.sin Ψ ≤ Real.cos (φ1 + φ2 + φ3))
    (hmin : ∀ p1 p2 p3 : ℝ, Real.sin Ψ ≤ Real.cos (p1 + p2 + p3) →
      a1 * (Real.cos (φ1 + δ)) ^ 2 + a2 * (Real.cos (φ2 + δ)) ^ 2 + a3 * (Real.cos (φ3 + δ)) ^ 2 ≤
      a1 * (Real.cos (p1 + δ)) ^ 2 + a2 * (Real.cos (p2 + δ)) ^ 2 + a3 * (Real.cos (p3 + δ)) ^ 2) :
    ∃ (θ1 θ2 θ3 μ : ℝ) (m1 m2 m3 q : ℤ),
      (0 < θ1 ∧ θ1 < Real.pi / 2) ∧ (0 < θ2 ∧ θ2 < Real.pi / 2) ∧ (0 < θ3 ∧ θ3 < Real.pi / 2) ∧
      θ1 + θ2 + θ3 = Ψ - 3 * δ ∧
      φ1 + δ = Real.pi / 2 - θ1 + m1 * Real.pi ∧
      φ2 + δ = Real.pi / 2 - θ2 + m2 * Real.pi ∧
      φ3 + δ = Real.pi / 2 - θ3 + m3 * Real.pi ∧
      m1 + m2 + m3 = 2 * q - 1 ∧
      0 < μ ∧
      a1 * Real.sin (2 * θ1) = μ ∧ a2 * Real.sin (2 * θ2) = μ ∧ a3 * Real.sin (2 * θ3) = μ := by
  obtain ⟨θ1, m1, hθ1, hφ1⟩ := angle_decomp_mod_pi (φ1 + δ)
  obtain ⟨θ2, m2, hθ2, hφ2⟩ := angle_decomp_mod_pi (φ2 + δ)
  obtain ⟨θ3, m3, hθ3, hφ3⟩ := angle_decomp_mod_pi (φ3 + δ)
  obtain ⟨γ, q, hγ, hΦ⟩ := angle_decomp_mod_two_pi_symm (φ1 + φ2 + φ3)
  have hγ_abs : |γ| ≤ Real.pi / 2 - Ψ := by
    have hcos_abs : Real.cos (Real.pi / 2 - Ψ) ≤ Real.cos |γ| := by
      rw [Real.cos_pi_div_two_sub, Real.cos_abs]
      have : Real.cos (φ1 + φ2 + φ3) = Real.cos γ := by
        rw [hΦ, Real.cos_add_int_mul_two_pi]
      linarith
    have hm1 : |γ| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg γ, abs_le.mpr hγ⟩
    have hm2 : Real.pi / 2 - Ψ ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith [Real.pi_pos]⟩
    by_contra hlt
    push Not at hlt
    linarith [Real.strictAntiOn_cos hm2 hm1 hlt]
  have hγ_le : γ ≤ Real.pi / 2 - Ψ := (abs_le.mp hγ_abs).2
  have hγ_ge : -(Real.pi / 2 - Ψ) ≤ γ := (abs_le.mp hγ_abs).1
  let n : ℤ := m1 + m2 + m3 - 2 * q + 1
  have hsum_θ : θ1 + θ2 + θ3 = (n : ℝ) * Real.pi + Real.pi / 2 - 3 * δ - γ := by
    have : (n : ℝ) = (m1 : ℝ) + (m2 : ℝ) + (m3 : ℝ) - 2 * (q : ℝ) + 1 := by
      dsimp only [n]; push_cast; ring
    rw [this]; linarith
  have hS_ge : Ψ - 3 * δ ≤ |θ1| + |θ2| + |θ3| := by
    have habs_le : |θ1 + θ2 + θ3| ≤ |θ1| + |θ2| + |θ3| := by
      linarith [abs_add_le (θ1 + θ2) θ3, abs_add_le θ1 θ2]
    have hlow : Ψ - 3 * δ ≤ |θ1 + θ2 + θ3| := by
      by_cases hn0 : n = 0
      · have : θ1 + θ2 + θ3 = Real.pi / 2 - 3 * δ - γ := by rw [hsum_θ, hn0]; simp
        have hpos : Ψ - 3 * δ ≤ θ1 + θ2 + θ3 := by linarith
        linarith [le_abs_self (θ1 + θ2 + θ3)]
      · by_cases hnpos : 1 ≤ n
        · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
          have hpos : Ψ - 3 * δ < θ1 + θ2 + θ3 := by nlinarith [Real.pi_pos]
          linarith [le_abs_self (θ1 + θ2 + θ3)]
        · have hnneg : n ≤ -1 := by omega
          have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast hnneg
          have hneg : θ1 + θ2 + θ3 < -(Ψ - 3 * δ) := by nlinarith [Real.pi_pos]
          linarith [neg_le_abs (θ1 + θ2 + θ3)]
    linarith
  have hS_eq : |θ1| + |θ2| + |θ3| = Ψ - 3 * δ := by
    by_contra hne
    have hS_gt : Ψ - 3 * δ < |θ1| + |θ2| + |θ3| := lt_of_le_of_ne hS_ge (Ne.symm hne)
    set S := |θ1| + |θ2| + |θ3|
    have hS_pos : 0 < S := by linarith
    set c := (Ψ - 3 * δ) / S
    have hc0 : 0 < c := div_pos (by linarith) hS_pos
    have hc1 : c < 1 := (div_lt_one hS_pos).mpr hS_gt
    set t1 := c * |θ1|
    set t2 := c * |θ2|
    set t3 := c * |θ3|
    have hsin_abs_sq : ∀ x : ℝ, (Real.sin |x|) ^ 2 = (Real.sin x) ^ 2 := by
      intro x
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.sin_neg, neg_sq]
    have hsin_le : ∀ x : ℝ, x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) →
        (Real.sin (c * |x|)) ^ 2 ≤ (Real.sin x) ^ 2 := by
      intro x hx
      have habs : |x| ≤ Real.pi / 2 := abs_le.mpr hx
      have hle : c * |x| ≤ |x| := by nlinarith only [hc1, abs_nonneg x]
      have hs0 : 0 ≤ Real.sin (c * |x|) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      have hmono := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos, show 0 ≤ c * |x| by positivity], by linarith⟩
        ⟨by linarith [Real.pi_pos, abs_nonneg x], habs⟩ hle
      have hsq : (Real.sin (c * |x|)) ^ 2 ≤ (Real.sin |x|) ^ 2 := by
        nlinarith only [hs0, hmono]
      rwa [hsin_abs_sq x] at hsq
    have hsin_lt : ∀ x : ℝ, x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) → 0 < |x| →
        (Real.sin (c * |x|)) ^ 2 < (Real.sin x) ^ 2 := by
      intro x hx hx0
      have habs : |x| ≤ Real.pi / 2 := abs_le.mpr hx
      have hlt : c * |x| < |x| := by nlinarith only [hc1, hx0]
      have hs0 : 0 ≤ Real.sin (c * |x|) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      have hmono := Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos, show 0 ≤ c * |x| by positivity], by linarith⟩
        ⟨by linarith [Real.pi_pos, abs_nonneg x], habs⟩ hlt
      have hsq : (Real.sin (c * |x|)) ^ 2 < (Real.sin |x|) ^ 2 := by
        nlinarith only [hs0, hmono]
      rwa [hsin_abs_sq x] at hsq
    have hsum_t : t1 + t2 + t3 = Ψ - 3 * δ := by
      calc t1 + t2 + t3 = c * (|θ1| + |θ2| + |θ3|) := by dsimp only [t1, t2, t3]; ring
        _ = (Ψ - 3 * δ) / S * S := rfl
        _ = Ψ - 3 * δ := div_mul_cancel₀ _ hS_pos.ne'
    let p1 := Real.pi / 2 - δ - t1 + (1 : ℤ) * Real.pi
    let p2 := Real.pi / 2 - δ - t2 + (0 : ℤ) * Real.pi
    let p3 := Real.pi / 2 - δ - t3 + (0 : ℤ) * Real.pi
    have hp_feas : Real.sin Ψ ≤ Real.cos (p1 + p2 + p3) := by
      have hsum : p1 + p2 + p3 = (Real.pi / 2 - Ψ) + (1 : ℤ) * (2 * Real.pi) := by
        dsimp only [p1, p2, p3]; push_cast; linarith
      rw [hsum, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two_sub]
    have hbound := hmin p1 p2 p3 hp_feas
    rw [hφ1, hφ2, hφ3, cos_sq_pi_div_two_sub_add_int_pi,
        cos_sq_pi_div_two_sub_add_int_pi, cos_sq_pi_div_two_sub_add_int_pi] at hbound
    have hp1c : (Real.cos (p1 + δ)) ^ 2 = (Real.sin t1) ^ 2 := by
      have : p1 + δ = Real.pi / 2 - t1 + (1 : ℤ) * Real.pi := by dsimp only [p1]; ring
      rw [this, cos_sq_pi_div_two_sub_add_int_pi]
    have hp2c : (Real.cos (p2 + δ)) ^ 2 = (Real.sin t2) ^ 2 := by
      have : p2 + δ = Real.pi / 2 - t2 + (0 : ℤ) * Real.pi := by dsimp only [p2]; ring
      rw [this, cos_sq_pi_div_two_sub_add_int_pi]
    have hp3c : (Real.cos (p3 + δ)) ^ 2 = (Real.sin t3) ^ 2 := by
      have : p3 + δ = Real.pi / 2 - t3 + (0 : ℤ) * Real.pi := by dsimp only [p3]; ring
      rw [this, cos_sq_pi_div_two_sub_add_int_pi]
    rw [hp1c, hp2c, hp3c] at hbound
    have h1 := mul_le_mul_of_nonneg_left (hsin_le θ1 hθ1) ha1.le
    have h2 := mul_le_mul_of_nonneg_left (hsin_le θ2 hθ2) ha2.le
    have h3 := mul_le_mul_of_nonneg_left (hsin_le θ3 hθ3) ha3.le
    have hor : 0 < |θ1| ∨ 0 < |θ2| ∨ 0 < |θ3| := by
      by_contra hall; push Not at hall
      have := abs_nonneg θ1; have := abs_nonneg θ2; have := abs_nonneg θ3; linarith
    rcases hor with h | h | h
    · have := mul_lt_mul_of_pos_left (hsin_lt θ1 hθ1 h) ha1; linarith
    · have := mul_lt_mul_of_pos_left (hsin_lt θ2 hθ2 h) ha2; linarith
    · have := mul_lt_mul_of_pos_left (hsin_lt θ3 hθ3 h) ha3; linarith
  have hn0 : n = 0 := by
    by_contra hne
    have habs_le : |θ1 + θ2 + θ3| ≤ |θ1| + |θ2| + |θ3| := by
      linarith [abs_add_le (θ1 + θ2) θ3, abs_add_le θ1 θ2]
    by_cases hnpos : 1 ≤ n
    · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
      have : Ψ - 3 * δ < θ1 + θ2 + θ3 := by nlinarith [Real.pi_pos]
      linarith [le_abs_self (θ1 + θ2 + θ3)]
    · have hnneg : n ≤ -1 := by omega
      have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast hnneg
      have : θ1 + θ2 + θ3 < -(Ψ - 3 * δ) := by nlinarith [Real.pi_pos]
      linarith [neg_le_abs (θ1 + θ2 + θ3)]
  have hm_odd : m1 + m2 + m3 = 2 * q - 1 := by dsimp only [n] at hn0; omega
  have hsum_ge : Ψ - 3 * δ ≤ θ1 + θ2 + θ3 := by
    have : θ1 + θ2 + θ3 = Real.pi / 2 - 3 * δ - γ := by rw [hsum_θ, hn0]; simp
    linarith
  have hθ1_nn : 0 ≤ θ1 := by linarith [le_abs_self θ1, le_abs_self θ2, le_abs_self θ3, neg_le_abs θ1]
  have hθ2_nn : 0 ≤ θ2 := by linarith [le_abs_self θ1, le_abs_self θ2, le_abs_self θ3, neg_le_abs θ2]
  have hθ3_nn : 0 ≤ θ3 := by linarith [le_abs_self θ1, le_abs_self θ2, le_abs_self θ3, neg_le_abs θ3]
  have hsum_exact : θ1 + θ2 + θ3 = Ψ - 3 * δ := by
    rw [abs_of_nonneg hθ1_nn, abs_of_nonneg hθ2_nn, abs_of_nonneg hθ3_nn] at hS_eq; exact hS_eq
  -- 1D Fermat for pairs (1, 2) and (2, 3)
  have h12 : a1 * Real.sin (2 * θ1) = a2 * Real.sin (2 * θ2) := by
    let g := fun ε => a1 * (Real.sin (θ1 + ε)) ^ 2 + a2 * (Real.sin (θ2 - ε)) ^ 2
    have hloc : IsLocalMin g 0 := by
      refine Filter.Eventually.of_forall fun ε => ?_
      have hfeas' : Real.sin Ψ ≤ Real.cos ((φ1 - ε) + (φ2 + ε) + φ3) := by
        have : (φ1 - ε) + (φ2 + ε) + φ3 = φ1 + φ2 + φ3 := by ring
        rw [this]; exact hfeas
      have hb := hmin (φ1 - ε) (φ2 + ε) φ3 hfeas'
      have hc1 : (Real.cos ((φ1 - ε) + δ)) ^ 2 = (Real.sin (θ1 + ε)) ^ 2 := by
        have : (φ1 - ε) + δ = Real.pi / 2 - (θ1 + ε) + m1 * Real.pi := by linarith
        rw [this, cos_sq_pi_div_two_sub_add_int_pi]
      have hc2 : (Real.cos ((φ2 + ε) + δ)) ^ 2 = (Real.sin (θ2 - ε)) ^ 2 := by
        have : (φ2 + ε) + δ = Real.pi / 2 - (θ2 - ε) + m2 * Real.pi := by linarith
        rw [this, cos_sq_pi_div_two_sub_add_int_pi]
      rw [hφ1, hφ2, cos_sq_pi_div_two_sub_add_int_pi, cos_sq_pi_div_two_sub_add_int_pi,
          hc1, hc2] at hb
      dsimp only [g]; simp only [add_zero, sub_zero]; linarith
    have hd := hloc.hasDerivAt_eq_zero (hasDerivAt_pair_phase a1 a2 θ1 θ2)
    linarith
  have h23 : a2 * Real.sin (2 * θ2) = a3 * Real.sin (2 * θ3) := by
    let g := fun ε => a2 * (Real.sin (θ2 + ε)) ^ 2 + a3 * (Real.sin (θ3 - ε)) ^ 2
    have hloc : IsLocalMin g 0 := by
      refine Filter.Eventually.of_forall fun ε => ?_
      have hfeas' : Real.sin Ψ ≤ Real.cos (φ1 + (φ2 - ε) + (φ3 + ε)) := by
        have : φ1 + (φ2 - ε) + (φ3 + ε) = φ1 + φ2 + φ3 := by ring
        rw [this]; exact hfeas
      have hb := hmin φ1 (φ2 - ε) (φ3 + ε) hfeas'
      have hc2 : (Real.cos ((φ2 - ε) + δ)) ^ 2 = (Real.sin (θ2 + ε)) ^ 2 := by
        have : (φ2 - ε) + δ = Real.pi / 2 - (θ2 + ε) + m2 * Real.pi := by linarith
        rw [this, cos_sq_pi_div_two_sub_add_int_pi]
      have hc3 : (Real.cos ((φ3 + ε) + δ)) ^ 2 = (Real.sin (θ3 - ε)) ^ 2 := by
        have : (φ3 + ε) + δ = Real.pi / 2 - (θ3 - ε) + m3 * Real.pi := by linarith
        rw [this, cos_sq_pi_div_two_sub_add_int_pi]
      rw [hφ2, hφ3, cos_sq_pi_div_two_sub_add_int_pi, cos_sq_pi_div_two_sub_add_int_pi,
          hc2, hc3] at hb
      dsimp only [g]; simp only [add_zero, sub_zero]; linarith
    have hd := hloc.hasDerivAt_eq_zero (hasDerivAt_pair_phase a2 a3 θ2 θ3)
    linarith
  have hθ1_lt : θ1 < Real.pi / 2 := by linarith
  have hθ2_lt : θ2 < Real.pi / 2 := by linarith
  have hθ3_lt : θ3 < Real.pi / 2 := by linarith
  set μ := a1 * Real.sin (2 * θ1)
  have hμ_pos : 0 < μ := by
    have hor : 0 < θ1 ∨ 0 < θ2 ∨ 0 < θ3 := by
      by_contra hall; push Not at hall; linarith
    rcases hor with h | h | h
    · have hs : 0 < Real.sin (2 * θ1) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      positivity
    · have hs : 0 < Real.sin (2 * θ2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have : 0 < a2 * Real.sin (2 * θ2) := by positivity
      linarith
    · have hs : 0 < Real.sin (2 * θ3) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have : 0 < a3 * Real.sin (2 * θ3) := by positivity
      linarith
  have hθ1_pos : 0 < θ1 := by
    rcases eq_or_lt_of_le hθ1_nn with h | h
    · have : μ = 0 := by dsimp only [μ]; rw [← h]; simp
      linarith
    · exact h
  have hθ2_pos : 0 < θ2 := by
    rcases eq_or_lt_of_le hθ2_nn with h | h
    · have : μ = 0 := by rw [h12, ← h]; simp
      linarith
    · exact h
  have hθ3_pos : 0 < θ3 := by
    rcases eq_or_lt_of_le hθ3_nn with h | h
    · have : μ = 0 := by rw [h12, h23, ← h]; simp
      linarith
    · exact h
  exact ⟨θ1, θ2, θ3, μ, m1, m2, m3, q, ⟨hθ1_pos, hθ1_lt⟩, ⟨hθ2_pos, hθ2_lt⟩, ⟨hθ3_pos, hθ3_lt⟩,
    hsum_exact, hφ1, hφ2, hφ3, hm_odd, hμ_pos, rfl, h12.symm, (h12.trans h23).symm⟩

/-! ## 6. Three-Branch Derivative Lower Bound `∂_δ J(Z*; δ) ≥ 0` (Branches A, B, C) -/

lemma ellJ_deriv_eq_mu_tan {w1 w2 w3 t δ μ θ1 θ2 θ3 : ℝ} {m1 m2 m3 : ℤ} {Z : EllPoint}
    (hK : 0 < K_val t δ)
    (hθ1 : 0 < θ1 ∧ θ1 < Real.pi / 2)
    (hθ2 : 0 < θ2 ∧ θ2 < Real.pi / 2)
    (hθ3 : 0 < θ3 ∧ θ3 < Real.pi / 2)
    (hφ1 : Z.2.1 + δ = Real.pi / 2 - θ1 + m1 * Real.pi)
    (hφ2 : Z.2.2.1 + δ = Real.pi / 2 - θ2 + m2 * Real.pi)
    (hφ3 : Z.2.2.2 + δ = Real.pi / 2 - θ3 + m3 * Real.pi)
    (hμ1 : K_val t δ * w1 * Z.1.1 ^ 2 * Real.sin (2 * θ1) = μ)
    (hμ2 : K_val t δ * w2 * Z.1.2.1 ^ 2 * Real.sin (2 * θ2) = μ)
    (hμ3 : K_val t δ * w3 * Z.1.2.2 ^ 2 * Real.sin (2 * θ3) = μ) :
    ellJ_deriv w1 w2 w3 t δ Z =
      μ * (K_deriv t δ / (2 * K_val t δ) *
        (Real.tan θ1 + Real.tan θ2 + Real.tan θ3) - 3) := by
  have hterm : ∀ (w r θ φ : ℝ) (m : ℤ),
      0 < θ → θ < Real.pi / 2 →
      φ + δ = Real.pi / 2 - θ + m * Real.pi →
      K_val t δ * w * r ^ 2 * Real.sin (2 * θ) = μ →
      w * r ^ 2 * (Real.cos (φ + δ)) ^ 2 = μ / (2 * K_val t δ) * Real.tan θ ∧
      K_val t δ * (w * r ^ 2 * Real.sin (2 * (φ + δ))) = μ := by
    intro w r θ φ m h0 h1 hφ hμ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    rw [hφ, cos_sq_pi_div_two_sub_add_int_pi, sin_two_pi_div_two_sub_add_int_pi]
    constructor
    · rw [Real.tan_eq_sin_div_cos, ← hμ, Real.sin_two_mul]
      field_simp [hK.ne', hs.ne', hc.ne']
    · linarith
  obtain ⟨ht1a, ht1b⟩ := hterm w1 Z.1.1 θ1 Z.2.1 m1 hθ1.1 hθ1.2 hφ1 hμ1
  obtain ⟨ht2a, ht2b⟩ := hterm w2 Z.1.2.1 θ2 Z.2.2.1 m2 hθ2.1 hθ2.2 hφ2 hμ2
  obtain ⟨ht3a, ht3b⟩ := hterm w3 Z.1.2.2 θ3 Z.2.2.2 m3 hθ3.1 hθ3.2 hφ3 hμ3
  unfold ellJ_deriv
  rw [ht1a, ht2a, ht3a]
  have hsub :
      K_val t δ *
        (w1 * Z.1.1 ^ 2 * Real.sin (2 * (Z.2.1 + δ)) +
         w2 * Z.1.2.1 ^ 2 * Real.sin (2 * (Z.2.2.1 + δ)) +
         w3 * Z.1.2.2 ^ 2 * Real.sin (2 * (Z.2.2.2 + δ))) = 3 * μ := by
    linarith
  rw [hsub]; ring

/-- **Branch A (inactive phase constraint)**: `r₁² + r₂² + r₃² ≤ 1 + 2 r₁ r₂ r₃ sin(3δ)`
implies `r_k cos(φ_k + δ) = 0` for all `k`, hence `∂_δ J(Z*; δ) = 0`. -/
lemma ellJ_deriv_nonneg_branchA {w1 w2 w3 t δ : ℝ} {Z : EllPoint}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 6)
    (ht1 : 1 < t) (ht_ub : t < 4 * (Real.cos (alphaC δ)) ^ 2)
    (hZ : Z ∈ ellK) (hmin : IsMinOn (ellJ w1 w2 w3 t δ) ellK Z)
    (hA : Z.1.1 ^ 2 + Z.1.2.1 ^ 2 + Z.1.2.2 ^ 2 ≤
      1 + 2 * Z.1.1 * Z.1.2.1 * Z.1.2.2 * Real.sin (3 * δ)) :
    0 ≤ ellJ_deriv w1 w2 w3 t δ Z := by
  have hK : 0 < K_val t δ := K_val_pos hδ0.le hδ1 ht1 ht_ub
  let p1 := Real.pi / 2 - δ
  let p2 := Real.pi / 2 - δ
  let p3 := -(Real.pi / 2) - δ
  have hdet : 0 ≤ ellDet ((Z.1.1, Z.1.2.1, Z.1.2.2), (p1, p2, p3)) := by
    unfold ellDet
    have hsum : p1 + p2 + p3 = Real.pi / 2 - 3 * δ := by dsimp only [p1, p2, p3]; ring
    rw [hsum, Real.cos_pi_div_two_sub]
    linarith
  have hle := isMinOn_ellK_unrestricted hmin hZ.1.1.1 hZ.1.1.2.1 hZ.1.1.2.2 hdet
  unfold ellJ at hle
  have hc1 : Real.cos (p1 + δ) = 0 := by
    have : p1 + δ = Real.pi / 2 := by dsimp only [p1]; ring
    rw [this, Real.cos_pi_div_two]
  have hc3 : Real.cos (p3 + δ) = 0 := by
    have : p3 + δ = -(Real.pi / 2) := by dsimp only [p3]; ring
    rw [this, Real.cos_neg, Real.cos_pi_div_two]
  dsimp only at hle
  rw [hc1, hc3] at hle
  have hnn1 : 0 ≤ w1 * Z.1.1 ^ 2 * K_val t δ * (Real.cos (Z.2.1 + δ)) ^ 2 := by positivity
  have hnn2 : 0 ≤ w2 * Z.1.2.1 ^ 2 * K_val t δ * (Real.cos (Z.2.2.1 + δ)) ^ 2 := by positivity
  have hnn3 : 0 ≤ w3 * Z.1.2.2 ^ 2 * K_val t δ * (Real.cos (Z.2.2.2 + δ)) ^ 2 := by positivity
  have hzero1 : Z.1.1 * Real.cos (Z.2.1 + δ) = 0 := by
    have hsum0 : w1 * Z.1.1 ^ 2 * K_val t δ * (Real.cos (Z.2.1 + δ)) ^ 2 = 0 := by linarith
    have hsq : (Z.1.1 * Real.cos (Z.2.1 + δ)) ^ 2 = 0 := by
      have : w1 * K_val t δ * (Z.1.1 * Real.cos (Z.2.1 + δ)) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    exact sq_eq_zero_iff.mp hsq
  have hzero2 : Z.1.2.1 * Real.cos (Z.2.2.1 + δ) = 0 := by
    have hsum0 : w2 * Z.1.2.1 ^ 2 * K_val t δ * (Real.cos (Z.2.2.1 + δ)) ^ 2 = 0 := by linarith
    have hsq : (Z.1.2.1 * Real.cos (Z.2.2.1 + δ)) ^ 2 = 0 := by
      have : w2 * K_val t δ * (Z.1.2.1 * Real.cos (Z.2.2.1 + δ)) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    exact sq_eq_zero_iff.mp hsq
  have hzero3 : Z.1.2.2 * Real.cos (Z.2.2.2 + δ) = 0 := by
    have hsum0 : w3 * Z.1.2.2 ^ 2 * K_val t δ * (Real.cos (Z.2.2.2 + δ)) ^ 2 = 0 := by linarith
    have hsq : (Z.1.2.2 * Real.cos (Z.2.2.2 + δ)) ^ 2 = 0 := by
      have : w3 * K_val t δ * (Z.1.2.2 * Real.cos (Z.2.2.2 + δ)) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    exact sq_eq_zero_iff.mp hsq
  have hderiv_zero : ellJ_deriv w1 w2 w3 t δ Z = 0 := by
    unfold ellJ_deriv
    rw [Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul]
    have h1a : Z.1.1 ^ 2 * (Real.cos (Z.2.1 + δ)) ^ 2 = (Z.1.1 * Real.cos (Z.2.1 + δ)) ^ 2 := by ring
    have h2a : Z.1.2.1 ^ 2 * (Real.cos (Z.2.2.1 + δ)) ^ 2 = (Z.1.2.1 * Real.cos (Z.2.2.1 + δ)) ^ 2 := by ring
    have h3a : Z.1.2.2 ^ 2 * (Real.cos (Z.2.2.2 + δ)) ^ 2 = (Z.1.2.2 * Real.cos (Z.2.2.2 + δ)) ^ 2 := by ring
    have h1b : Z.1.1 ^ 2 * (2 * Real.sin (Z.2.1 + δ) * Real.cos (Z.2.1 + δ)) =
        2 * Z.1.1 * Real.sin (Z.2.1 + δ) * (Z.1.1 * Real.cos (Z.2.1 + δ)) := by ring
    have h2b : Z.1.2.1 ^ 2 * (2 * Real.sin (Z.2.2.1 + δ) * Real.cos (Z.2.2.1 + δ)) =
        2 * Z.1.2.1 * Real.sin (Z.2.2.1 + δ) * (Z.1.2.1 * Real.cos (Z.2.2.1 + δ)) := by ring
    have h3b : Z.1.2.2 ^ 2 * (2 * Real.sin (Z.2.2.2 + δ) * Real.cos (Z.2.2.2 + δ)) =
        2 * Z.1.2.2 * Real.sin (Z.2.2.2 + δ) * (Z.1.2.2 * Real.cos (Z.2.2.2 + δ)) := by ring
    linear_combination
      K_deriv t δ * w1 * h1a + K_deriv t δ * w2 * h2a + K_deriv t δ * w3 * h3a -
      K_val t δ * w1 * h1b - K_val t δ * w2 * h2b - K_val t δ * w3 * h3b +
      K_deriv t δ * w1 * (Z.1.1 * Real.cos (Z.2.1 + δ)) * hzero1 +
      K_deriv t δ * w2 * (Z.1.2.1 * Real.cos (Z.2.2.1 + δ)) * hzero2 +
      K_deriv t δ * w3 * (Z.1.2.2 * Real.cos (Z.2.2.2 + δ)) * hzero3 -
      K_val t δ * w1 * (2 * Z.1.1 * Real.sin (Z.2.1 + δ)) * hzero1 -
      K_val t δ * w2 * (2 * Z.1.2.1 * Real.sin (Z.2.2.1 + δ)) * hzero2 -
      K_val t δ * w3 * (2 * Z.1.2.2 * Real.sin (Z.2.2.2 + δ)) * hzero3
  linarith

/-- **Branch B (active constraint, `r₁, r₂, r₃ > 0` and `C = 1`)**:
uses `unified_phase_min` with `Ψ = π/2`, `tan_jensen3`, and `K_log_deriv_ge_cot_beta`. -/
lemma ellJ_deriv_nonneg_branchB {w1 w2 w3 t δ : ℝ} {Z : EllPoint}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 6)
    (ht1 : 1 < t) (ht_ub : t < 4 * (Real.cos (alphaC δ)) ^ 2)
    (hZ : Z ∈ ellK) (hmin : IsMinOn (ellJ w1 w2 w3 t δ) ellK Z)
    (hr1 : 0 < Z.1.1) (hr2 : 0 < Z.1.2.1) (hr3 : 0 < Z.1.2.2)
    (hC1 : sphC Z.1.1 Z.1.2.1 Z.1.2.2 = 1) :
    0 ≤ ellJ_deriv w1 w2 w3 t δ Z := by
  have hK : 0 < K_val t δ := K_val_pos hδ0.le hδ1 ht1 ht_ub
  have hdet_eq : ∀ p1 p2 p3 : ℝ,
      ellDet ((Z.1.1, Z.1.2.1, Z.1.2.2), (p1, p2, p3)) =
        2 * Z.1.1 * Z.1.2.1 * Z.1.2.2 * (Real.cos (p1 + p2 + p3) - 1) := by
    intro p1 p2 p3
    have hsum : Z.1.1 ^ 2 + Z.1.2.1 ^ 2 + Z.1.2.2 ^ 2 - 1 = 2 * Z.1.1 * Z.1.2.1 * Z.1.2.2 := by
      unfold sphC at hC1
      exact (div_eq_one_iff_eq (by positivity)).mp hC1
    unfold ellDet; linarith
  have hfeas : Real.sin (Real.pi / 2) ≤ Real.cos (Z.2.1 + Z.2.2.1 + Z.2.2.2) := by
    rw [Real.sin_pi_div_two]
    have h0 := hZ.2
    rw [show Z = ((Z.1.1, Z.1.2.1, Z.1.2.2), (Z.2.1, Z.2.2.1, Z.2.2.2)) from rfl, hdet_eq] at h0
    have hprod : 0 < 2 * Z.1.1 * Z.1.2.1 * Z.1.2.2 := by positivity
    nlinarith only [h0, hprod]
  have hphase_min : ∀ p1 p2 p3 : ℝ, Real.sin (Real.pi / 2) ≤ Real.cos (p1 + p2 + p3) →
      K_val t δ * w1 * Z.1.1 ^ 2 * (Real.cos (Z.2.1 + δ)) ^ 2 +
      K_val t δ * w2 * Z.1.2.1 ^ 2 * (Real.cos (Z.2.2.1 + δ)) ^ 2 +
      K_val t δ * w3 * Z.1.2.2 ^ 2 * (Real.cos (Z.2.2.2 + δ)) ^ 2 ≤
      K_val t δ * w1 * Z.1.1 ^ 2 * (Real.cos (p1 + δ)) ^ 2 +
      K_val t δ * w2 * Z.1.2.1 ^ 2 * (Real.cos (p2 + δ)) ^ 2 +
      K_val t δ * w3 * Z.1.2.2 ^ 2 * (Real.cos (p3 + δ)) ^ 2 := by
    intro p1 p2 p3 hp
    rw [Real.sin_pi_div_two] at hp
    have hdet : 0 ≤ ellDet ((Z.1.1, Z.1.2.1, Z.1.2.2), (p1, p2, p3)) := by
      rw [hdet_eq]; exact mul_nonneg (by positivity) (by linarith)
    have hle := isMinOn_ellK_unrestricted hmin hZ.1.1.1 hZ.1.1.2.1 hZ.1.1.2.2 hdet
    unfold ellJ at hle; linarith
  obtain ⟨θ1, θ2, θ3, μ, m1, m2, m3, _, hθ1, hθ2, hθ3, hsum, hφ1, hφ2, hφ3, _, hμ, hμ1, hμ2, hμ3⟩ :=
    unified_phase_min (by positivity) (by positivity) (by positivity) hδ0 hδ1
      (by linarith) le_rfl hfeas hphase_min
  rw [ellJ_deriv_eq_mu_tan hK hθ1 hθ2 hθ3 hφ1 hφ2 hφ3 hμ1 hμ2 hμ3]
  have hjens := tan_jensen3 hθ1.1.le hθ1.2 hθ2.1.le hθ2.2 hθ3.1.le hθ3.2
  have havg : (θ1 + θ2 + θ3) / 3 = betaC δ := by unfold betaC; linarith
  rw [havg] at hjens
  have hcot := K_log_deriv_ge_cot_beta hδ0.le hδ1 ht1 ht_ub
  obtain ⟨_, _, hsb, hcb⟩ := alphaC_trig_pos hδ0.le hδ1
  have htan_pos : 0 < Real.tan (betaC δ) := by rw [Real.tan_eq_sin_div_cos]; positivity
  have hprod_eq : (Real.cos (betaC δ) / Real.sin (betaC δ)) * Real.tan (betaC δ) = 1 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hsb.ne', hcb.ne']
  have hge3 : 3 ≤ K_deriv t δ / (2 * K_val t δ) * (Real.tan θ1 + Real.tan θ2 + Real.tan θ3) := by
    have h1 : 3 * Real.tan (betaC δ) ≤ Real.tan θ1 + Real.tan θ2 + Real.tan θ3 := by linarith
    have h2 : 0 ≤ K_deriv t δ / (2 * K_val t δ) := le_trans (by positivity) hcot
    have h3 : 3 * ((Real.cos (betaC δ) / Real.sin (betaC δ)) * Real.tan (betaC δ)) ≤
        K_deriv t δ / (2 * K_val t δ) * (Real.tan θ1 + Real.tan θ2 + Real.tan θ3) := by
      nlinarith only [h1, h2, hcot, htan_pos]
    linarith
  nlinarith only [hμ, hge3]

/-- **Branch C 1D Radial-Phase Stationarity Lemma** (zero KKT / zero IFT):
holding `r₂, r₃, θ₂, θ₃` fixed and varying `r₁` along the smooth feasible 1D curve
`θ₁(r₁) = arcsin(C(r₁, r₂, r₃)) - 3δ - θ₂ - θ₃` yields `D₁ = B cot θ₁ - A tan θ₁`. -/
lemma branchC_stationarity_coord1 {w1 t δ r1 r2 r3 φ1 φ2 φ3 θ1 θ2 θ3 : ℝ} {m1 m2 m3 q : ℤ}
    (hw1 : 0 < w1) (hK : 0 < K_val t δ)
    (hr1 : 0 < r1) (hr1' : r1 < 1) (hr2 : 0 < r2) (hr3 : 0 < r3)
    (hC_gt : -1 < sphC r1 r2 r3) (hC_lt : sphC r1 r2 r3 < 1)
    (hθ1 : 0 < θ1 ∧ θ1 < Real.pi / 2)
    (hsum : θ1 + θ2 + θ3 = Real.arcsin (sphC r1 r2 r3) - 3 * δ)
    (hφ1 : φ1 + δ = Real.pi / 2 - θ1 + m1 * Real.pi)
    (hφ2 : φ2 + δ = Real.pi / 2 - θ2 + m2 * Real.pi)
    (hφ3 : φ3 + δ = Real.pi / 2 - θ3 + m3 * Real.pi)
    (hodd : m1 + m2 + m3 = 2 * q - 1)
    (hmin1 : ∀ x p1 : ℝ, x ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ ellDet ((x, r2, r3), (p1, φ2, φ3)) →
      w1 * r1 ^ 2 * (-t + K_val t δ * (Real.cos (φ1 + δ)) ^ 2) ≤
        w1 * x ^ 2 * (-t + K_val t δ * (Real.cos (p1 + δ)) ^ 2)) :
    sphD r1 r2 r3 =
      (t / K_val t δ) * (Real.cos θ1 / Real.sin θ1) -
        (1 - t / K_val t δ) * (Real.sin θ1 / Real.cos θ1) := by
  let C1 := fun x => sphC x r2 r3
  let θ1_fn := fun x => Real.arcsin (C1 x) - 3 * δ - θ2 - θ3
  let p1_fn := fun x => Real.pi / 2 - δ - θ1_fn x + m1 * Real.pi
  let h1 := fun x => w1 * x ^ 2 * (-t + K_val t δ * (Real.sin (θ1_fn x)) ^ 2)
  have hC1_at : C1 r1 = sphC r1 r2 r3 := rfl
  have hθ1_at : θ1_fn r1 = θ1 := by dsimp only [θ1_fn, C1]; linarith
  have hC1_deriv : HasDerivAt C1 ((r1 ^ 2 - r2 ^ 2 - r3 ^ 2 + 1) / (2 * r1 ^ 2 * r2 * r3)) r1 := by
    have hnum : HasDerivAt (fun x => x ^ 2 + r2 ^ 2 + r3 ^ 2 - 1) (2 * r1) r1 := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r1) r1 := by
        have h := (hasDerivAt_id' r1).pow 2
        rw [show (↑(2 : ℕ) : ℝ) * r1 ^ (2 - 1) * 1 = 2 * r1 by norm_num] at h; exact h
      have h1 := ((hp.add (hasDerivAt_const r1 (r2 ^ 2))).add (hasDerivAt_const r1 (r3 ^ 2))).sub
        (hasDerivAt_const r1 1)
      rw [add_zero, add_zero, sub_zero] at h1; exact h1
    have hden : HasDerivAt (fun x => 2 * x * r2 * r3) (2 * r2 * r3) r1 := by
      have h : HasDerivAt (fun x : ℝ => (2 * r2 * r3) * x) ((2 * r2 * r3) * 1) r1 :=
        (hasDerivAt_id' r1).const_mul (2 * r2 * r3)
      rw [mul_one] at h
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_); ring
    have hdiv := hnum.div hden (by positivity)
    have hEq : (2 * r1 * (2 * r1 * r2 * r3) - (r1 ^ 2 + r2 ^ 2 + r3 ^ 2 - 1) * (2 * r2 * r3)) /
        (2 * r1 * r2 * r3) ^ 2 = (r1 ^ 2 - r2 ^ 2 - r3 ^ 2 + 1) / (2 * r1 ^ 2 * r2 * r3) := by
      field_simp [hr1.ne', hr2.ne', hr3.ne']; ring
    rw [hEq] at hdiv
    exact hdiv
  have hθ1_deriv : HasDerivAt θ1_fn (sphD r1 r2 r3 / r1) r1 := by
    have harc := (Real.hasDerivAt_arcsin (by linarith) (by linarith)).comp r1 hC1_deriv
    have hsub := ((harc.sub (hasDerivAt_const r1 (3 * δ))).sub (hasDerivAt_const r1 θ2)).sub
      (hasDerivAt_const r1 θ3)
    rw [sub_zero, sub_zero, sub_zero] at hsub
    have hs_pos : 0 < Real.sqrt (1 - (sphC r1 r2 r3) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    have hEq : 1 / Real.sqrt (1 - (C1 r1) ^ 2) *
        ((r1 ^ 2 - r2 ^ 2 - r3 ^ 2 + 1) / (2 * r1 ^ 2 * r2 * r3)) = sphD r1 r2 r3 / r1 := by
      dsimp only [C1]
      rw [sphD_eq_alt hr1.ne' hr2.ne' hr3.ne']
      field_simp [hr1.ne', hr2.ne', hr3.ne', hs_pos.ne']; ring
    rw [hEq] at hsub
    exact hsub
  have hh1_deriv : HasDerivAt h1
      (2 * w1 * r1 * (-t + K_val t δ * (Real.sin θ1) ^ 2 +
        K_val t δ * Real.sin θ1 * Real.cos θ1 * sphD r1 r2 r3)) r1 := by
    have hsin : HasDerivAt (fun x => Real.sin (θ1_fn x)) (Real.cos θ1 * (sphD r1 r2 r3 / r1)) r1 := by
      have h := (Real.hasDerivAt_sin (θ1_fn r1)).comp r1 hθ1_deriv
      rw [hθ1_at] at h; exact h
    have hsq : HasDerivAt (fun x => (Real.sin (θ1_fn x)) ^ 2)
        (2 * Real.sin θ1 * (Real.cos θ1 * (sphD r1 r2 r3 / r1))) r1 := by
      have h := hsin.pow 2
      rw [hθ1_at, show (↑(2 : ℕ) : ℝ) * Real.sin θ1 ^ (2 - 1) * (Real.cos θ1 * (sphD r1 r2 r3 / r1)) =
        2 * Real.sin θ1 * (Real.cos θ1 * (sphD r1 r2 r3 / r1)) by norm_num] at h
      exact h
    have hbr : HasDerivAt (fun x => -t + K_val t δ * (Real.sin (θ1_fn x)) ^ 2)
        (K_val t δ * (2 * Real.sin θ1 * (Real.cos θ1 * (sphD r1 r2 r3 / r1)))) r1 := by
      have h := (hasDerivAt_const r1 (-t)).add (hsq.const_mul (K_val t δ))
      rw [zero_add] at h; exact h
    have hwx : HasDerivAt (fun x => w1 * x ^ 2) (w1 * (2 * r1)) r1 := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r1) r1 := by
        have h := (hasDerivAt_id' r1).pow 2
        rw [show (↑(2 : ℕ) : ℝ) * r1 ^ (2 - 1) * 1 = 2 * r1 by norm_num] at h; exact h
      exact hp.const_mul w1
    have hprod := hwx.mul hbr
    rw [hθ1_at] at hprod
    have hEq :
        w1 * (2 * r1) * (-t + K_val t δ * Real.sin θ1 ^ 2) +
        w1 * r1 ^ 2 * (K_val t δ * (2 * Real.sin θ1 * (Real.cos θ1 * (sphD r1 r2 r3 / r1)))) =
        2 * w1 * r1 * (-t + K_val t δ * Real.sin θ1 ^ 2 +
          K_val t δ * Real.sin θ1 * Real.cos θ1 * sphD r1 r2 r3) := by
      field_simp [hr1.ne']
    rw [hEq] at hprod; exact hprod
  have hh1_loc : IsLocalMin h1 r1 := by
    have hopen1 : ∀ᶠ x in nhds r1, 0 < x ∧ x < 1 :=
      Ioo_mem_nhds hr1 hr1'
    have hopen2 : ∀ᶠ x in nhds r1, -1 < C1 x ∧ C1 x < 1 :=
      hC1_deriv.continuousAt.eventually (Ioo_mem_nhds hC_gt hC_lt)
    filter_upwards [hopen1, hopen2] with x hx hCx
    have hdet : 0 ≤ ellDet ((x, r2, r3), (p1_fn x, φ2, φ3)) := by
      have hsum_p : p1_fn x + φ2 + φ3 = (Real.pi / 2 - Real.arcsin (C1 x)) + (q : ℝ) * (2 * Real.pi) := by
        have hodd' : (m1 : ℝ) + (m2 : ℝ) + (m3 : ℝ) = 2 * (q : ℝ) - 1 := by exact_mod_cast hodd
        have hodd_pi : (m1 : ℝ) * Real.pi + (m2 : ℝ) * Real.pi + (m3 : ℝ) * Real.pi =
            (2 * (q : ℝ) - 1) * Real.pi := by linear_combination Real.pi * hodd'
        dsimp only [p1_fn, θ1_fn]; linarith
      have hcos_p : Real.cos (p1_fn x + φ2 + φ3) = C1 x := by
        rw [hsum_p, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two_sub,
            Real.sin_arcsin hCx.1.le hCx.2.le]
      unfold ellDet; rw [hcos_p]
      dsimp only [C1]; unfold sphC
      have hcancel : 2 * x * r2 * r3 * ((x ^ 2 + r2 ^ 2 + r3 ^ 2 - 1) / (2 * x * r2 * r3)) =
          x ^ 2 + r2 ^ 2 + r3 ^ 2 - 1 := by field_simp [hx.1.ne', hr2.ne', hr3.ne']
      linarith
    have hle := hmin1 x (p1_fn x) ⟨hx.1.le, hx.2.le⟩ hdet
    have hc_r1 : (Real.cos (φ1 + δ)) ^ 2 = (Real.sin (θ1_fn r1)) ^ 2 := by
      rw [hφ1, cos_sq_pi_div_two_sub_add_int_pi, hθ1_at]
    have hc_x : (Real.cos (p1_fn x + δ)) ^ 2 = (Real.sin (θ1_fn x)) ^ 2 := by
      have : p1_fn x + δ = Real.pi / 2 - θ1_fn x + m1 * Real.pi := by dsimp only [p1_fn]; ring
      rw [this, cos_sq_pi_div_two_sub_add_int_pi]
    dsimp only [h1]; rwa [← hc_r1, ← hc_x]
  have hzero := hh1_loc.hasDerivAt_eq_zero hh1_deriv
  have hfac0 : -t + K_val t δ * (Real.sin θ1) ^ 2 +
      K_val t δ * Real.sin θ1 * Real.cos θ1 * sphD r1 r2 r3 = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (by positivity)
  have hs : 0 < Real.sin θ1 := Real.sin_pos_of_pos_of_lt_pi hθ1.1 (by linarith)
  have hc : 0 < Real.cos θ1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1.2⟩
  have hcs := Real.sin_sq_add_cos_sq θ1
  field_simp [hK.ne', hs.ne', hc.ne']
  linear_combination hfac0 - t * hcs

/-- **Branch C (active interior constraint, `0 < r_k < 1` and `sin(3δ) < C < 1`)**:
combines `unified_phase_min`, `branchC_stationarity_coord1`, `spherical_cotangent_sum`,
`sphBeta_sub_eq_arctan`, `arctan_jensen3`, and `K_log_deriv_ge_AB_cot_alpha`. -/
lemma ellJ_deriv_nonneg_branchC {w1 w2 w3 t δ : ℝ} {Z : EllPoint}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 6)
    (ht1 : 1 < t) (ht_ub : t < 4 * (Real.cos (alphaC δ)) ^ 2)
    (hZ : Z ∈ ellK) (hmin : IsMinOn (ellJ w1 w2 w3 t δ) ellK Z)
    (hr1 : 0 < Z.1.1) (hr1' : Z.1.1 < 1)
    (hr2 : 0 < Z.1.2.1) (hr2' : Z.1.2.1 < 1)
    (hr3 : 0 < Z.1.2.2) (hr3' : Z.1.2.2 < 1)
    (hC_lo : Real.sin (3 * δ) < sphC Z.1.1 Z.1.2.1 Z.1.2.2)
    (hC_hi : sphC Z.1.1 Z.1.2.1 Z.1.2.2 < 1) :
    0 ≤ ellJ_deriv w1 w2 w3 t δ Z := by
  have hK : 0 < K_val t δ := K_val_pos hδ0.le hδ1 ht1 ht_ub
  set C := sphC Z.1.1 Z.1.2.1 Z.1.2.2
  have hsin3_pos : 0 < Real.sin (3 * δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hC_gt : -1 < C := by linarith
  set Ψ := Real.arcsin C
  have hΨ_lo : 3 * δ < Ψ := by
    have h1 : Real.arcsin (Real.sin (3 * δ)) = 3 * δ :=
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)
    rw [← h1]
    exact Real.arcsin_lt_arcsin (by linarith) hC_lo hC_hi.le
  have hΨ_hi : Ψ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hC_hi
  have hsinΨ : Real.sin Ψ = C := Real.sin_arcsin hC_gt.le hC_hi.le
  have hdet_eq : ∀ p1 p2 p3 : ℝ,
      ellDet ((Z.1.1, Z.1.2.1, Z.1.2.2), (p1, p2, p3)) =
        2 * Z.1.1 * Z.1.2.1 * Z.1.2.2 * (Real.cos (p1 + p2 + p3) - C) := by
    intro p1 p2 p3
    have hsum : Z.1.1 ^ 2 + Z.1.2.1 ^ 2 + Z.1.2.2 ^ 2 - 1 = 2 * Z.1.1 * Z.1.2.1 * Z.1.2.2 * C := by
      dsimp only [C]; unfold sphC; field_simp [hr1.ne', hr2.ne', hr3.ne']
    unfold ellDet; linarith
  have hfeas : Real.sin Ψ ≤ Real.cos (Z.2.1 + Z.2.2.1 + Z.2.2.2) := by
    rw [hsinΨ]
    have h0 := hZ.2
    rw [show Z = ((Z.1.1, Z.1.2.1, Z.1.2.2), (Z.2.1, Z.2.2.1, Z.2.2.2)) from rfl, hdet_eq] at h0
    have hprod : 0 < 2 * Z.1.1 * Z.1.2.1 * Z.1.2.2 := by positivity
    nlinarith only [h0, hprod]
  have hphase_min : ∀ p1 p2 p3 : ℝ, Real.sin Ψ ≤ Real.cos (p1 + p2 + p3) →
      K_val t δ * w1 * Z.1.1 ^ 2 * (Real.cos (Z.2.1 + δ)) ^ 2 +
      K_val t δ * w2 * Z.1.2.1 ^ 2 * (Real.cos (Z.2.2.1 + δ)) ^ 2 +
      K_val t δ * w3 * Z.1.2.2 ^ 2 * (Real.cos (Z.2.2.2 + δ)) ^ 2 ≤
      K_val t δ * w1 * Z.1.1 ^ 2 * (Real.cos (p1 + δ)) ^ 2 +
      K_val t δ * w2 * Z.1.2.1 ^ 2 * (Real.cos (p2 + δ)) ^ 2 +
      K_val t δ * w3 * Z.1.2.2 ^ 2 * (Real.cos (p3 + δ)) ^ 2 := by
    intro p1 p2 p3 hp
    rw [hsinΨ] at hp
    have hdet : 0 ≤ ellDet ((Z.1.1, Z.1.2.1, Z.1.2.2), (p1, p2, p3)) := by
      rw [hdet_eq]; exact mul_nonneg (by positivity) (by linarith)
    have hle := isMinOn_ellK_unrestricted hmin hZ.1.1.1 hZ.1.1.2.1 hZ.1.1.2.2 hdet
    unfold ellJ at hle; linarith
  obtain ⟨θ1, θ2, θ3, μ, m1, m2, m3, q, hθ1, hθ2, hθ3, hsum_θ, hφ1, hφ2, hφ3, hodd,
    hμ, hμ1, hμ2, hμ3⟩ :=
    unified_phase_min (by positivity) (by positivity) (by positivity) hδ0 hδ1
      hΨ_lo hΨ_hi.le hfeas hphase_min
  have hD1 : sphD Z.1.1 Z.1.2.1 Z.1.2.2 =
      (t / K_val t δ) * (Real.cos θ1 / Real.sin θ1) -
        (1 - t / K_val t δ) * (Real.sin θ1 / Real.cos θ1) :=
    branchC_stationarity_coord1 hw1 hK hr1 hr1' hr2 hr3 hC_gt hC_hi hθ1 hsum_θ hφ1 hφ2 hφ3 hodd
      (fun x p1 hx hdet => by
        have hle := isMinOn_ellK_unrestricted hmin hx hZ.1.1.2.1 hZ.1.1.2.2 hdet
        unfold ellJ at hle; linarith)
  have hD2 : sphD Z.1.2.1 Z.1.2.2 Z.1.1 =
      (t / K_val t δ) * (Real.cos θ2 / Real.sin θ2) -
        (1 - t / K_val t δ) * (Real.sin θ2 / Real.cos θ2) :=
    branchC_stationarity_coord1 (q := q) hw2 hK hr2 hr2' hr3 hr1
      (by rwa [sphC_symm2 Z.1.1 Z.1.2.1 Z.1.2.2]) (by rwa [sphC_symm2 Z.1.1 Z.1.2.1 Z.1.2.2])
      hθ2 (by rw [sphC_symm2 Z.1.1 Z.1.2.1 Z.1.2.2]; linarith) hφ2 hφ3 hφ1 (by omega)
      (fun x p2 hx hdet => by
        have hdet' : 0 ≤ ellDet ((Z.1.1, x, Z.1.2.2), (Z.2.1, p2, Z.2.2.2)) := by
          unfold ellDet at hdet ⊢
          have hc : Z.2.1 + p2 + Z.2.2.2 = p2 + Z.2.2.2 + Z.2.1 := by ring
          rw [hc]; linarith
        have hle := isMinOn_ellK_unrestricted hmin hZ.1.1.1 hx hZ.1.1.2.2 hdet'
        unfold ellJ at hle; linarith)
  have hD3 : sphD Z.1.2.2 Z.1.1 Z.1.2.1 =
      (t / K_val t δ) * (Real.cos θ3 / Real.sin θ3) -
        (1 - t / K_val t δ) * (Real.sin θ3 / Real.cos θ3) :=
    branchC_stationarity_coord1 (q := q) hw3 hK hr3 hr3' hr1 hr2
      (by rwa [sphC_symm3 Z.1.1 Z.1.2.1 Z.1.2.2]) (by rwa [sphC_symm3 Z.1.1 Z.1.2.1 Z.1.2.2])
      hθ3 (by rw [sphC_symm3 Z.1.1 Z.1.2.1 Z.1.2.2]; linarith) hφ3 hφ1 hφ2 (by omega)
      (fun x p3 hx hdet => by
        have hdet' : 0 ≤ ellDet ((Z.1.1, Z.1.2.1, x), (Z.2.1, Z.2.2.1, p3)) := by
          unfold ellDet at hdet ⊢
          have hc : Z.2.1 + Z.2.2.1 + p3 = p3 + Z.2.1 + Z.2.2.1 := by ring
          rw [hc]; linarith
        have hle := isMinOn_ellK_unrestricted hmin hZ.1.1.1 hZ.1.1.2.1 hx hdet'
        unfold ellJ at hle; linarith)
  have hsph := spherical_cotangent_sum hr1 hr1' hr2 hr2' hr3 hr3' hC_gt hC_hi
  set B := t / K_val t δ
  set A := 1 - B
  have hB_pos : 0 < B := div_pos (by linarith) hK
  have hAB : A + B = 1 := by dsimp only [A]; ring
  -- Subcase C1 (A ≤ 0) is impossible; Subcase C2 (A > 0) uses arctan Jensen
  by_cases hA : A ≤ 0
  · exfalso
    have hB_ge1 : 1 ≤ B := by dsimp only [A] at hA; linarith
    have hβ_le : ∀ {θ D : ℝ}, 0 < θ → θ < Real.pi / 2 →
        D = B * (Real.cos θ / Real.sin θ) - A * (Real.sin θ / Real.cos θ) → sphBeta D ≤ θ := by
      intro θ D h0 h1 hD
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
      have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
      have hD_ge : Real.tan (Real.pi / 2 - θ) ≤ D := by
        rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, hD]
        have h1' : 0 ≤ (B - 1) * (Real.cos θ / Real.sin θ) := mul_nonneg (by linarith) (by positivity)
        have h2' : 0 ≤ (-A) * (Real.sin θ / Real.cos θ) := mul_nonneg (by linarith) (by positivity)
        linarith
      have harc : Real.pi / 2 - θ ≤ Real.arctan D := by
        have hmono := Real.arctan_mono hD_ge
        rw [Real.arctan_tan (by linarith) (by linarith)] at hmono
        exact hmono
      unfold sphBeta; linarith
    have hb1 := hβ_le hθ1.1 hθ1.2 hD1
    have hb2 := hβ_le hθ2.1 hθ2.2 hD2
    have hb3 := hβ_le hθ3.1 hθ3.2 hD3
    linarith [Real.pi_pos]
  · push Not at hA
    have hsub1 := sphBeta_sub_eq_arctan hA hB_pos hAB hθ1.1 hθ1.2 hD1
    have hsub2 := sphBeta_sub_eq_arctan hA hB_pos hAB hθ2.1 hθ2.2 hD2
    have hsub3 := sphBeta_sub_eq_arctan hA hB_pos hAB hθ3.1 hθ3.2 hD3
    have htan1 : 0 < Real.tan θ1 := Real.tan_pos_of_pos_of_lt_pi_div_two hθ1.1 hθ1.2
    have htan2 : 0 < Real.tan θ2 := Real.tan_pos_of_pos_of_lt_pi_div_two hθ2.1 hθ2.2
    have htan3 : 0 < Real.tan θ3 := Real.tan_pos_of_pos_of_lt_pi_div_two hθ3.1 hθ3.2
    have hjens := arctan_jensen3
      (show 0 ≤ (A / B) * Real.tan θ1 by positivity)
      (show 0 ≤ (A / B) * Real.tan θ2 by positivity)
      (show 0 ≤ (A / B) * Real.tan θ3 by positivity)
    have hsum_arc :
        (Real.arctan ((A / B) * Real.tan θ1) + Real.arctan ((A / B) * Real.tan θ2) +
          Real.arctan ((A / B) * Real.tan θ3)) / 3 = alphaC δ := by
      unfold alphaC; linarith
    rw [hsum_arc] at hjens
    have htan_avg : Real.tan (alphaC δ) ≤ (A / B) * ((Real.tan θ1 + Real.tan θ2 + Real.tan θ3) / 3) := by
      have hal : Real.arctan (Real.tan (alphaC δ)) = alphaC δ :=
        Real.arctan_tan (by unfold alphaC; linarith [Real.pi_pos]) (by unfold alphaC; linarith)
      rw [← hal] at hjens
      have hle := Real.arctan_strictMono.le_iff_le.mp hjens
      linarith
    rw [ellJ_deriv_eq_mu_tan hK hθ1 hθ2 hθ3 hφ1 hφ2 hφ3 hμ1 hμ2 hμ3]
    have hlog := K_log_deriv_ge_AB_cot_alpha hδ0.le hδ1 ht1 ht_ub
    dsimp only at hlog
    obtain ⟨hsa, hca, _, _⟩ := alphaC_trig_pos hδ0.le hδ1
    have hAB_pos : 0 < A / B := div_pos hA hB_pos
    have hge3 : 3 ≤ K_deriv t δ / (2 * K_val t δ) * (Real.tan θ1 + Real.tan θ2 + Real.tan θ3) := by
      have h1 : 3 * (Real.sin (alphaC δ) / Real.cos (alphaC δ)) ≤
          (A / B) * (Real.tan θ1 + Real.tan θ2 + Real.tan θ3) := by
        rw [← Real.tan_eq_sin_div_cos]; linarith
      have h2 : 0 ≤ Real.tan θ1 + Real.tan θ2 + Real.tan θ3 := by linarith
      have h3 : (A / B) * (Real.cos (alphaC δ) / Real.sin (alphaC δ)) *
            (Real.tan θ1 + Real.tan θ2 + Real.tan θ3) ≤
          K_deriv t δ / (2 * K_val t δ) * (Real.tan θ1 + Real.tan θ2 + Real.tan θ3) :=
        mul_le_mul_of_nonneg_right hlog h2
      have h4 : 3 ≤ (A / B) * (Real.cos (alphaC δ) / Real.sin (alphaC δ)) *
          (Real.tan θ1 + Real.tan θ2 + Real.tan θ3) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.cos (alphaC δ) / Real.sin (alphaC δ) by positivity)
        have hcan : (Real.cos (alphaC δ) / Real.sin (alphaC δ)) *
            (3 * (Real.sin (alphaC δ) / Real.cos (alphaC δ))) = 3 := by
          field_simp [hsa.ne', hca.ne']
        linarith
      linarith
    nlinarith only [hμ, hge3]

/-- **Exhaustive 3-Branch Derivative Theorem**: at every global minimizer `Z* ∈ ellK`
for `δ ∈ (0, π/6)` and `t ∈ (1, 4 cos²(δ + π/6))`, we have `∂_δ J(Z*; δ) ≥ 0`. -/
theorem ellJ_deriv_nonneg_of_isMinOn {w1 w2 w3 t δ : ℝ} {Z : EllPoint}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 6)
    (ht1 : 1 < t) (ht_ub : t < 4 * (Real.cos (alphaC δ)) ^ 2)
    (hZ : Z ∈ ellK) (hmin : IsMinOn (ellJ w1 w2 w3 t δ) ellK Z) :
    0 ≤ ellJ_deriv w1 w2 w3 t δ Z := by
  by_cases hA : Z.1.1 ^ 2 + Z.1.2.1 ^ 2 + Z.1.2.2 ^ 2 ≤
      1 + 2 * Z.1.1 * Z.1.2.1 * Z.1.2.2 * Real.sin (3 * δ)
  · exact ellJ_deriv_nonneg_branchA hw1 hw2 hw3 hδ0 hδ1 ht1 ht_ub hZ hmin hA
  · push Not at hA
    have hr1_nn : 0 ≤ Z.1.1 := hZ.1.1.1.1
    have hr1_le : Z.1.1 ≤ 1 := hZ.1.1.1.2
    have hr2_nn : 0 ≤ Z.1.2.1 := hZ.1.1.2.1.1
    have hr2_le : Z.1.2.1 ≤ 1 := hZ.1.1.2.1.2
    have hr3_nn : 0 ≤ Z.1.2.2 := hZ.1.1.2.2.1
    have hr3_le : Z.1.2.2 ≤ 1 := hZ.1.1.2.2.2
    have hdet := hZ.2
    unfold ellDet at hdet
    have hr1 : 0 < Z.1.1 := by
      rcases eq_or_lt_of_le hr1_nn with h | h
      · rw [← h] at hA hdet; linarith
      · exact h
    have hr2 : 0 < Z.1.2.1 := by
      rcases eq_or_lt_of_le hr2_nn with h | h
      · rw [← h] at hA hdet; linarith
      · exact h
    have hr3 : 0 < Z.1.2.2 := by
      rcases eq_or_lt_of_le hr3_nn with h | h
      · rw [← h] at hA hdet; linarith
      · exact h
    have h2r : 0 < 2 * Z.1.1 * Z.1.2.1 * Z.1.2.2 := by positivity
    have hC_lo : Real.sin (3 * δ) < sphC Z.1.1 Z.1.2.1 Z.1.2.2 := by
      unfold sphC; rw [lt_div_iff₀ h2r]; linarith
    have hC_le1 : sphC Z.1.1 Z.1.2.1 Z.1.2.2 ≤ 1 := by
      unfold sphC; rw [div_le_one h2r]
      have hcos_le : Real.cos (Z.2.1 + Z.2.2.1 + Z.2.2.2) ≤ 1 := Real.cos_le_one _
      nlinarith only [hdet, h2r, hcos_le]
    rcases eq_or_lt_of_le hC_le1 with hC1 | hC_lt1
    · exact ellJ_deriv_nonneg_branchB hw1 hw2 hw3 hδ0 hδ1 ht1 ht_ub hZ hmin hr1 hr2 hr3 hC1
    · have h1mC : 0 < 1 - Z.1.1 ^ 2 - Z.1.2.1 ^ 2 - Z.1.2.2 ^ 2 + 2 * Z.1.1 * Z.1.2.1 * Z.1.2.2 := by
        unfold sphC at hC_lt1; rw [div_lt_one h2r] at hC_lt1; linarith
      have hr1' : Z.1.1 < 1 := by
        rcases eq_or_lt_of_le hr1_le with h | h
        · exfalso; rw [h] at h1mC; nlinarith [sq_nonneg (Z.1.2.1 - Z.1.2.2)]
        · exact h
      have hr2' : Z.1.2.1 < 1 := by
        rcases eq_or_lt_of_le hr2_le with h | h
        · exfalso; rw [h] at h1mC; nlinarith [sq_nonneg (Z.1.1 - Z.1.2.2)]
        · exact h
      have hr3' : Z.1.2.2 < 1 := by
        rcases eq_or_lt_of_le hr3_le with h | h
        · exfalso; rw [h] at h1mC; nlinarith [sq_nonneg (Z.1.1 - Z.1.2.1)]
        · exact h
      exact ellJ_deriv_nonneg_branchC hw1 hw2 hw3 hδ0 hδ1 ht1 ht_ub hZ hmin
        hr1 hr1' hr2 hr2' hr3 hr3' hC_lo hC_lt1

/-! ## 7. Compact Backward-Difference Monotonicity (`P06-L6`) -/

lemma exists_min_ellJ (w1 w2 w3 t δ : ℝ) :
    ∃ Z ∈ ellK, IsMinOn (ellJ w1 w2 w3 t δ) ellK Z :=
  ellK_isCompact.exists_isMinOn ellK_nonempty (ellJ_continuous w1 w2 w3 t δ).continuousOn

/-- Envelope minimum `W(w; t, δ) = min_{Z ∈ ellK} J(Z; w, t, δ)`. -/
noncomputable def ellW (w1 w2 w3 t δ : ℝ) : ℝ :=
  ellJ w1 w2 w3 t δ (Classical.choose (exists_min_ellJ w1 w2 w3 t δ))

lemma ellW_le {w1 w2 w3 t δ : ℝ} {Z : EllPoint} (hZ : Z ∈ ellK) :
    ellW w1 w2 w3 t δ ≤ ellJ w1 w2 w3 t δ Z :=
  (Classical.choose_spec (exists_min_ellJ w1 w2 w3 t δ)).2 hZ

lemma ellW_achieved (w1 w2 w3 t δ : ℝ) :
    ∃ Z ∈ ellK, ellJ w1 w2 w3 t δ Z = ellW w1 w2 w3 t δ ∧ IsMinOn (ellJ w1 w2 w3 t δ) ellK Z :=
  ⟨Classical.choose (exists_min_ellJ w1 w2 w3 t δ),
   (Classical.choose_spec (exists_min_ellJ w1 w2 w3 t δ)).1,
   rfl,
   (Classical.choose_spec (exists_min_ellJ w1 w2 w3 t δ)).2⟩

lemma abs_ellJ_sub_le {w1 w2 w3 t δ δ0 : ℝ} (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    {Z : EllPoint} (hZ : Z ∈ ellK) :
    |ellJ w1 w2 w3 t δ Z - ellJ w1 w2 w3 t δ0 Z| ≤
      (w1 + w2 + w3) * (|K_val t δ - K_val t δ0| + |K_val t δ0| * (2 * |δ - δ0|)) := by
  have hterm : ∀ (w r φ : ℝ), 0 < w → r ∈ Set.Icc (0 : ℝ) 1 →
      |w * r ^ 2 * (-t + K_val t δ * (Real.cos (φ + δ)) ^ 2) -
       w * r ^ 2 * (-t + K_val t δ0 * (Real.cos (φ + δ0)) ^ 2)| ≤
        w * (|K_val t δ - K_val t δ0| + |K_val t δ0| * (2 * |δ - δ0|)) := by
    intro w r φ hw hr
    have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    have hsplit :
        w * r ^ 2 * (-t + K_val t δ * (Real.cos (φ + δ)) ^ 2) -
        w * r ^ 2 * (-t + K_val t δ0 * (Real.cos (φ + δ0)) ^ 2) =
        w * r ^ 2 * ((K_val t δ - K_val t δ0) * (Real.cos (φ + δ)) ^ 2 +
          K_val t δ0 * ((Real.cos (φ + δ) - Real.cos (φ + δ0)) *
            (Real.cos (φ + δ) + Real.cos (φ + δ0)))) := by ring
    rw [hsplit, abs_mul, abs_of_nonneg (show 0 ≤ w * r ^ 2 by positivity)]
    have hcos_sq_le : |(Real.cos (φ + δ)) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [Real.cos_le_one (φ + δ), Real.neg_one_le_cos (φ + δ)]
    have hcos_diff : |Real.cos (φ + δ) - Real.cos (φ + δ0)| ≤ |δ - δ0| := by
      have hlip : ∀ a b : ℝ, |Real.cos a - Real.cos b| ≤ |a - b| := by
        intro a b
        rcases lt_trichotomy a b with hab | rfl | hba
        · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.cos (fun x => -Real.sin x) hab
            Real.continuous_cos.continuousOn (fun x _ => Real.hasDerivAt_cos x)
          have hsub : Real.cos b - Real.cos a = -Real.sin c * (b - a) := by
            have hpos : 0 < b - a := by linarith
            exact ((eq_div_iff hpos.ne').mp hc).symm
          have habs : |Real.cos a - Real.cos b| = |Real.sin c| * |a - b| := by
            rw [abs_sub_comm, hsub, abs_mul, abs_neg, abs_sub_comm]
          rw [habs]
          have := Real.abs_sin_le_one c
          nlinarith [abs_nonneg (a - b)]
        · simp
        · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.cos (fun x => -Real.sin x) hba
            Real.continuous_cos.continuousOn (fun x _ => Real.hasDerivAt_cos x)
          have hsub : Real.cos a - Real.cos b = -Real.sin c * (a - b) := by
            have hpos : 0 < a - b := by linarith
            exact ((eq_div_iff hpos.ne').mp hc).symm
          have habs : |Real.cos a - Real.cos b| = |Real.sin c| * |a - b| := by
            rw [hsub, abs_mul, abs_neg]
          rw [habs]
          have := Real.abs_sin_le_one c
          nlinarith [abs_nonneg (a - b)]
      simpa [add_sub_add_left_eq_sub] using hlip (φ + δ) (φ + δ0)
    have hcos_sum : |Real.cos (φ + δ) + Real.cos (φ + δ0)| ≤ 2 := by
      calc |Real.cos (φ + δ) + Real.cos (φ + δ0)|
          ≤ |Real.cos (φ + δ)| + |Real.cos (φ + δ0)| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        _ = 2 := by norm_num
    have hinner :
        |(K_val t δ - K_val t δ0) * (Real.cos (φ + δ)) ^ 2 +
          K_val t δ0 * ((Real.cos (φ + δ) - Real.cos (φ + δ0)) *
            (Real.cos (φ + δ) + Real.cos (φ + δ0)))| ≤
        |K_val t δ - K_val t δ0| + |K_val t δ0| * (2 * |δ - δ0|) := by
      calc _ ≤ |(K_val t δ - K_val t δ0) * (Real.cos (φ + δ)) ^ 2| +
              |K_val t δ0 * ((Real.cos (φ + δ) - Real.cos (φ + δ0)) *
                (Real.cos (φ + δ) + Real.cos (φ + δ0)))| := abs_add_le _ _
        _ = |K_val t δ - K_val t δ0| * |(Real.cos (φ + δ)) ^ 2| +
              |K_val t δ0| * (|Real.cos (φ + δ) - Real.cos (φ + δ0)| *
                |Real.cos (φ + δ) + Real.cos (φ + δ0)|) := by rw [abs_mul, abs_mul, abs_mul]
        _ ≤ |K_val t δ - K_val t δ0| * 1 + |K_val t δ0| * (|δ - δ0| * 2) := by
              gcongr
        _ = |K_val t δ - K_val t δ0| + |K_val t δ0| * (2 * |δ - δ0|) := by ring
    have hM_nn : 0 ≤ |K_val t δ - K_val t δ0| + |K_val t δ0| * (2 * |δ - δ0|) := by positivity
    calc w * r ^ 2 * _ ≤ w * r ^ 2 * (|K_val t δ - K_val t δ0| + |K_val t δ0| * (2 * |δ - δ0|)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ ≤ w * 1 * (|K_val t δ - K_val t δ0| + |K_val t δ0| * (2 * |δ - δ0|)) := by
          gcongr
      _ = w * (|K_val t δ - K_val t δ0| + |K_val t δ0| * (2 * |δ - δ0|)) := by ring
  have h1 := hterm w1 Z.1.1 Z.2.1 hw1 hZ.1.1.1
  have h2 := hterm w2 Z.1.2.1 Z.2.2.1 hw2 hZ.1.1.2.1
  have h3 := hterm w3 Z.1.2.2 Z.2.2.2 hw3 hZ.1.1.2.2
  unfold ellJ
  have hre :
      (w1 * Z.1.1 ^ 2 * (-t + K_val t δ * Real.cos (Z.2.1 + δ) ^ 2) +
       w2 * Z.1.2.1 ^ 2 * (-t + K_val t δ * Real.cos (Z.2.2.1 + δ) ^ 2) +
       w3 * Z.1.2.2 ^ 2 * (-t + K_val t δ * Real.cos (Z.2.2.2 + δ) ^ 2)) -
      (w1 * Z.1.1 ^ 2 * (-t + K_val t δ0 * Real.cos (Z.2.1 + δ0) ^ 2) +
       w2 * Z.1.2.1 ^ 2 * (-t + K_val t δ0 * Real.cos (Z.2.2.1 + δ0) ^ 2) +
       w3 * Z.1.2.2 ^ 2 * (-t + K_val t δ0 * Real.cos (Z.2.2.2 + δ0) ^ 2)) =
      (w1 * Z.1.1 ^ 2 * (-t + K_val t δ * Real.cos (Z.2.1 + δ) ^ 2) -
       w1 * Z.1.1 ^ 2 * (-t + K_val t δ0 * Real.cos (Z.2.1 + δ0) ^ 2)) +
      (w2 * Z.1.2.1 ^ 2 * (-t + K_val t δ * Real.cos (Z.2.2.1 + δ) ^ 2) -
       w2 * Z.1.2.1 ^ 2 * (-t + K_val t δ0 * Real.cos (Z.2.2.1 + δ0) ^ 2)) +
      (w3 * Z.1.2.2 ^ 2 * (-t + K_val t δ * Real.cos (Z.2.2.2 + δ) ^ 2) -
       w3 * Z.1.2.2 ^ 2 * (-t + K_val t δ0 * Real.cos (Z.2.2.2 + δ0) ^ 2)) := by ring
  rw [hre]
  have htri := abs_add_le
    ((w1 * Z.1.1 ^ 2 * (-t + K_val t δ * Real.cos (Z.2.1 + δ) ^ 2) -
      w1 * Z.1.1 ^ 2 * (-t + K_val t δ0 * Real.cos (Z.2.1 + δ0) ^ 2)) +
     (w2 * Z.1.2.1 ^ 2 * (-t + K_val t δ * Real.cos (Z.2.2.1 + δ) ^ 2) -
      w2 * Z.1.2.1 ^ 2 * (-t + K_val t δ0 * Real.cos (Z.2.2.1 + δ0) ^ 2)))
    (w3 * Z.1.2.2 ^ 2 * (-t + K_val t δ * Real.cos (Z.2.2.2 + δ) ^ 2) -
     w3 * Z.1.2.2 ^ 2 * (-t + K_val t δ0 * Real.cos (Z.2.2.2 + δ0) ^ 2))
  have htri2 := abs_add_le
    (w1 * Z.1.1 ^ 2 * (-t + K_val t δ * Real.cos (Z.2.1 + δ) ^ 2) -
     w1 * Z.1.1 ^ 2 * (-t + K_val t δ0 * Real.cos (Z.2.1 + δ0) ^ 2))
    (w2 * Z.1.2.1 ^ 2 * (-t + K_val t δ * Real.cos (Z.2.2.1 + δ) ^ 2) -
     w2 * Z.1.2.1 ^ 2 * (-t + K_val t δ0 * Real.cos (Z.2.2.1 + δ0) ^ 2))
  linarith

lemma t_lt_four_cos_sq_of_le {t δ δ1 : ℝ}
    (h0 : 0 ≤ δ) (hle : δ ≤ δ1) (h1 : δ1 < Real.pi / 6)
    (ht_ub : t < 4 * (Real.cos (alphaC δ1)) ^ 2) :
    t < 4 * (Real.cos (alphaC δ)) ^ 2 := by
  have hcos_pos : 0 < Real.cos (alphaC δ1) := (alphaC_trig_pos (by linarith) h1).2.1
  have hcos_le : Real.cos (alphaC δ1) ≤ Real.cos (alphaC δ) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by unfold alphaC; linarith [Real.pi_pos], by unfold alphaC; linarith [Real.pi_pos]⟩
      ⟨by unfold alphaC; linarith [Real.pi_pos], by unfold alphaC; linarith [Real.pi_pos]⟩
      (by unfold alphaC; linarith)
  nlinarith only [ht_ub, hcos_pos, hcos_le]

lemma ellW_continuousOn {w1 w2 w3 t δ1 : ℝ}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (hδ1_1 : δ1 < Real.pi / 6)
    (ht_ub : t < 4 * (Real.cos (alphaC δ1)) ^ 2) :
    ContinuousOn (ellW w1 w2 w3 t) (Set.Icc 0 δ1) := by
  intro δ0 hδ0
  have ht_ub0 : t < 4 * (Real.cos (alphaC δ0)) ^ 2 :=
    t_lt_four_cos_sq_of_le hδ0.1 hδ0.2 hδ1_1 ht_ub
  have hK_cont : ContinuousAt (K_val t) δ0 :=
    (hasDerivAt_K_val hδ0.1 (lt_of_le_of_lt hδ0.2 hδ1_1) ht_ub0).continuousAt
  have hW_dist : ∀ δ : ℝ,
      |ellW w1 w2 w3 t δ - ellW w1 w2 w3 t δ0| ≤
        (w1 + w2 + w3) * (|K_val t δ - K_val t δ0| + |K_val t δ0| * (2 * |δ - δ0|)) := by
    intro δ
    obtain ⟨Z0, hZ0, hZ0_eq, _⟩ := ellW_achieved w1 w2 w3 t δ0
    obtain ⟨Z1, hZ1, hZ1_eq, _⟩ := ellW_achieved w1 w2 w3 t δ
    have h1 : ellW w1 w2 w3 t δ - ellW w1 w2 w3 t δ0 ≤
        (w1 + w2 + w3) * (|K_val t δ - K_val t δ0| + |K_val t δ0| * (2 * |δ - δ0|)) := by
      have ha : ellW w1 w2 w3 t δ ≤ ellJ w1 w2 w3 t δ Z0 := ellW_le hZ0
      have hb := (abs_le.mp (abs_ellJ_sub_le hw1 hw2 hw3 hZ0 (t := t) (δ := δ) (δ0 := δ0))).2
      linarith
    have h2 : -(ellW w1 w2 w3 t δ - ellW w1 w2 w3 t δ0) ≤
        (w1 + w2 + w3) * (|K_val t δ - K_val t δ0| + |K_val t δ0| * (2 * |δ - δ0|)) := by
      have ha : ellW w1 w2 w3 t δ0 ≤ ellJ w1 w2 w3 t δ0 Z1 := ellW_le hZ1
      have hb := (abs_le.mp (abs_ellJ_sub_le hw1 hw2 hw3 hZ1 (t := t) (δ := δ) (δ0 := δ0))).1
      linarith
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hbound_cont : Filter.Tendsto
      (fun δ => (w1 + w2 + w3) * (|K_val t δ - K_val t δ0| + |K_val t δ0| * (2 * |δ - δ0|)))
      (nhds δ0) (nhds 0) := by
    have h1 : ContinuousAt (fun δ => |K_val t δ - K_val t δ0|) δ0 :=
      (hK_cont.sub (continuousAt_const (y := K_val t δ0))).abs
    have h2 : ContinuousAt (fun δ => |K_val t δ0| * (2 * |δ - δ0|)) δ0 :=
      continuousAt_const.mul (continuousAt_const.mul (continuousAt_id.sub continuousAt_const).abs)
    have h3 : ContinuousAt
        (fun δ => (w1 + w2 + w3) * (|K_val t δ - K_val t δ0| + |K_val t δ0| * (2 * |δ - δ0|))) δ0 :=
      (continuousAt_const (y := w1 + w2 + w3)).mul (h1.add h2)
    have htend := h3.tendsto
    rw [show (w1 + w2 + w3) * (|K_val t δ0 - K_val t δ0| + |K_val t δ0| * (2 * |δ0 - δ0|)) = 0 by simp] at htend
    exact htend
  have hcontAt : ContinuousAt (ellW w1 w2 w3 t) δ0 := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendsto_nhds] at hbound_cont
    filter_upwards [hbound_cont ε hε] with δ hδ
    rw [Real.dist_eq] at hδ ⊢
    have hnn : 0 ≤ (w1 + w2 + w3) * (|K_val t δ - K_val t δ0| + |K_val t δ0| * (2 * |δ - δ0|)) := by
      positivity
    rw [sub_zero, abs_of_nonneg hnn] at hδ
    exact lt_of_le_of_lt (hW_dist δ) hδ
  exact hcontAt.continuousWithinAt

/-- **Envelope Monotonicity (`P06-L6` Core)**: via 8-line backward-difference global minimizer
argument (zero Danskin library, zero Dini derivatives), `W(w; t, 0) ≤ W(w; t, δ₁)`. -/
theorem ellW_mono_zero {w1 w2 w3 t δ1 : ℝ}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (hδ1_0 : 0 ≤ δ1) (hδ1_1 : δ1 < Real.pi / 6)
    (ht1 : 1 < t) (ht_ub : t < 4 * (Real.cos (alphaC δ1)) ^ 2) :
    ellW w1 w2 w3 t 0 ≤ ellW w1 w2 w3 t δ1 := by
  rcases eq_or_lt_of_le hδ1_0 with rfl | hδ1_pos
  · exact le_rfl
  by_contra hlt
  push Not at hlt
  set ε := (ellW w1 w2 w3 t 0 - ellW w1 w2 w3 t δ1) / (2 * δ1)
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  let f := fun δ => ellW w1 w2 w3 t δ + ε * δ
  have hf_cont : ContinuousOn f (Set.Icc 0 δ1) :=
    (ellW_continuousOn hw1 hw2 hw3 hδ1_1 ht_ub).add
      (continuousOn_const.mul continuousOn_id)
  obtain ⟨δstar, hδstar_mem, hδstar_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hδ1_0⟩ hf_cont
  have hf_lt : f δstar < f 0 := by
    have h1 : f δstar ≤ f δ1 := hδstar_min ⟨hδ1_0, le_rfl⟩
    have h2 : f δ1 = (ellW w1 w2 w3 t 0 + ellW w1 w2 w3 t δ1) / 2 := by
      dsimp only [f, ε]; field_simp [hδ1_pos.ne']; ring
    have h3 : f 0 = ellW w1 w2 w3 t 0 := by dsimp only [f]; ring
    linarith
  have hδstar_pos : 0 < δstar := by
    rcases eq_or_lt_of_le hδstar_mem.1 with h | h
    · rw [← h] at hf_lt; linarith
    · exact h
  have hδstar_lt : δstar < Real.pi / 6 := lt_of_le_of_lt hδstar_mem.2 hδ1_1
  have ht_ub_star : t < 4 * (Real.cos (alphaC δstar)) ^ 2 :=
    t_lt_four_cos_sq_of_le hδstar_mem.1 hδstar_mem.2 hδ1_1 ht_ub
  obtain ⟨Zstar, hZstar_mem, hZstar_eq, hZstar_min⟩ := ellW_achieved w1 w2 w3 t δstar
  have hderiv_ge : 0 ≤ ellJ_deriv w1 w2 w3 t δstar Zstar :=
    ellJ_deriv_nonneg_of_isMinOn hw1 hw2 hw3 hδstar_pos hδstar_lt ht1 ht_ub_star hZstar_mem hZstar_min
  have hslope_le : ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Iio 0),
      u⁻¹ * (ellJ w1 w2 w3 t (δstar + u) Zstar - ellJ w1 w2 w3 t δstar Zstar) ≤ -ε := by
    have hIoo : Set.Ioo (-δstar) 0 ∈ nhdsWithin (0 : ℝ) (Set.Iio 0) :=
      Filter.mem_of_superset
        (inter_mem_nhdsWithin (Set.Iio (0 : ℝ)) (Ioi_mem_nhds (neg_lt_zero.mpr hδstar_pos)))
        (fun u hu => ⟨hu.2, hu.1⟩)
    filter_upwards [hIoo] with u hu
    have hmem : δstar + u ∈ Set.Icc 0 δ1 := ⟨by linarith [hu.1], by linarith [hu.2, hδstar_mem.2]⟩
    have hf_le : f δstar ≤ f (δstar + u) := hδstar_min hmem
    have hW_le : ellW w1 w2 w3 t (δstar + u) ≤ ellJ w1 w2 w3 t (δstar + u) Zstar :=
      ellW_le hZstar_mem
    have hdiff_ge : -ε * u ≤ ellJ w1 w2 w3 t (δstar + u) Zstar - ellJ w1 w2 w3 t δstar Zstar := by
      dsimp only [f] at hf_le; linarith
    have hu_inv_neg : u⁻¹ < 0 := inv_lt_zero.mpr hu.2
    have hmul := mul_le_mul_of_nonpos_left hdiff_ge hu_inv_neg.le
    have hcancel : u⁻¹ * (-ε * u) = -ε := by field_simp [hu.2.ne]
    linarith
  have htend :=
    (hasDerivAt_ellJ (w1 := w1) (w2 := w2) (w3 := w3) hδstar_pos.le hδstar_lt ht_ub_star Zstar).tendsto_slope_zero_left
  simp only [smul_eq_mul] at htend
  have hderiv_le : ellJ_deriv w1 w2 w3 t δstar Zstar ≤ -ε :=
    le_of_tendsto htend hslope_le
  linarith

/-- **Main Theorem `P06-L6` (`elliptope_min_mono_delta`)**:
for any positive weights `w₁, w₂, w₃ > 0`, `δ₁ ∈ [0, π/6)`, and `t ∈ (1, 4 cos²(δ₁ + π/6))`,
every point `Z ∈ ellK` satisfies `∃ Z₀ ∈ ellK, J(Z₀; w, t, 0) ≤ J(Z; w, t, δ₁)`. -/
theorem elliptope_min_mono_delta {w1 w2 w3 t δ1 : ℝ}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (hδ1_0 : 0 ≤ δ1) (hδ1_1 : δ1 < Real.pi / 6)
    (ht1 : 1 < t) (ht_ub : t < 4 * (Real.cos (alphaC δ1)) ^ 2) :
    ∀ Z ∈ ellK, ∃ Z0 ∈ ellK, ellJ w1 w2 w3 t 0 Z0 ≤ ellJ w1 w2 w3 t δ1 Z := by
  intro Z hZ
  obtain ⟨Z0, hZ0, hZ0_eq, _⟩ := ellW_achieved w1 w2 w3 t 0
  refine ⟨Z0, hZ0, ?_⟩
  have hmono := ellW_mono_zero hw1 hw2 hw3 hδ1_0 hδ1_1 ht1 ht_ub
  have hle := ellW_le (w1 := w1) (w2 := w2) (w3 := w3) (t := t) (δ := δ1) hZ
  linarith

end A4Proof.P06c

namespace A4Proof

/-- Top-level export of `P06-L5` (`A4Proof.P06c.spherical_cotangent_sum`). -/
abbrev spherical_cotangent_sum := @P06c.spherical_cotangent_sum

/-- Top-level export of `P06-L6` (`A4Proof.P06c.elliptope_min_mono_delta`). -/
abbrev elliptope_min_mono_delta := @P06c.elliptope_min_mono_delta

end A4Proof
