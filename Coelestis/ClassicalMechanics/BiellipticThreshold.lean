import PhyslibAlpha.ClassicalMechanics.OrbitalMechanics.Hohmann.Optimality.Bielliptic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# When a three-impulse transfer beats the Hohmann transfer (CM-19)

Theory. Coplanar transfer between circular orbits of radii `1` and `R > 1` (normalized units).
Physlib proves two-impulse optimality of the Hohmann transfer and one numerical example
(`R = 16`, apoapsis `64`) of a cheaper three-impulse bielliptic transfer.

Main results, with `R = x²`, `x > 1`.
* `bielliptic_cost_closed`, `hohmann_cost_closed`: the absolute values open with fixed signs.
* `biparabolic_beats_hohmann_iff`: the infinite-apoapsis limit of the bielliptic cost is below
  the Hohmann cost exactly when `x³ - (1 + 2√2) x² + x + 1 > 0`.
* `exists_bielliptic_beats_hohmann`: under this inequality some bielliptic transfer with finite
  apoapsis is strictly cheaper. The root of the cubic gives `R* ≈ 11.9388`.

Proof sketch. The cost difference in the limit is
`√2 ((x² - 1) - (x - √2 + 1) √(1 + x²)) / (x √(1 + x²))`; squaring gives
`2 (√2 - 1)` times the cubic. The bielliptic cost is continuous in the reciprocal apoapsis at `0`.

Not covered: the converse for finite apoapsis (proved on paper in the hand-off notes),
apoapsis below the target radius, noncoplanar orbits, finite thrust.

Catalogue id: CM-19. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open _root_.ClassicalMechanics.HohmannOptimality
open _root_.ClassicalMechanics.HohmannOptimality.Bielliptic

/-- Infinite-apoapsis limit of the bielliptic cost in normalized units. -/
noncomputable def biparabolicCost (R : ℝ) : ℝ :=
  Real.sqrt 2 - 1 + Real.sqrt (2 / R) - 1 / Real.sqrt R

/-- The bielliptic cost with its absolute values opened. -/
theorem bielliptic_cost_closed (P : Parameters) :
    cost P = (1 - 1 / P.B) * Real.sqrt (2 * P.B / (1 + P.B)) - 1 +
      (1 + P.R / P.B) * Real.sqrt (2 * P.B / (P.R * (P.R + P.B))) - 1 / Real.sqrt P.R := by
  have hR1 := P.one_lt_R
  have hRB := P.R_lt_B
  have hR : 0 < P.R := by linarith
  have hB : 0 < P.B := by linarith
  have hRadD : 0 ≤ 2 * P.B / (1 + P.B) := by positivity
  have hRadA : 0 ≤ 2 * P.B / (P.R * (P.R + P.B)) := by positivity
  have hSqD : departureSpeed P ^ 2 = 2 * P.B / (1 + P.B) := Real.sq_sqrt hRadD
  have hSqA : arrivalSpeed P ^ 2 = 2 * P.B / (P.R * (P.R + P.B)) := Real.sq_sqrt hRadA
  have hD0 : 0 ≤ departureSpeed P := Real.sqrt_nonneg _
  have hA0 : 0 ≤ arrivalSpeed P := Real.sqrt_nonneg _
  have h1 : 1 ≤ departureSpeed P := by
    apply le_of_sq_le_sq _ hD0
    rw [hSqD, one_pow, le_div_iff₀ (by linarith)]
    linarith
  have h2 : departureSpeed P ≤ P.R * arrivalSpeed P := by
    apply le_of_sq_le_sq _ (mul_nonneg hR.le hA0)
    rw [mul_pow, hSqD, hSqA]
    have hForm : P.R ^ 2 * (2 * P.B / (P.R * (P.R + P.B))) = 2 * P.B * P.R / (P.R + P.B) := by
      field_simp
    rw [hForm, div_le_div_iff₀ (by linarith) (by linarith)]
    have hProduct : 0 ≤ 2 * P.B * P.B * (P.R - 1) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h3 : 1 / Real.sqrt P.R ≤ arrivalSpeed P := by
    apply le_of_sq_le_sq _ hA0
    rw [div_pow, one_pow, Real.sq_sqrt hR.le, hSqA,
      div_le_div_iff₀ hR (mul_pos hR (by linarith))]
    have hProduct : 0 ≤ P.R * (P.B - P.R) := mul_nonneg hR.le (by linarith)
    nlinarith
  have hMiddle : 0 ≤ secondApoSpeed P - firstApoSpeed P := by
    unfold secondApoSpeed firstApoSpeed
    rw [← sub_div]
    exact div_nonneg (sub_nonneg.mpr h2) hB.le
  unfold cost
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg hMiddle, abs_of_nonneg (sub_nonneg.mpr h3)]
  unfold secondApoSpeed firstApoSpeed
  change departureSpeed P - 1 + (P.R * arrivalSpeed P / P.B - departureSpeed P / P.B) +
      (arrivalSpeed P - 1 / Real.sqrt P.R) =
    (1 - 1 / P.B) * departureSpeed P - 1 + (1 + P.R / P.B) * arrivalSpeed P -
      1 / Real.sqrt P.R
  ring

/-- The Hohmann cost with its absolute values opened. -/
theorem hohmann_cost_closed {R : ℝ} (hR1 : 1 < R) :
    hohmannCost R = (1 - 1 / R) * Real.sqrt (2 * R / (1 + R)) - 1 + 1 / Real.sqrt R := by
  have hR : 0 < R := by linarith
  have hSq : hohmannPeri R ^ 2 = 2 * R / (1 + R) := Real.sq_sqrt (by positivity)
  have h0 : 0 ≤ hohmannPeri R := Real.sqrt_nonneg _
  have h1 : 1 ≤ hohmannPeri R := by
    apply le_of_sq_le_sq _ h0
    rw [hSq, one_pow, le_div_iff₀ (by linarith)]
    linarith
  have h2 : hohmannPeri R / R ≤ 1 / Real.sqrt R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt hR.le, hSq]
    have hForm : 2 * R / (1 + R) / R ^ 2 = 2 / (R * (1 + R)) := by
      field_simp
    rw [hForm, div_le_div_iff₀ (mul_pos hR (by linarith)) hR]
    nlinarith
  unfold hohmannCost
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr h2)]
  change hohmannPeri R - 1 + (1 / Real.sqrt R - hohmannPeri R / R) =
    (1 - 1 / R) * hohmannPeri R - 1 + 1 / Real.sqrt R
  ring

/-- **Biparabolic threshold.** -/
theorem biparabolic_beats_hohmann_iff {x : ℝ} (hx : 1 < x) :
    biparabolicCost (x ^ 2) < hohmannCost (x ^ 2) ↔
      0 < x ^ 3 - (1 + 2 * Real.sqrt 2) * x ^ 2 + x + 1 := by
  have hx0 : 0 < x := by linarith
  have hx2 : 1 < x ^ 2 := by nlinarith
  have hr : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hrPos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrLow : 1 < Real.sqrt 2 := by nlinarith
  have hrHigh : Real.sqrt 2 < 2 := by nlinarith
  have hRad : 0 < 1 + x ^ 2 := by positivity
  have ht : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hRad.le
  have htPos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hRad
  have hPeri : Real.sqrt (2 * x ^ 2 / (1 + x ^ 2)) =
      Real.sqrt 2 * x / Real.sqrt (1 + x ^ 2) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hx0.le]
  have hEscape : Real.sqrt (2 / x ^ 2) = Real.sqrt 2 / x := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hx0.le]
  rw [hohmann_cost_closed hx2, hPeri]
  unfold biparabolicCost
  rw [hEscape, Real.sqrt_sq hx0.le]
  set r := Real.sqrt 2
  set t := Real.sqrt (1 + x ^ 2)
  have hFirst : (1 - 1 / x ^ 2) * (r * x / t) = r * (x ^ 2 - 1) / (x * t) := by
    field_simp
  have hSecond : r / (x * t) * ((x ^ 2 - 1) - (x - (r - 1)) * t) =
      r * (x ^ 2 - 1) / (x * t) - r + (r * r - r) / x := by
    field_simp <;> ring
  have hDiff : (1 - 1 / x ^ 2) * (r * x / t) - 1 + 1 / x - (r - 1 + r / x - 1 / x) =
      r / (x * t) * ((x ^ 2 - 1) - (x - (r - 1)) * t) := by
    rw [hFirst, hSecond, hr]
    ring
  have hFactor : 0 < r / (x * t) := div_pos hrPos (mul_pos hx0 htPos)
  have hBase : 0 ≤ (x - (r - 1)) * t := mul_nonneg (by linarith) htPos.le
  have hTop : 0 ≤ x ^ 2 - 1 := by linarith
  have hSquares : (x ^ 2 - 1) ^ 2 - ((x - (r - 1)) * t) ^ 2 =
      2 * (r - 1) * (x ^ 3 - (1 + 2 * r) * x ^ 2 + x + 1) := by
    rw [mul_pow, ht]
    linear_combination (3 * x ^ 2 - 1) * hr
  rw [← sub_pos, hDiff, mul_pos_iff_of_pos_left hFactor, sub_pos, ← sq_lt_sq₀ hBase hTop,
    ← sub_pos, hSquares, mul_pos_iff_of_pos_left (by linarith)]

/-- **Finite apoapsis suffices.** Above the threshold some bielliptic transfer with finite
apoapsis is strictly cheaper than the Hohmann transfer. -/
theorem exists_bielliptic_beats_hohmann {x : ℝ} (hx : 1 < x)
    (hCubic : 0 < x ^ 3 - (1 + 2 * Real.sqrt 2) * x ^ 2 + x + 1) :
    ∃ P : Parameters, P.R = x ^ 2 ∧ cost P < hohmannCost (x ^ 2) := by
  have hx2 : 1 < x ^ 2 := by nlinarith
  have hLimit := (biparabolic_beats_hohmann_iff hx).mpr hCubic
  set R := x ^ 2
  have hR : 0 < R := by linarith
  let c : ℝ → ℝ := fun u => (1 - u) * Real.sqrt (2 / (1 + u)) - 1 +
    (1 + R * u) * Real.sqrt (2 / (R * (1 + R * u))) - 1 / Real.sqrt R
  have hc0 : c 0 = biparabolicCost R := by
    simp only [c, biparabolicCost, mul_zero, add_zero, sub_zero, one_mul, mul_one, div_one]
    ring
  have hcCont : ContinuousAt c 0 := by
    have hDen1 : (1 : ℝ) + 0 ≠ 0 := by norm_num
    have hDen2 : R * (1 + R * 0) ≠ 0 := by
      rw [mul_zero, add_zero, mul_one]
      exact hR.ne'
    have hRad1 : ContinuousAt (fun u : ℝ => 2 / (1 + u)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) hDen1
    have hRad2 : ContinuousAt (fun u : ℝ => 2 / (R * (1 + R * u))) 0 :=
      continuousAt_const.div (continuousAt_const.mul
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id))) hDen2
    have hSqrt1 : ContinuousAt (fun u : ℝ => Real.sqrt (2 / (1 + u))) 0 := hRad1.sqrt
    have hSqrt2 : ContinuousAt (fun u : ℝ => Real.sqrt (2 / (R * (1 + R * u)))) 0 := hRad2.sqrt
    exact ((((continuousAt_const.sub continuousAt_id).mul hSqrt1).sub continuousAt_const).add
      ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul hSqrt2)).sub
        continuousAt_const
  have hGap : 0 < hohmannCost R - c 0 := by
    rw [hc0]
    linarith
  obtain ⟨η, hη, hNear⟩ := Metric.continuousAt_iff.mp hcCont _ hGap
  obtain ⟨u, hu, huη, huR⟩ : ∃ u : ℝ, 0 < u ∧ u < η ∧ u < 1 / R := by
    have hInv : 0 < 1 / R := by positivity
    refine ⟨min η (1 / R) / 2, half_pos (lt_min hη hInv), ?_, ?_⟩
    · have := min_le_left η (1 / R)
      linarith
    · have := min_le_right η (1 / R)
      linarith
  have hBound : R < 1 / u := by
    rw [lt_div_iff₀ hu]
    rw [lt_div_iff₀ hR] at huR
    linarith
  refine ⟨⟨R, 1 / u, hx2, hBound⟩, rfl, ?_⟩
  have hCost : cost ⟨R, 1 / u, hx2, hBound⟩ = c u := by
    rw [bielliptic_cost_closed]
    dsimp only [c]
    have e1 : 2 * (1 / u) / (1 + 1 / u) = 2 / (1 + u) := by
      field_simp <;> ring
    have e2 : 2 * (1 / u) / (R * (R + 1 / u)) = 2 / (R * (1 + R * u)) := by
      field_simp <;> ring
    have e3 : 1 / (1 / u) = u := one_div_one_div u
    have e4 : R / (1 / u) = R * u := by
      field_simp
    rw [e1, e2, e3, e4]
  rw [hCost]
  have hDist := hNear (x := u) (by rw [Real.dist_eq, sub_zero, abs_of_pos hu]; exact huη)
  rw [Real.dist_eq] at hDist
  have := (abs_lt.mp hDist).2
  linarith

end Coelestis.ClassicalMechanics
