import Mathlib

/-!
# MR-21 · Endpoint-safe midpoint expansion for three-dimensional Landau levels

After integrating longitudinal momentum, reverse the order of the occupied
cells so the singular endpoint is at zero. For spacing h and Fermi energy
x + N h with residual x ∈ [0,h], the reduced pressure is the midpoint sum of x sqrt(x). On each cell
write the endpoint square roots as r±d. Subtracting the quadratic correction
leaves an error bounded by 5d⁵. A shifted reciprocal telescopes even at
the first cell and bounds the total error by 3 h² sqrt(h), including a partially filled last cell.
No bound on the third derivative is required.
-/

set_option autoImplicit false
open Real Filter
open scoped Topology
namespace Coelestis.MaterialsResponse

noncomputable def landauMidpointPressure (h x : ℝ) (N : ℕ) : ℝ :=
  h * ∑ j ∈ Finset.range (N + 1), max 0 (x + (j : ℝ) * h - h / 2) *
    √(max 0 (x + (j : ℝ) * h - h / 2))

noncomputable def landauCorrectedPrimitive (h x : ℝ) : ℝ :=
  2 / 5 * (√x) ^ 5 - h ^ 2 / 16 * √x

/-- A telescoping majorant for a single cell, valid also at x = 0. -/
theorem landau_midpoint_cell {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    |landauCorrectedPrimitive h (x + h) - landauCorrectedPrimitive h x -
      h * ((x + h / 2) * √(x + h / 2))| ≤
      h ^ 3 * (1 / (√x + √h) - 1 / (√(x + h) + √h)) := by
  let r := (√(x + h) + √x) / 2
  let d := (√(x + h) - √x) / 2
  let u := √(x + h / 2)
  have ha : √x = r - d := by dsimp [r, d]; ring
  have hb : √(x + h) = r + d := by dsimp [r, d]; ring
  have hd : 0 ≤ d := by
    exact div_nonneg (sub_nonneg.mpr (sqrt_le_sqrt (by linarith))) (by norm_num)
  have hr : d ≤ r := by linarith [sqrt_nonneg x]
  have rp : 0 ≤ r := hd.trans hr
  have up : 0 ≤ u := sqrt_nonneg _
  have ea : (r - d) ^ 2 = x := by rw [← ha, sq_sqrt hx]
  have eb : (r + d) ^ 2 = x + h := by rw [← hb, sq_sqrt (by positivity)]
  have eu : u ^ 2 = x + h / 2 := sq_sqrt (by positivity)
  have eh : h = 4 * r * d := by nlinarith [ea, eb]
  have ed : d ^ 2 = (u - r) * (u + r) := by nlinarith [ea, eb, eu]
  have bound : r * (u - r) ^ 2 * (u + r / 2) ≤ d ^ 4 := by
    rw [show d ^ 4 = (d ^ 2) ^ 2 by ring, ed, mul_pow]
    have hq : r * (u + r / 2) ≤ (u + r) ^ 2 := by nlinarith [mul_nonneg rp up]
    nlinarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg (u - r))]
  have e : landauCorrectedPrimitive h (x + h) - landauCorrectedPrimitive h x -
      h * ((x + h / 2) * √(x + h / 2)) =
      4 / 5 * d ^ 5 - 4 * d * (r * (u - r) ^ 2 * (u + r / 2)) := by
    unfold landauCorrectedPrimitive
    rw [hb, ha]
    change _ - h * ((x + h / 2) * u) = _
    rw [← eu, eh]
    linear_combination 6 * r ^ 2 * d * ed
  rw [e]
  have hrem : |4 / 5 * d ^ 5 - 4 * d * (r * (u - r) ^ 2 * (u + r / 2))| ≤
      5 * d ^ 5 := by
    have hp : 0 ≤ d * (r * (u - r) ^ 2 * (u + r / 2)) := by positivity
    have h5 : 0 ≤ d ^ 5 := by positivity
    rw [abs_le]
    constructor <;> nlinarith only [hp, h5, mul_le_mul_of_nonneg_left bound hd]
  apply hrem.trans
  have hs : √h ≤ 2 * r := by nlinarith [sq_sqrt hh.le, mul_le_mul_of_nonneg_left hr rp]
  have hden : (√x + √h) * (√(x + h) + √h) ≤ 16 * r ^ 2 := by
    have le1 : √x + √h ≤ 4 * r := by linarith
    have le2 : √(x + h) + √h ≤ 4 * r := by linarith
    nlinarith only [mul_le_mul le1 le2 (by positivity) (by positivity)]
  rw [div_sub_div _ _ (by positivity) (by positivity), ← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ 5 * d ^ 5 * (16 * r ^ 2) := mul_le_mul_of_nonneg_left hden (by positivity)
    _ ≤ h ^ 3 * (1 * (√(x + h) + √h) - (√x + √h) * 1) := by
      rw [ha, hb, eh]
      nlinarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ r ^ 2 * d ^ 4 by positivity),
        show 0 ≤ r ^ 3 * d ^ 4 by positivity]

/-- The Fermi energy is x + N h with residual x in [0,h]. A partial
cell contributes only if its midpoint lies below the Fermi energy. -/
theorem landau_midpoint_error {h x : ℝ} (hh : 0 < h) (hx : x ∈ Set.Icc 0 h) (N : ℕ) :
    |landauCorrectedPrimitive h (x + N * h) - landauMidpointPressure h x N| ≤
      3 * h ^ 2 * √h := by
  let B := fun n : ℕ => 1 / (√(x + (n : ℝ) * h) + √h)
  have h0 := hx.1
  have aux (n : ℕ) : |landauCorrectedPrimitive h (x + n * h) - landauMidpointPressure h x n| ≤
      2 * h ^ 2 * √h + h ^ 3 * (B 0 - B n) := by
    induction n with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_zero, zero_mul, add_zero, sub_self, mul_zero,
        landauMidpointPressure, Finset.range_one, Finset.sum_singleton,
        landauCorrectedPrimitive]
      have hu : max 0 (x - h / 2) ≤ h := max_le hh.le (by linarith [hx.2])
      have hs := sqrt_le_sqrt hx.2
      have h5 : (√x) ^ 5 ≤ h ^ 2 * √h := by
        apply (pow_le_pow_left₀ (sqrt_nonneg x) hs 5).trans
        rw [show (√h) ^ 5 = ((√h) ^ 2) ^ 2 * √h by ring, sq_sqrt hh.le]
      have hv := mul_le_mul hu (sqrt_le_sqrt hu) (sqrt_nonneg _) hh.le
      have hw := mul_le_mul_of_nonneg_left hv hh.le
      have hz := mul_le_mul_of_nonneg_left hs (sq_nonneg h)
      have hnn : 0 ≤ h * (max 0 (x - h / 2) * √(max 0 (x - h / 2))) := by positivity
      rw [abs_le]
      constructor <;> nlinarith only [h5, hw, hz, hnn, show 0 ≤ (√x) ^ 5 by positivity,
        show 0 ≤ h ^ 2 * √x by positivity, show 0 ≤ h ^ 2 * √h by positivity]
    | succ n ih =>
      let y := x + (n : ℝ) * h
      have hy : 0 ≤ y := by dsimp [y]; positivity
      have hc := landau_midpoint_cell hy hh
      have hy' : x + ((n + 1 : ℕ) : ℝ) * h = y + h := by dsimp [y]; push_cast; ring
      have hstep : landauMidpointPressure h x (n + 1) =
          landauMidpointPressure h x n + h * ((y + h / 2) * √(y + h / 2)) := by
        unfold landauMidpointPressure
        rw [Finset.sum_range_succ, mul_add, hy',
          show y + h - h / 2 = y + h / 2 by ring, max_eq_right (by positivity : 0 ≤ y + h / 2)]
      rw [hy', hstep]
      have he : B (n + 1) = 1 / (√(y + h) + √h) := by dsimp [B]; rw [hy']
      rw [he]
      rw [show landauCorrectedPrimitive h (y + h) -
          (landauMidpointPressure h x n + h * ((y + h / 2) * √(y + h / 2))) =
          (landauCorrectedPrimitive h y - landauMidpointPressure h x n) +
          (landauCorrectedPrimitive h (y + h) - landauCorrectedPrimitive h y -
            h * ((y + h / 2) * √(y + h / 2))) by ring]
      exact (abs_add_le _ _).trans ((add_le_add ih hc).trans
        (by dsimp [B, y]; apply le_of_eq; ring))
  have hb : B 0 - B N ≤ 1 / √h := by
    apply (sub_le_self _ (show 0 ≤ B N by dsimp [B]; positivity)).trans
    exact one_div_le_one_div_of_le (sqrt_pos.mpr hh) (le_add_of_nonneg_left (sqrt_nonneg _))
  have hs : h ^ 3 * (1 / √h) = h ^ 2 * √h := by
    rw [← mul_div_assoc, div_eq_iff (by positivity : √h ≠ 0), mul_assoc, ← sq, sq_sqrt hh.le]
    ring
  exact (aux N).trans (by linarith [mul_le_mul_of_nonneg_left hb (pow_nonneg hh.le 3)])

/-- The normalized deficit tends to the orbital coefficient for arbitrary filling phase. -/
theorem landau_midpoint_coefficient {μ : ℝ} (h x : ℕ → ℝ) (N : ℕ → ℕ)
    (hp : ∀ n, 0 < h n) (hl : Tendsto h atTop (𝓝 0))
    (hx : ∀ n, x n ∈ Set.Icc 0 (h n))
    (ha : ∀ n, x n + (N n : ℝ) * h n = μ) :
    Tendsto (fun n => (2 / 5 * (√μ) ^ 5 - landauMidpointPressure (h n) (x n) (N n)) / h n ^ 2)
      atTop (𝓝 (√μ / 16)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (show Tendsto (fun n => 3 * √(h n))
    atTop (𝓝 0) by simpa using hl.sqrt.const_mul 3)
  intro n
  have hcell := landau_midpoint_error (hp n) (hx n) (N n)
  rw [ha n] at hcell
  have he : (2 / 5 * (√μ) ^ 5 - landauMidpointPressure (h n) (x n) (N n)) / h n ^ 2 -
      √μ / 16 = (landauCorrectedPrimitive (h n) μ -
        landauMidpointPressure (h n) (x n) (N n)) / h n ^ 2 := by
    unfold landauCorrectedPrimitive
    field_simp [(hp n).ne']
    <;> ring
  rw [Real.dist_eq, he, abs_div, abs_of_pos (sq_pos_of_pos (hp n)),
    div_le_iff₀ (sq_pos_of_pos (hp n))]
  exact hcell.trans (by apply le_of_eq; ring)

/-- One-spin integrated count C E^(3/2), spacing h = 2 m B and two spin
copies. The orbital susceptibility defined by the quadratic grand-potential
coefficient is −1/3 of the MR-20 Pauli coefficient. No differentiation of
a rapidly oscillating remainder is claimed. -/
theorem landau_orbital_to_pauli {μ : ℝ} (C m : ℝ) (h x : ℕ → ℝ) (N : ℕ → ℕ)
    (hp : ∀ n, 0 < h n) (hl : Tendsto h atTop (𝓝 0))
    (hx : ∀ n, x n ∈ Set.Icc 0 (h n))
    (ha : ∀ n, x n + (N n : ℝ) * h n = μ) :
    Tendsto (fun n => -16 * C * m ^ 2 *
      ((2 / 5 * (√μ) ^ 5 - landauMidpointPressure (h n) (x n) (N n)) / h n ^ 2))
      atTop (𝓝 (-(m ^ 2 * (3 * C * √μ)) / 3)) := by
  convert (landau_midpoint_coefficient h x N hp hl hx ha).const_mul (-16 * C * m ^ 2) using 2
  <;> ring

end Coelestis.MaterialsResponse
