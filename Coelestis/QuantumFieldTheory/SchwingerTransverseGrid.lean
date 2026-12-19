import Coelestis.QuantumFieldTheory.SchwingerLongitudinalBins
import Coelestis.QuantumFieldTheory.SchwingerVacuumDecay

/-!
# QF-25 · Continuum limit of transverse cells and longitudinal persistence

Sample the transverse occupation at the lower-left corner of each square
cell of side 1/(n+1). Its logarithmic no-pair weight is dominated by an
integrable Gaussian independent of mesh. Integrate the resulting cell-step
function and combine its continuum limit with the longitudinal mode count.
For the prescribed spinor occupation this gives the full series from the
discretized no-pair factors. Dirac mode scattering remains outside the result.
-/

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
namespace Coelestis.QuantumFieldTheory

/-- Grid sampling at the lower endpoint, including negative momenta. -/
noncomputable def schwingerGridPoint (n : ℕ) (x : ℝ) : ℝ :=
  (⌊((n : ℝ) + 1) * x⌋ : ℤ) / ((n : ℝ) + 1)

private theorem schwinger_grid_error (n : ℕ) (x : ℝ) :
    |schwingerGridPoint n x - x| ≤ 1 / ((n : ℝ) + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hu : schwingerGridPoint n x ≤ x := by
    unfold schwingerGridPoint
    exact (div_le_iff₀ hn).mpr (by simpa [mul_comm] using Int.floor_le (((n : ℝ) + 1) * x))
  have hl : x - 1 / ((n : ℝ) + 1) ≤ schwingerGridPoint n x := by
    unfold schwingerGridPoint
    apply (le_div_iff₀ hn).mpr
    rw [sub_mul, div_mul_cancel₀ 1 hn.ne']
    linarith [Int.lt_floor_add_one (((n : ℝ) + 1) * x)]
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith

private theorem schwinger_grid_tendsto (x : ℝ) :
    Tendsto (fun n => schwingerGridPoint n x) atTop (𝓝 x) := by
  have h : Tendsto (fun n => schwingerGridPoint n x - x) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using schwinger_grid_error n x)
      tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h.add_const x

set_option maxHeartbeats 2000000 in
/-- The mesh integral of logarithmic cell weights converges to the transverse
continuum integral for the constant-field occupation. -/
theorem schwinger_transverse_grid_limit (b m : ℝ) (hb : 0 < b) (hm : 0 < m) :
    Tendsto (fun n : ℕ => ∫ p : ℝ × ℝ, -Real.log (1 -
      schwingerModeOccupation b m (schwingerGridPoint n p.1) (schwingerGridPoint n p.2)))
      atTop (𝓝 (∫ p : ℝ × ℝ, -Real.log (1 - schwingerModeOccupation b m p.1 p.2))) := by
  let a := Real.pi / b
  let q := Real.exp (-a * m ^ 2)
  let C := Real.exp (-a * (m ^ 2 - 2)) / (1 - q)
  have ha : 0 < a := div_pos Real.pi_pos hb
  have hq : q < 1 := by
    apply Real.exp_lt_one_iff.mpr
    simpa [neg_mul] using neg_neg_of_pos (mul_pos ha (sq_pos_of_pos hm))
  have hOcc (x y : ℝ) : 0 < schwingerModeOccupation b m x y ∧
      schwingerModeOccupation b m x y ≤ q := by
    refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_⟩
    change -Real.pi * (m ^ 2 + x ^ 2 + y ^ 2) / b ≤ -a * m ^ 2
    dsimp [a]
    rw [show -Real.pi * (m ^ 2 + x ^ 2 + y ^ 2) / b =
        -(Real.pi / b) * (m ^ 2 + x ^ 2 + y ^ 2) by ring]
    nlinarith [mul_nonneg ha.le (sq_nonneg x), mul_nonneg ha.le (sq_nonneg y)]
  have hLog (u : ℝ) (hu : 0 ≤ u) (huq : u ≤ q) :
      ‖-Real.log (1 - u)‖ ≤ u / (1 - q) := by
    have hpos : 0 < 1 - u := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg
      (neg_nonneg.mpr (Real.log_nonpos hpos.le (by linarith)))]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have hid : (1 - u)⁻¹ - 1 = u / (1 - u) := by
      field_simp [hpos.ne']
      <;> ring
    rw [hid] at h
    exact h.trans (div_le_div_of_nonneg_left hu (sub_pos.mpr hq) (by linarith))
  have hSq (n : ℕ) (x : ℝ) : x ^ 2 / 2 - 1 ≤ (schwingerGridPoint n x) ^ 2 := by
    have he := (schwinger_grid_error n x).trans
      ((div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
        (by linarith [show (0 : ℝ) ≤ n by positivity]))
    have hs : (schwingerGridPoint n x - x) ^ 2 ≤ 1 :=
      (sq_le_one_iff_abs_le_one _).mpr he
    nlinarith only [hs, sq_nonneg (2 * schwingerGridPoint n x - x)]
  let bound (p : ℝ × ℝ) := C * (Real.exp (-(a / 2) * p.1 ^ 2) *
    Real.exp (-(a / 2) * p.2 ^ 2))
  have hG := integrable_exp_neg_mul_sq (show 0 < a / 2 by positivity)
  refine tendsto_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · intro n
    have hg : Measurable (schwingerGridPoint n) := by
      unfold schwingerGridPoint
      exact ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp
        (Int.measurable_floor.comp (by fun_prop))).div_const _
    have hMeas : Measurable (fun p : ℝ × ℝ =>
        1 - schwingerModeOccupation b m (schwingerGridPoint n p.1) (schwingerGridPoint n p.2)) := by
      unfold schwingerModeOccupation
      fun_prop
    exact (Real.measurable_log.comp hMeas).neg.aestronglyMeasurable
  · rw [Measure.volume_eq_prod]
    exact (hG.mul_prod hG).const_mul C
  · intro n
    filter_upwards with p
    let u := schwingerModeOccupation b m (schwingerGridPoint n p.1) (schwingerGridPoint n p.2)
    have hu := hOcc (schwingerGridPoint n p.1) (schwingerGridPoint n p.2)
    refine (hLog u hu.1.le hu.2).trans ?_
    have hExp : -a * (m ^ 2 + schwingerGridPoint n p.1 ^ 2 + schwingerGridPoint n p.2 ^ 2) ≤
        -a * (m ^ 2 - 2) + (-(a / 2) * p.1 ^ 2 + -(a / 2) * p.2 ^ 2) := by
      nlinarith only [mul_le_mul_of_nonneg_left (hSq n p.1) ha.le,
        mul_le_mul_of_nonneg_left (hSq n p.2) ha.le]
    dsimp [bound, C, u, schwingerModeOccupation]
    rw [show -Real.pi * (m ^ 2 + schwingerGridPoint n p.1 ^ 2 + schwingerGridPoint n p.2 ^ 2) / b =
        -a * (m ^ 2 + schwingerGridPoint n p.1 ^ 2 + schwingerGridPoint n p.2 ^ 2) by
      dsimp [a]; ring,
      ← Real.exp_add, div_mul_eq_mul_div, ← Real.exp_add]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hExp) (sub_pos.mpr hq).le
  · filter_upwards with p
    let F (v : ℝ × ℝ) := -Real.log (1 - schwingerModeOccupation b m v.1 v.2)
    have hf : Continuous F := by
      have hg : Continuous (fun v : ℝ × ℝ => 1 - schwingerModeOccupation b m v.1 v.2) := by
        unfold schwingerModeOccupation
        fun_prop
      exact (hg.log (fun v => (sub_pos.mpr ((hOcc v.1 v.2).2.trans_lt hq)).ne')).neg
    let grid (n : ℕ) : ℝ × ℝ := (schwingerGridPoint n p.1, schwingerGridPoint n p.2)
    have hGrid : Tendsto grid atTop (𝓝 p) :=
      (schwinger_grid_tendsto p.1).prodMk_nhds (schwinger_grid_tendsto p.2)
    change Tendsto (F ∘ grid) atTop (𝓝 (F p))
    exact (hf.tendsto p).comp hGrid

/-- The normalized log of the discretized mode persistence factors converges
to the Schwinger series as the transverse mesh shrinks and the longitudinal
observation time grows. -/
theorem schwinger_grid_vacuum_decay (b m L : ℝ)
    (hb : 0 < b) (hm : 0 < m) (hL : 0 < L) :
    Tendsto (fun n : ℕ => (2 / (L * (2 * Real.pi) ^ 2)) *
      (∫ p : ℝ × ℝ,
        -Real.log ((1 - schwingerModeOccupation b m (schwingerGridPoint n p.1)
          (schwingerGridPoint n p.2)) ^
          (schwingerLongitudinalBins b L ((n : ℝ) + 1)).card) / ((n : ℝ) + 1)))
      atTop (𝓝 (b ^ 2 / (4 * Real.pi ^ 3) * ∑' n : ℕ,
        Real.exp (-(n + 1 : ℝ) * Real.pi * m ^ 2 / b) / (n + 1 : ℝ) ^ 2)) := by
  let t (n : ℕ) := (n : ℝ) + 1
  have ht : Tendsto t atTop atTop := by
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have h := (((schwinger_longitudinal_count_limit b L hb hL).comp ht).mul
    (schwinger_transverse_grid_limit b m hb hm)).const_mul (2 / (L * (2 * Real.pi) ^ 2))
  have hEq (n : ℕ) :
      (∫ p : ℝ × ℝ,
        -Real.log ((1 - schwingerModeOccupation b m (schwingerGridPoint n p.1)
          (schwingerGridPoint n p.2)) ^ (schwingerLongitudinalBins b L (t n)).card) / t n) =
      ((schwingerLongitudinalBins b L (t n)).card : ℝ) / t n *
        ∫ p : ℝ × ℝ, -Real.log (1 -
          schwingerModeOccupation b m (schwingerGridPoint n p.1) (schwingerGridPoint n p.2)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    rw [Real.log_pow]
    ring
  have hNorm : (2 / (L * (2 * Real.pi) ^ 2)) * (b * L / (2 * Real.pi)) =
      2 * b / (2 * Real.pi) ^ 3 := by
    field_simp [hL.ne', Real.pi_ne_zero]
    <;> ring
  simp only [Function.comp_def, ← mul_assoc, hNorm,
    schwinger_vacuum_decay_series b m hb hm] at h
  exact h.congr (fun n => by rw [hEq] <;> ring)

end Coelestis.QuantumFieldTheory
