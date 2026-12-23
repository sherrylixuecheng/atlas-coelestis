import Coelestis.Electromagnetism.FaradayRectangleEMF

/-!
# Tests for the integral Faraday law on a fixed rectangle

* Known answer: for `E = (0, -x)` on the unit square `[0, 1] × [0, 1]` the counterclockwise
  circulation is `-1` (only the right edge `x = 1` contributes, `∫₀¹ (-1) dy`).
* Witness: the uniformly growing field `B_z(t, x, y) = t` (so `∂B_z/∂t = 1`) with
  `E = (0, -x)` (curl `∂_x E_y - ∂_y E_x = -1`) satisfies every hypothesis of
  `faraday_rect_emf` together; the theorem then gives `-1 = -dΦ/dt`, i.e. `dΦ/dt = 1`, the unit
  area times `∂B_z/∂t`.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.FaradayRectangleEMFTest

open MeasureTheory Set Coelestis.Electromagnetism

/-- Known answer: circulation of `E = (0, -x)` around the unit square. -/
example : rectEMF (fun _ => 0) (fun p => -p.1) 0 1 0 1 = -1 := by
  simp [rectEMF]

/-- The curl of `E = (0, -x)` is `-1` at every point. -/
private theorem curl_witness (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => -q.1) p (1, 0) - fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) p (0, 1)
      = -1 := by
  have hEy : fderiv ℝ (fun q : ℝ × ℝ => -q.1) p = -ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (hasFDerivAt_fst.neg).fderiv
  rw [hEy]
  simp

/-- Non-vacuity witness: all hypotheses of `faraday_rect_emf` hold together for
`B_z = t`, `∂B_z/∂t = 1`, `E = (0, -x)` on the unit square. -/
private theorem faraday_witness (t : ℝ) :
    rectEMF (fun _ => 0) (fun p => -p.1) 0 1 0 1 =
      -deriv (fun s => rectFlux (fun _ => s) 0 1 0 1) t :=
  faraday_rect_emf (fun _ _ => 0) (fun _ p => -p.1) (fun s _ => s) (fun _ _ => 1) 0 1 0 1 t
    zero_le_one zero_le_one
    (fun _ => contDiff_const) (fun _ => contDiff_fst.neg)
    (fun _ => continuous_const) (fun s _ => hasDerivAt_id' s) continuous_const
    (fun _ p => curl_witness p)

/-- Consequence of the witness and the known answer: the flux of `B_z = t` through the unit
square grows at rate `1`. -/
example (t : ℝ) : deriv (fun s => rectFlux (fun _ => s) 0 1 0 1) t = 1 := by
  have h := faraday_witness t
  have hEMF : rectEMF (fun _ => 0) (fun p => -p.1) 0 1 0 1 = -1 := by
    simp [rectEMF]
  linarith


/-- Non-unit rectangle `[0, 2] × [0, 3]`, field `B_z = 5t` and `E = (0, −5x)` (curl `−5`).
Known answer: the circulation is `−(5·2)·3 = −30`, so the flux grows at `5 · area = 30`. -/
example (t : ℝ) : deriv (fun s => rectFlux (fun _ => 5 * s) 0 2 0 3) t = 30 := by
  have hcurl : ∀ (s : ℝ) (p : ℝ × ℝ), fderiv ℝ (fun q : ℝ × ℝ => -(5 * q.1)) p (1, 0) -
      fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) p (0, 1) = -(fun _ _ => (5 : ℝ)) s p := by
    intro s p
    have hEy : fderiv ℝ (fun q : ℝ × ℝ => -(5 * q.1)) p =
        -((5 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) :=
      ((hasFDerivAt_fst.const_smul (5 : ℝ)).neg).fderiv
    rw [hEy]
    simp
  have h := faraday_rect_emf (fun _ _ => 0) (fun _ p => -(5 * p.1)) (fun s _ => 5 * s)
    (fun _ _ => 5) 0 2 0 3 t (by norm_num) (by norm_num)
    (fun _ => contDiff_const) (fun _ => (contDiff_const.mul contDiff_fst).neg)
    (fun _ => continuous_const)
    (fun s _ => by simpa using (hasDerivAt_id' s).const_mul (5 : ℝ)) continuous_const hcurl
  have hEMF : rectEMF (fun _ => 0) (fun p => -(5 * p.1)) 0 2 0 3 = -30 := by
    simp [rectEMF]
    norm_num
  linarith

end Coelestis.Electromagnetism.FaradayRectangleEMFTest
