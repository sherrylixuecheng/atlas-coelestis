import Mathlib

/-!
# DD-09 · Coupled Fisher diffusion with exponential boundary driving

Take a positive temporal rate s. In each adjoining grain, transverse
diffusion gives the decaying mode exp(st − ax − bz), where x is distance
from the boundary and the bulk equation sets D a² = s. On the boundary,
longitudinal diffusion competes with the outward flux. Its storage
equation sets Dgb b² = s + η D a, with η the leakage multiplier (including
the two faces and boundary thickness). This verifies a coupled,
nonstationary mode. General histories and initial-value well-posedness
are outside the calculation.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

/-- Exponential mode evaluated in a grain or on its wall at x = 0. -/
noncomputable def fisherTemporalMode (s a b t x z : ℝ) : ℝ :=
  Real.exp (s * t - a * x - b * z)
/-- Bulk heat equation, Fick flux and dynamic wall balance of the decaying mode. -/
theorem fisher_coupled_temporal_mode (s D Dgb η : ℝ) (hs : 0 < s)
    (hD : 0 < D) (hDgb : 0 < Dgb) (hη : 0 ≤ η) (t x z : ℝ) :
    let a := Real.sqrt (s / D)
    let b := Real.sqrt ((s + η * D * a) / Dgb)
    let C := fisherTemporalMode s a b
    (HasDerivAt (fun T => C T x z)
      (D * deriv (fun X => deriv (fun Y => C t Y z) X) x) t) ∧
    (HasDerivAt (fun T => C T 0 z)
      (Dgb * deriv (fun Z => deriv (C t 0) Z) z +
        η * D * deriv (fun X => C t X z) 0) t) := by
  dsimp only
  let a := Real.sqrt (s / D)
  let b := Real.sqrt ((s + η * D * a) / Dgb)
  let C := fisherTemporalMode s a b
  change HasDerivAt (fun T => C T x z)
      (D * deriv (fun X => deriv (fun Y => C t Y z) X) x) t ∧
    HasDerivAt (fun T => C T 0 z)
      (Dgb * deriv (fun Z => deriv (C t 0) Z) z +
        η * D * deriv (fun X => C t X z) 0) t
  have ha2 : D * a ^ 2 = s := by
    dsimp [a]
    rw [Real.sq_sqrt (div_nonneg hs.le hD.le), mul_div_cancel₀ _ hD.ne']
  have hb2 : Dgb * b ^ 2 = s + η * D * a := by
    have hleak : 0 ≤ η * D * a := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    dsimp [b]
    rw [Real.sq_sqrt (div_nonneg (add_nonneg hs.le hleak) hDgb.le),
      mul_div_cancel₀ _ hDgb.ne']
  have ht (X : ℝ) : HasDerivAt (fun T => C T X z) (s * C t X z) t := by
    simpa [C, fisherTemporalMode, mul_comm] using
      ((((hasDerivAt_id' t).const_mul s).sub_const (a * X)).sub_const (b * z)).exp
  have hx (X : ℝ) : HasDerivAt (fun Y => C t Y z) (-a * C t X z) X := by
    simpa [C, fisherTemporalMode, mul_comm] using
      ((((hasDerivAt_id' X).const_mul a).const_sub (s * t)).sub_const (b * z)).exp
  have hz (Z : ℝ) : HasDerivAt (C t 0) (-b * C t 0 Z) Z := by
    change HasDerivAt (fun q => Real.exp (s * t - a * 0 - b * q)) _ Z
    simpa [C, fisherTemporalMode, mul_comm] using
      (((hasDerivAt_id' Z).const_mul b).const_sub (s * t - a * 0)).exp
  have hxd : (fun X => deriv (fun Y => C t Y z) X) = fun X => -a * C t X z :=
    funext fun X => (hx X).deriv
  have hzd : deriv (C t 0) = fun Z => -b * C t 0 Z :=
    funext fun Z => (hz Z).deriv
  constructor
  · rw [hxd, ((hx x).const_mul (-a)).deriv]
    convert ht x using 1
    calc
      D * (-a * (-a * C t x z)) = (D * a ^ 2) * C t x z := by ring
      _ = _ := by rw [ha2]
  · rw [hzd, ((hz z).const_mul (-b)).deriv, (hx 0).deriv]
    convert ht 0 using 1
    calc
      Dgb * (-b * (-b * C t 0 z)) + η * D * (-a * C t 0 z) =
          (Dgb * b ^ 2 - η * D * a) * C t 0 z := by ring
      _ = _ := by rw [hb2]; ring

end Coelestis.DefectsDiffusion
