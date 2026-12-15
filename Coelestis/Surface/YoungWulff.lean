import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.MeanInequalities

/-!
# SF-09 · Young's equation and the rectangular case of the Wulff construction

For an ideal spherical-cap drop on a flat rigid homogeneous substrate, let `c = cos θ`
with the angle measured through the liquid. Along a differentiable radius path parametrized
by `c`, the first variations of volume and surface energy vanish at the state of interest.
The cap has positive radius and `-1 < c < 1`. Volume is rescaled by `3/π` and energy
by `1/π`, relative to the dry substrate. The theorem eliminates the radius derivative
to obtain Young's equation. Gravity, line tension and contact-angle hysteresis are outside
this model.

For rectangular boxes with the six signed coordinate normals, the paired face tensions
`gx, gy, gz` are the sums of the tensions for each opposite pair. The corresponding
Wulff half-spaces enclose a box with side lengths `gx, gy, gz`. Among boxes with the
same volume, a positive dilate of that box minimizes the actual weighted surface area
by the arithmetic–geometric mean inequality. Other normal sets and non-box competitors
are outside this result.
-/

namespace Coelestis.Surface

/-- Spherical-cap volume, with the overall factor `π/3` removed. -/
def capScaledVolume (r c : ℝ) : ℝ := r ^ 3 * (2 - 3 * c + c ^ 3)

/-- Spherical-cap surface energy relative to the dry substrate, divided by `π`. -/
def capScaledEnergy (γLV γSL γSV r c : ℝ) : ℝ :=
  r ^ 2 * (2 * γLV * (1 - c) + (γSL - γSV) * (1 - c ^ 2))

/-- Young's equation at a fixed-volume stationary spherical cap. -/
theorem young_of_cap_stationary {radius : ℝ → ℝ} {c dr γLV γSL γSV : ℝ}
    (hRadius : HasDerivAt radius dr c) (hPositiveRadius : 0 < radius c)
    (hAngle : c ∈ Set.Ioo (-1) 1)
    (hVolume : HasDerivAt (fun u => capScaledVolume (radius u) u) 0 c)
    (hEnergy : HasDerivAt (fun u => capScaledEnergy γLV γSL γSV (radius u) u) 0 c) :
    γSV - γSL = γLV * c := by
  let r := radius c
  let Δ := γSL - γSV
  let f := 2 - 3 * c + c ^ 3
  let a := 2 * γLV * (1 - c) + Δ * (1 - c ^ 2)
  have hc := hasDerivAt_id c
  have hv := (hRadius.fun_pow 3).mul
    (((hasDerivAt_const c (2 : ℝ)).sub (hc.const_mul 3)).add (hc.fun_pow 3))
  have he := (hRadius.fun_pow 2).mul
    ((((hasDerivAt_const c (1 : ℝ)).sub hc).const_mul (2 * γLV)).add
      (((hasDerivAt_const c (1 : ℝ)).sub (hc.fun_pow 2)).const_mul Δ))
  have hvZero : 3 * r ^ 2 * dr * f + r ^ 3 * (3 * c ^ 2 - 3) = 0 := by
    convert hv.unique hVolume using 1
    dsimp [r, f, id]
    ring
  have heZero : 2 * r * dr * a + r ^ 2 * (-2 * γLV - 2 * Δ * c) = 0 := by
    convert he.unique hEnergy using 1
    dsimp [r, a, id]
    ring
  have hFactor : 6 * r ^ 3 * (1 - c) ^ 2 * (γLV * c + Δ) = 0 := by
    linear_combination (norm := dsimp [f, a] <;> ring) 3 * r * f * heZero - 2 * a * hvZero
  have hCoeff : 0 < 6 * r ^ 3 * (1 - c) ^ 2 :=
    mul_pos (mul_pos (by norm_num) (pow_pos hPositiveRadius 3))
      (pow_pos (sub_pos.mpr hAngle.2) 2)
  have hYoung := (mul_eq_zero.mp hFactor).resolve_left hCoeff.ne'
  dsimp [Δ] at hYoung
  linarith

/-- The weighted surface area of a rectangular box, with paired tensions `gx, gy, gz`. -/
def boxSurfaceEnergy (gx gy gz x y z : ℝ) : ℝ := gx * y * z + gy * x * z + gz * x * y

/-- The volume-matched dilate of the Wulff box is an energy minimizer among boxes. -/
theorem wulff_box_minimizes {gx gy gz x y z s : ℝ}
    (hgx : 0 < gx) (hgy : 0 < gy) (hgz : 0 < gz)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : 0 < s)
    (hVolume : x * y * z = (s * gx) * (s * gy) * (s * gz)) :
    boxSurfaceEnergy gx gy gz (s * gx) (s * gy) (s * gz) ≤ boxSurfaceEnergy gx gy gz x y z := by
  let A := gx * y * z
  let B := gy * x * z
  let C := gz * x * y
  let k := s ^ 2 * gx * gy * gz
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hProd : A * B * C = k ^ 3 := calc
    A * B * C = (gx * gy * gz) * (x * y * z) ^ 2 := by dsimp [A, B, C]; ring
    _ = k ^ 3 := by rw [hVolume]; dsimp [k]; ring
  have hMean := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := (3 : ℝ)⁻¹) (w₂ := (3 : ℝ)⁻¹) (w₃ := (3 : ℝ)⁻¹)
    (by norm_num) (by norm_num) (by norm_num) hA hB hC (by norm_num)
  have hCubeRoot : (k ^ 3) ^ ((3 : ℝ)⁻¹) = k := by
    simpa using Real.pow_rpow_inv_natCast hk (by decide : (3 : ℕ) ≠ 0)
  rw [← Real.mul_rpow hA hB, ← Real.mul_rpow (mul_nonneg hA hB) hC,
    hProd, hCubeRoot] at hMean
  dsimp [boxSurfaceEnergy, A, B, C, k] at *
  linarith

end Coelestis.Surface
