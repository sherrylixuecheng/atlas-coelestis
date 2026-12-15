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
  sorry

/-- The weighted surface area of a rectangular box, with paired tensions `gx, gy, gz`. -/
def boxSurfaceEnergy (gx gy gz x y z : ℝ) : ℝ := gx * y * z + gy * x * z + gz * x * y

/-- The volume-matched dilate of the Wulff box is an energy minimizer among boxes. -/
theorem wulff_box_minimizes {gx gy gz x y z s : ℝ}
    (hgx : 0 < gx) (hgy : 0 < gy) (hgz : 0 < gz)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : 0 < s)
    (hVolume : x * y * z = (s * gx) * (s * gy) * (s * gz)) :
    boxSurfaceEnergy gx gy gz (s * gx) (s * gy) (s * gz) ≤ boxSurfaceEnergy gx gy gz x y z := by
  sorry

end Coelestis.Surface
