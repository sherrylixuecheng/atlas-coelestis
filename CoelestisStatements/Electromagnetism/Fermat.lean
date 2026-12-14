import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue


/-!
# EL-01 · Fermat's principle of least time implies Snell's law (statement)

**Theory.** Fermat's principle: light travelling between two points follows the path of least
travel time. For a ray crossing a flat interface between two media of refractive indices `n₁` and
`n₂` (light speeds `c / n₁` and `c / n₂`), the least-time path obeys Snell's law of refraction
`n₁ sin θ₁ = n₂ sin θ₂`, where `θ₁`, `θ₂` are the angles of the two segments with the normal.

**Setting.** A plane picture. The interface is the line `y = 0`; the source sits at `(0, a)` in
medium 1 and the receiver at `(d, −b)` in medium 2, with `a, b, d > 0` and `n₁, n₂, c > 0`. In each
medium the light goes in a straight line, so a path is fixed by its crossing point `(x, 0)`, and its
travel time is `T(x) = n₁ √(a² + x²) / c + n₂ √(b² + (d − x)²) / c` (`opticalTime`). The sines of
the angles to the normal are `sin θ₁ = x / √(a² + x²)` and `sin θ₂ = (d − x) / √(b² + (d − x)²)`
(`sinAngle a x`, `sinAngle b (d − x)`). Stated:
* `T` is strictly convex on `ℝ` (so on `[0, d]`);
* for `x ∈ [0, d]`, `x` minimizes `T` over `[0, d]` iff `n₁ sin θ₁ = n₂ sin θ₂`;
* `T` has exactly one minimizer on `[0, d]`, and it lies in the open interval `(0, d)`;
* global form: `x` minimizes `T` over all of `ℝ` iff Snell's law holds, iff `x ∈ [0, d]` and `x`
  minimizes `T` over `[0, d]`; the global minimizer is unique.

**Not covered here.** Straight-line propagation inside each medium is built in rather than derived
from Fermat's principle; curved interfaces, three-dimensional geometry (that the incident ray, the
refracted ray and the normal are coplanar), graded-index media and the eikonal equation (EL-15);
reflection; stationary but non-minimal paths (Fermat's principle in its stationary-time form);
the wave-optics derivation of Snell's law from boundary conditions (EL-04). Nothing is said about
`θ₁, θ₂` as angles: only their sines appear.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Electromagnetism/Fermat.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id EL-01
(propositions EL-01.1 – EL-01.7).
-/

namespace Coelestis.Electromagnetism

open Set

/-- `sinAngle h x = x / √(h² + x²)`: the sine of the angle between the normal to the interface and a
straight ray segment that crosses a vertical distance `h` and a horizontal distance `x`. -/
noncomputable def sinAngle (h x : ℝ) : ℝ := x / √(h ^ 2 + x ^ 2)

/-- The travel time of light from the source `(0, a)` in medium 1 (index `n₁`) to the crossing point
`(x, 0)` on the interface `y = 0` and on to the receiver `(d, −b)` in medium 2 (index `n₂`), with
speeds `c / n₁` and `c / n₂`:
`T(x) = n₁ √(a² + x²) / c + n₂ √(b² + (d − x)²) / c`. -/
noncomputable def opticalTime (n₁ n₂ c a b d x : ℝ) : ℝ :=
  n₁ * √(a ^ 2 + x ^ 2) / c + n₂ * √(b ^ 2 + (d - x) ^ 2) / c

section
variable {n₁ n₂ c a b d : ℝ}

/-- **Strict convexity.** The optical time is strictly convex in the crossing point `x` on the whole
real line (hence on `[0, d]`). -/
theorem opticalTime_strictConvexOn (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) : StrictConvexOn ℝ univ (opticalTime n₁ n₂ c a b d) := by
  sorry

/-- **Fermat's principle gives Snell's law (global form).** A crossing point `x ∈ ℝ` minimizes the
travel time over the whole interface exactly when `n₁ sin θ₁ = n₂ sin θ₂`. -/
theorem isMinOn_univ_iff_snell (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) (x : ℝ) :
    IsMinOn (opticalTime n₁ n₂ c a b d) univ x ↔ n₁ * sinAngle a x = n₂ * sinAngle b (d - x) := by
  sorry

/-- **Unique least-time path (global form).** The travel time has exactly one minimizer on the whole
real line. -/
theorem existsUnique_isMinOn_univ (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d) : ∃! x, IsMinOn (opticalTime n₁ n₂ c a b d) univ x := by
  sorry

/-- **The global and the constrained minimizer agree.** A point minimizes the travel time over all of
`ℝ` exactly when it lies in `[0, d]` and minimizes it over `[0, d]`. -/
theorem isMinOn_univ_iff_isMinOn_Icc (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d) (x : ℝ) :
    IsMinOn (opticalTime n₁ n₂ c a b d) univ x ↔
      x ∈ Icc 0 d ∧ IsMinOn (opticalTime n₁ n₂ c a b d) (Icc 0 d) x := by
  sorry

/-- **Fermat's principle gives Snell's law.** A crossing point `x ∈ [0, d]` minimizes the travel time
over `[0, d]` exactly when `n₁ sin θ₁ = n₂ sin θ₂`, with `sin θ₁ = x / √(a² + x²)` and
`sin θ₂ = (d − x) / √(b² + (d − x)²)`. -/
theorem isMinOn_Icc_iff_snell (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d) {x : ℝ} (hx : x ∈ Icc 0 d) :
    IsMinOn (opticalTime n₁ n₂ c a b d) (Icc 0 d) x ↔
      n₁ * sinAngle a x = n₂ * sinAngle b (d - x) := by
  sorry

/-- **Unique least-time path.** The travel time has exactly one minimizer on `[0, d]`. -/
theorem existsUnique_isMinOn_Icc (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d) :
    ∃! x, x ∈ Icc 0 d ∧ IsMinOn (opticalTime n₁ n₂ c a b d) (Icc 0 d) x := by
  sorry

/-- **The minimizer is interior.** The minimizer over `[0, d]` lies strictly inside `(0, d)`. -/
theorem mem_Ioo_of_isMinOn_Icc (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d) {x : ℝ} (hx : x ∈ Icc 0 d)
    (hmin : IsMinOn (opticalTime n₁ n₂ c a b d) (Icc 0 d) x) : x ∈ Ioo 0 d := by
  sorry

end
end Coelestis.Electromagnetism
