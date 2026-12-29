import CoelestisStatements.ClassicalMechanics.BertrandNewtonReduction
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# CM-11 · Bertrand: from Newton's Cartesian equation to the polar equations

**Theory.** Bertrand's theorem (1873): if every bounded orbit of an attractive central force is
closed, the force is `k / r²` or `k r`. CM-11.20 proved it with Newton's equations in polar form,
`r'' = r θ'² - F(r)`, `r² θ' = L ≠ 0`. Here the hypothesis is moved to Newton's vector equation in
the plane, so no polar-coordinate input remains.

**Setting.** A particle of unit mass at `(x(t), y(t)) ∈ ℝ²`, velocity `(vx, vy)`, under the
attractive central force `-F(|x|) x / |x|`, `|x| = √(x² + y²)`:
`vx' = -F(|x|) x / |x|`, `vy' = -F(|x|) y / |x|`, with `(x(t), y(t)) ≠ 0` for all `t`. An orbit is
closed if the motion is periodic: `x(t + T) = x(t)` and `y(t + T) = y(t)` for some `T > 0`.

1. `angular_momentum_conserved` (helper): `L = x vy - y vx` is constant.
2. `polar_of_cartesian`: the radius `r = √(x² + y²)` and the continuous angle
   `θ(t) = θ₀ + ∫₀ᵗ L / r²` (`θ₀ = arg (x(0) + i y(0))`) satisfy `x = r cos θ`, `y = r sin θ`
   (`g = (x cos θ + y sin θ)/r` has zero derivative and `g(0) = 1`), `r² θ' = L` and
   `r'' = r θ'² - F(r)`.
3. `cartesian_closed_iff_polar_closed` (helper): for a polar representation with `r² θ' = L`, the
   Cartesian motion is `T`-periodic iff `r` is `T`-periodic and `θ(t + T) = θ(t) + 2π m` for one
   integer `m` (the same `T`; `θ(t + T) - θ(t)` has derivative `L/r(t+T)² - L/r(t)² = 0`).
4. `bertrand_of_cartesian_orbit_closure`: Bertrand's theorem with closure of the bounded
   non-radial Cartesian orbits as the only closure input, from CM-11.20: a polar orbit is turned
   into the Cartesian orbit `(r cos θ, r sin θ)`, whose periodicity is round 5's closure by (3).

**Assumptions not derived here.** `F > 0`, `C⁴` on `(0, ∞)` and stability of every circular orbit
(`3 + r F'/F > 0`) are hypotheses, as in CM-11.18 and CM-11.20. The closure hypothesis is asked only
of orbits with `L ≠ 0`, which makes the theorem stronger (for `F > 0` there are no bounded radial
orbits).
-/

namespace Coelestis.ClassicalMechanics

open Set Real

/-- **Conservation of angular momentum** for Newton's equation `x'' = -F(|x|) x / |x|` in `ℝ²`. -/
theorem angular_momentum_conserved {F x y vx vy : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (vx t) t) (hy : ∀ t, HasDerivAt y (vy t) t)
    (hvx : ∀ t, HasDerivAt vx (-(F (√(x t ^ 2 + y t ^ 2)) * x t / √(x t ^ 2 + y t ^ 2))) t)
    (hvy : ∀ t, HasDerivAt vy (-(F (√(x t ^ 2 + y t ^ 2)) * y t / √(x t ^ 2 + y t ^ 2))) t) :
    ∀ t, x t * vy t - y t * vx t = x 0 * vy 0 - y 0 * vx 0 := by
  sorry

/-- **Polar form of Newton's Cartesian equation.** Let `(x(t), y(t))` solve
`x'' = -F(|x|) x / |x|` in `ℝ²` (velocities `vx`, `vy`), with `(x(t), y(t)) ≠ 0` for all `t`. Then
the angular momentum `L = x vy - y vx` is conserved, and there are a radius `r = √(x² + y²)` and a
differentiable angle `θ` with `x = r cos θ`, `y = r sin θ`, `r² θ' = L` and `r'' = r θ'² - F(r)`. -/
theorem polar_of_cartesian {F x y vx vy : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (vx t) t) (hy : ∀ t, HasDerivAt y (vy t) t)
    (hvx : ∀ t, HasDerivAt vx (-(F (√(x t ^ 2 + y t ^ 2)) * x t / √(x t ^ 2 + y t ^ 2))) t)
    (hvy : ∀ t, HasDerivAt vy (-(F (√(x t ^ 2 + y t ^ 2)) * y t / √(x t ^ 2 + y t ^ 2))) t)
    (hne : ∀ t, x t ^ 2 + y t ^ 2 ≠ 0) :
    ∃ (L : ℝ) (r r' θ ω : ℝ → ℝ), (∀ t, x t * vy t - y t * vx t = L) ∧
      (∀ t, r t = √(x t ^ 2 + y t ^ 2)) ∧
      (∀ t, x t = r t * cos (θ t) ∧ y t = r t * sin (θ t)) ∧
      (∀ t, HasDerivAt r (r' t) t) ∧ (∀ t, HasDerivAt θ (ω t) t) ∧
      (∀ t, r t ^ 2 * ω t = L) ∧ (∀ t, HasDerivAt r' (r t * ω t ^ 2 - F (r t)) t) := by
  sorry

/-- **Closed Cartesian orbits are round 5's closed polar orbits, with the same period.** If
`x = r cos θ`, `y = r sin θ` with `r > 0`, `θ' = ω` and `r² ω = L`, then the Cartesian motion is
`T`-periodic iff `r` is `T`-periodic and the angle advances by `2π m` over every time `T`, for one
integer `m`. -/
theorem cartesian_closed_iff_polar_closed {x y r θ ω : ℝ → ℝ} {L : ℝ}
    (hθ : ∀ t, HasDerivAt θ (ω t) t) (hang : ∀ t, r t ^ 2 * ω t = L) (hpos : ∀ t, 0 < r t)
    (hxy : ∀ t, x t = r t * cos (θ t) ∧ y t = r t * sin (θ t)) (T : ℝ) :
    (∀ t, x (t + T) = x t ∧ y (t + T) = y t) ↔
      ∃ m : ℤ, ∀ t, r (t + T) = r t ∧ θ (t + T) = θ t + 2 * π * m := by
  sorry

/-- **Bertrand's theorem (Newton's Cartesian equation).** Let a particle of unit mass move in the
plane under the attractive central force `x'' = -F(|x|) x / |x|`, with `F(r) > 0`, `F` of class
`C⁴` on `(0, ∞)` and every circular orbit stable (`3 + r F'(r)/F(r) > 0`). If every bounded orbit
with nonzero angular momentum is closed — every solution with `a ≤ |x(t)| ≤ b` for some `a > 0`
and `x(0) vy(0) - y(0) vx(0) ≠ 0` is periodic in time — then `F = k / r²` or `F = k r` with
`k > 0`. Proof: each polar orbit of CM-11.20 is the polar form of the Cartesian orbit
`(r cos θ, r sin θ)`, whose periodicity is CM-11.20's closure by
`cartesian_closed_iff_polar_closed`. -/
theorem bertrand_of_cartesian_orbit_closure {F : ℝ → ℝ}
    (hF : ∀ r, 0 < r → 0 < F r) (hF4 : ContDiffOn ℝ 4 F (Ioi 0))
    (hstable : ∀ r, 0 < r → 0 < 3 + r * deriv F r / F r)
    (hclosed : ∀ x y vx vy : ℝ → ℝ,
      (∀ t, HasDerivAt x (vx t) t) → (∀ t, HasDerivAt y (vy t) t) →
      (∀ t, HasDerivAt vx (-(F (√(x t ^ 2 + y t ^ 2)) * x t / √(x t ^ 2 + y t ^ 2))) t) →
      (∀ t, HasDerivAt vy (-(F (√(x t ^ 2 + y t ^ 2)) * y t / √(x t ^ 2 + y t ^ 2))) t) →
      x 0 * vy 0 - y 0 * vx 0 ≠ 0 →
      (∃ a b : ℝ, 0 < a ∧ ∀ t, a ≤ √(x t ^ 2 + y t ^ 2) ∧ √(x t ^ 2 + y t ^ 2) ≤ b) →
      ∃ T > 0, ∀ t, x (t + T) = x t ∧ y (t + T) = y t) :
    ∃ k : ℝ, 0 < k ∧
      ((∀ r : ℝ, 0 < r → F r = k / r ^ (2 : ℕ)) ∨ (∀ r : ℝ, 0 < r → F r = k * r)) := by
  sorry

end Coelestis.ClassicalMechanics
