import CoelestisStatements.ClassicalMechanics.BertrandAllOrbitClosure
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# CM-11 · Bertrand: the reduction from Newton's equations to Binet's equation

**Theory.** Bertrand's theorem (1873): if every bounded orbit of an attractive central force is
closed, the force is `k / r²` or `k r`. CM-11.18 proved the classification from closure of the
solutions of the normalized Binet equation `v'' + v = F(r₀/v) / (F(r₀) v²)` near each circular
orbit. Here the hypothesis is moved to Newton's equations of motion, so no Binet-form input remains.

**Setting.** A particle of unit mass (or `F` the force per unit mass) in the plane, in polar
coordinates `(r(t), θ(t))`, under the attractive central force of magnitude `F(r)`:
`r'' = r θ'² - F(r)` and `r² θ' = L` (the integrated angular equation, angular momentum `L ≠ 0`).
A bounded orbit has `a ≤ r(t) ≤ b` with `a > 0`; it is closed if the motion is periodic: after
some `T > 0`, `r(t + T) = r(t)` and `θ(t + T) = θ(t) + 2π m`, `m ∈ ℤ`.

1. `binet_of_newton`: for a bounded orbit (`0 < r ≤ R`), `θ` is a bijection of `ℝ` and
   `u(θ(t)) = 1 / r(t)` defines a twice-differentiable `u` with `u'' + u = F(1/u) / (L² u²)`.
2. `newton_of_binet` (converse): a solution of Binet's equation with `0 < a ≤ u ≤ b` is the
   reciprocal radius of a Newtonian orbit, by inverting `t(φ) = ∫₀^φ dφ' / (L u²)`.
3. `newton_closed_of_binet_periodic`: a `2π`-periodic `u` gives a periodic motion
   (`t ↦ θ⁻¹(θ(t) + 2π) - t` has zero derivative).
4. `bertrand_of_newton_orbit_closure`: Bertrand's theorem with closure of the bounded Newtonian
   orbits as the only closure input: (2) turns each normalized Binet solution near a circular orbit
   into a bounded Newtonian orbit, whose closure makes the Binet solution `2π m`-periodic, and
   CM-11.18 applies.

Helpers: `exists_inverse_of_deriv_ge` (a function with derivative `≥ c > 0` has a differentiable
inverse) and `angle_inverse_of_bounded`.

**Assumptions not derived here.** Newton's vector equation `x'' = -F(|x|) x / |x|` is taken in polar
form (with the angular equation already integrated to `r² θ' = L`); the lift of a Cartesian orbit to
a continuous polar angle is not formalized. `F > 0`, `C⁴` on `(0, ∞)` and stability of every
circular orbit (`3 + r F'/F > 0`) are hypotheses, as in CM-11.18.
-/

namespace Coelestis.ClassicalMechanics

open Filter Topology Set Real

/-- A differentiable `f : ℝ → ℝ` with `f' ≥ c > 0` is a bijection whose inverse is differentiable
with derivative `1 / f'`. -/
theorem exists_inverse_of_deriv_ge {f f' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hge : ∀ x, c ≤ f' x) :
    ∃ g : ℝ → ℝ, (∀ y, f (g y) = y) ∧ (∀ x, g (f x) = x) ∧
      ∀ y, HasDerivAt g (f' (g y))⁻¹ y := by
  sorry

/-- **The orbital angle of a bounded orbit is invertible.** If `r² θ' = L ≠ 0` and
`0 < r ≤ R`, then `θ` is a bijection of `ℝ` whose inverse has derivative `1 / θ'`. -/
theorem angle_inverse_of_bounded {r θ ω : ℝ → ℝ} {L R : ℝ} (hL : L ≠ 0)
    (hθ : ∀ t, HasDerivAt θ (ω t) t) (hang : ∀ t, r t ^ 2 * ω t = L)
    (hpos : ∀ t, 0 < r t) (hbdd : ∀ t, r t ≤ R) :
    ∃ g : ℝ → ℝ, (∀ φ, θ (g φ) = φ) ∧ (∀ t, g (θ t) = t) ∧
      ∀ φ, HasDerivAt g (ω (g φ))⁻¹ φ := by
  sorry

/-- **Binet's equation from Newton's equations.** Let a particle of unit mass move in the plane
under an attractive central force of magnitude `F(r)`, in polar coordinates `(r(t), θ(t))`:
`r'' = r θ'² - F(r)` and `r² θ' = L` (conservation of angular momentum, `L ≠ 0`). If the orbit is
bounded, `0 < r(t) ≤ R`, then the angle `θ` is a bijection of `ℝ` and the reciprocal radius as a
function of the angle, `u(θ(t)) = 1 / r(t)`, is twice differentiable and satisfies Binet's
equation `u'' + u = F(1/u) / (L² u²)`. -/
theorem binet_of_newton {F r r' θ ω : ℝ → ℝ} {L R : ℝ} (hL : L ≠ 0)
    (hr : ∀ t, HasDerivAt r (r' t) t) (hθ : ∀ t, HasDerivAt θ (ω t) t)
    (hang : ∀ t, r t ^ 2 * ω t = L)
    (hr' : ∀ t, HasDerivAt r' (r t * ω t ^ 2 - F (r t)) t)
    (hpos : ∀ t, 0 < r t) (hbdd : ∀ t, r t ≤ R) :
    Function.Surjective θ ∧ ∃ u u' : ℝ → ℝ, (∀ t, u (θ t) = (r t)⁻¹) ∧
      (∀ φ, HasDerivAt u (u' φ) φ) ∧
      ∀ φ, HasDerivAt u' (F (u φ)⁻¹ / (L ^ 2 * u φ ^ 2) - u φ) φ := by
  sorry

/-- **Newton's equations from Binet's equation.** A solution of Binet's equation
`u'' + u = F(1/u) / (L² u²)` with `L > 0` and `0 < a ≤ u ≤ b` is the reciprocal radius of a
Newtonian orbit: the time `t(φ) = ∫₀^φ dφ' / (L u²)` is inverted to an increasing angle `θ(t)`, and
`r(t) = 1 / u(θ(t))` solves `r'' = r θ'² - F(r)`, `r² θ' = L`, with `1/b ≤ r ≤ 1/a`. -/
theorem newton_of_binet {F u u' : ℝ → ℝ} {L a b : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hu : ∀ φ, HasDerivAt u (u' φ) φ)
    (hu' : ∀ φ, HasDerivAt u' (F (u φ)⁻¹ / (L ^ 2 * u φ ^ 2) - u φ) φ)
    (hab : ∀ φ, a ≤ u φ ∧ u φ ≤ b) :
    ∃ r r' θ ω : ℝ → ℝ, (∀ t, HasDerivAt r (r' t) t) ∧ (∀ t, HasDerivAt θ (ω t) t) ∧
      (∀ t, r t ^ 2 * ω t = L) ∧ (∀ t, HasDerivAt r' (r t * ω t ^ 2 - F (r t)) t) ∧
      (∀ t, b⁻¹ ≤ r t ∧ r t ≤ a⁻¹) ∧ (∀ t, u (θ t) = (r t)⁻¹) ∧ StrictMono θ ∧
      Function.Surjective θ := by
  sorry

/-- **Periodic Binet orbits are closed Newtonian orbits.** If a bounded Newtonian orbit
(`r² θ' = L ≠ 0`, `0 < r ≤ R`) has reciprocal radius `u(θ(t)) = 1 / r(t)` with `u` periodic of
period `2π`, the motion is periodic: after some time `T > 0` the radius returns and the angle has
advanced by a multiple of `2π`. -/
theorem newton_closed_of_binet_periodic {r θ ω u : ℝ → ℝ} {L R : ℝ} (hL : L ≠ 0)
    (hθ : ∀ t, HasDerivAt θ (ω t) t) (hang : ∀ t, r t ^ 2 * ω t = L)
    (hpos : ∀ t, 0 < r t) (hbdd : ∀ t, r t ≤ R) (hur : ∀ t, u (θ t) = (r t)⁻¹)
    (hper : Function.Periodic u (2 * π)) :
    ∃ T > 0, ∃ m : ℤ, ∀ t, r (t + T) = r t ∧ θ (t + T) = θ t + 2 * π * m := by
  sorry

/-- **Bertrand's theorem (Newton form).** Let a particle of unit mass move under an attractive
central force of magnitude `F(r) > 0`, `C⁴` on `(0, ∞)`, with every circular orbit stable
(`3 + r F'(r)/F(r) > 0`). If every bounded orbit is closed — every solution of
`r'' = r θ'² - F(r)`, `r² θ' = L ≠ 0`, with `a ≤ r(t) ≤ b` for some `a > 0`, returns after a time
`T > 0` to the same radius with the angle advanced by `2π m`, `m ∈ ℤ` — then `F = k / r²` or
`F = k r` with `k > 0`. Proof: the normalized Binet solutions near each circular orbit are the
reciprocal radii of bounded Newtonian orbits (`newton_of_binet`), so they are periodic in the angle
and CM-11.18 applies. -/
theorem bertrand_of_newton_orbit_closure {F : ℝ → ℝ}
    (hF : ∀ r, 0 < r → 0 < F r) (hF4 : ContDiffOn ℝ 4 F (Ioi 0))
    (hstable : ∀ r, 0 < r → 0 < 3 + r * deriv F r / F r)
    (hclosed : ∀ (r r' θ ω : ℝ → ℝ) (L : ℝ), L ≠ 0 →
      (∀ t, HasDerivAt r (r' t) t) → (∀ t, HasDerivAt θ (ω t) t) →
      (∀ t, r t ^ 2 * ω t = L) → (∀ t, HasDerivAt r' (r t * ω t ^ 2 - F (r t)) t) →
      (∃ a b : ℝ, 0 < a ∧ ∀ t, a ≤ r t ∧ r t ≤ b) →
      ∃ T > 0, ∃ m : ℤ, ∀ t, r (t + T) = r t ∧ θ (t + T) = θ t + 2 * π * m) :
    ∃ k : ℝ, 0 < k ∧
      ((∀ r : ℝ, 0 < r → F r = k / r ^ (2 : ℕ)) ∨ (∀ r : ℝ, 0 < r → F r = k * r)) := by
  sorry

end Coelestis.ClassicalMechanics
