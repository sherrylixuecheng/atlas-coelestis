import CoelestisStatements.ClassicalMechanics.Bertrand

/-!
# CM-11 · Bertrand: constant force slope from closure of near-circular orbits (statement)

**Theory.** Step 1 of Bertrand's theorem (1873): if every near-circular bound orbit of an
attractive central force closes, the force is a power law `k r ^ p` with `p + 3 > 0`.

**Setting.** A force magnitude `F > 0` on radii `r > 0` with derivative `F'` that is continuous
on `(0, ∞)` (a C¹ attractive central force). Write `β(r) = r F'(r) / F(r)` for its logarithmic slope.

1. `binet_circular_linear_frequency`: in the reciprocal radius `u = 1/r`, Binet's equation is
   `u'' + u = J(u)` with `J(u) = c F(1/u) / u²` and `c = m / L² > 0`. If `u₀ = 1/r` is a circular
   orbit (`c F(r) r³ = 1`), then `J(u₀) = u₀` and `1 - J'(u₀) = 3 + β(r)`. So the linearized radial
   oscillation about the circle of radius `r` has angular frequency `ω(r) = √(3 + β(r))` and the
   near-circular apsidal angle is `π / ω(r)`.
2. `constant_log_slope_of_near_circular_closure`: if every circular orbit is stable
   (`3 + β(r) > 0`) and the near-circular apsidal angle `π / √(3 + β(r))` is a rational multiple of
   `π` at every radius (the closure condition for near-circular orbits), then `β` is constant, i.e.
   the hypothesis `hderiv` of `central_force_power_law_of_constant_slope` (CM-11.3) holds with
   `p + 3 > 0`. Proof: `r ↦ 1/√(3 + β(r))` is continuous on the connected set `(0, ∞)` and takes
   only rational values; two distinct values would enclose an irrational value of the image.
3. `bertrand_of_near_circular_closure`: combined with CM-11.3 and CM-11.4, near-circular closure
   and the cubic isochrony condition at the radius `r = 1` give `F = k / r²` or `F = k r`.

**Assumptions not derived here.** The passage from "every bounded orbit near a circle closes" to
"the linearized apsidal angle `π / ω(r)` is a rational multiple of `π`" (the limit of the true
apsidal angle as the amplitude tends to zero, with continuity of the apsidal angle in the amplitude)
is taken as the closure hypothesis. The cubic isochrony hypothesis `hiso` of CM-11.4 is kept;
deriving it from closure of finite-amplitude orbits is still open. The Newtonian time equations are
not reduced to Binet's equation here.

See Bertrand (1873), translated by Santos, Soares and Tort (2011); Goldstein, Poole and Safko, §3.6.
-/

namespace Coelestis.ClassicalMechanics

/-- Linearization of Binet's equation about a circular orbit. For `J(u) = c F(1/u) / u²`
with `c F(r) r³ = 1`, the reciprocal radius `1/r` is a fixed point of `J` and
`J'(1/r) = 1 - (3 + r F'(r) / F(r))`, so the near-circular radial frequency is
`√(3 + r F'(r) / F(r))`. -/
theorem binet_circular_linear_frequency {F : ℝ → ℝ} {F'r c r : ℝ} (hr : 0 < r)
    (hFr : F r ≠ 0) (hF : HasDerivAt F F'r r) (hcirc : c * F r * r ^ 3 = 1) :
    c * F (r⁻¹)⁻¹ * ((r⁻¹)⁻¹) ^ 2 = r⁻¹ ∧
      HasDerivAt (fun u : ℝ => c * F u⁻¹ * (u⁻¹) ^ 2) (1 - (3 + r * F'r / F r)) r⁻¹ := by
  sorry

/-- Closure of near-circular orbits forces a constant logarithmic force slope. If a positive
C¹ force has only stable circular orbits and, at every radius, the near-circular apsidal angle
`π / √(3 + r F'(r)/F(r))` is a rational multiple of `π`, then `F' = p F / r` on `(0, ∞)` for one
exponent `p` with `p + 3 > 0`. -/
theorem constant_log_slope_of_near_circular_closure {F F' : ℝ → ℝ}
    (hF : ∀ r, 0 < r → 0 < F r)
    (hderiv : ∀ r, 0 < r → HasDerivAt F (F' r) r)
    (hcont : ContinuousOn F' (Set.Ioi 0))
    (hstable : ∀ r, 0 < r → 0 < 3 + r * F' r / F r)
    (hclose : ∀ r, 0 < r →
      ∃ q : ℚ, Real.pi / Real.sqrt (3 + r * F' r / F r) = q * Real.pi) :
    ∃ p : ℝ, 0 < p + 3 ∧ ∀ r, 0 < r → HasDerivAt F (p * F r / r) r := by
  sorry

/-- Bertrand's classification from near-circular closure and cubic isochrony. A positive C¹
attractive force with only stable circular orbits, whose near-circular apsidal angles are rational
multiples of `π` at every radius, and whose cubic frequency correction vanishes at the circular
orbit of radius `1` (with `a = -F'(1)/F(1) - 2`), is `k / r²` or `k r` for some `k > 0`. -/
theorem bertrand_of_near_circular_closure {F F' : ℝ → ℝ}
    (hF : ∀ r, 0 < r → 0 < F r)
    (hderiv : ∀ r, 0 < r → HasDerivAt F (F' r) r)
    (hcont : ContinuousOn F' (Set.Ioi 0))
    (hstable : ∀ r, 0 < r → 0 < 3 + r * F' r / F r)
    (hclose : ∀ r, 0 < r →
      ∃ q : ℚ, Real.pi / Real.sqrt (3 + r * F' r / F r) = q * Real.pi)
    (hiso :
      let a := -(F' 1 / F 1) - 2
      5 * (a * (a - 1)) ^ 2 + 3 * (1 - a) * (a * (a - 1) * (a - 2)) = 0) :
    ∃ k : ℝ, 0 < k ∧
      ((∀ r : ℝ, 0 < r → F r = k / r ^ (2 : ℕ)) ∨ (∀ r : ℝ, 0 < r → F r = k * r)) := by
  sorry

end Coelestis.ClassicalMechanics
