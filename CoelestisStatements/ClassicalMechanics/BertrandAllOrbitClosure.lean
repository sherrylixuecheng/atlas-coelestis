import CoelestisStatements.ClassicalMechanics.BertrandOrbitClosure

/-!
# CM-11 · Bertrand: the linearized closure from closure of the true orbits at every radius

**Theory.** Bertrand's theorem (1873): if every bounded orbit near every circular orbit of an
attractive central force closes, the force is `k / r²` or `k r`. CM-11.17 still took round 1's
`hclose` (the linearized apsidal angle `π / √(3 + r F'/F)` is a rational multiple of `π` at every
radius). Here it is derived from closure of the true orbits about each circular orbit.

**Setting.** `F > 0` and `C⁴` on `(0, ∞)`, every circular orbit stable (`3 + r F'(r)/F(r) > 0`).
About the circular orbit of radius `r₀` the Binet equation, normalized by `u = v / r₀`, reads
`v'' + v = J_{r₀}(v)` with `J_{r₀}(v) = F(r₀ / v) / (F(r₀) v²)`, so `J_{r₀}(1) = 1` and
`1 - J_{r₀}'(1) = 3 + r₀ F'(r₀)/F(r₀)`. "Every bounded orbit near each circular orbit closes"
means: for each `r₀ > 0` there is `ρ > 0` such that every solution with `|v - 1| < ρ` is periodic
in the orbital angle with period `2π m`, `m` a positive integer (the form of CM-11.15).

1. `linear_closure_of_orbit_closure`: for `J` `C⁴` near `1` with `J(1) = 1`, `J'(1) = 1 - β²`,
   closure of the orbits near `u = 1` makes the period `T(a)` of the amplitude-`a` orbit constant,
   and its limit `2π/β` then gives `π / β ∈ ℚ π`.
2. `binet_closure_at_radius`: the normalized `J_{r₀}` satisfies these hypotheses with
   `β = √(3 + r₀ F'(r₀)/F(r₀))`, so `hclose` holds at `r₀`.
3. `bertrand_of_all_orbit_closure`: Bertrand's classification with no linearized or
   amplitude-expansion input: rounds 1 (CM-11.6) and 3 (CM-11.17) applied to the derived `hclose`.
4. `kepler_binet_orbits_closed`: every solution of `u'' + u = 1` is `2π`-periodic (non-vacuity of
   the closure hypothesis for the inverse-square law).

**Assumptions not derived here.** The reduction from Newton's equations to Binet's equation, as in
CM-11.1–CM-11.17.
-/

namespace Coelestis.ClassicalMechanics

open Filter Topology Asymptotics Set Real

/-- **Linearized closure from closure of the true orbits.** Let `J` be `C⁴` near `1`,
`J(1) = 1`, `J'(1) = 1 - β²`, `β > 0`. If every solution of `u'' + u = J(u)` staying within `r`
of `u = 1` is periodic with period `2π m` (`m` a positive integer), then the linearized apsidal
angle `π / β` is a rational multiple of `π`. -/
theorem linear_closure_of_orbit_closure {J : ℝ → ℝ} {β r : ℝ} (hβ0 : 0 < β)
    (hJ4 : ContDiffAt ℝ 4 J 1) (hJ1 : J 1 = 1) (hJd : HasDerivAt J (1 - β ^ 2) 1) (hr : 0 < r)
    (hclosed : ∀ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) →
      (∀ θ, HasDerivAt u' (J (u θ) - u θ) θ) → (∀ θ, |u θ - 1| < r) →
      ∃ m : ℕ, 0 < m ∧ Function.Periodic u (2 * π * m)) :
    ∃ q : ℚ, π / β = q * π := by
  sorry

/-- **The normalized Binet equation about the circular orbit of radius `r₀`.** For `F > 0` and
`C⁴` on `(0, ∞)`, `J_{r₀}(v) = F(r₀ / v) / (F(r₀) v²)` is `C⁴` near `1`, `J_{r₀}(1) = 1` and
`J_{r₀}'(1) = 1 - (3 + r₀ F'(r₀)/F(r₀))`. Hence, if the circular orbit is stable and every orbit
near it closes, the linearized apsidal angle `π / √(3 + r₀ F'(r₀)/F(r₀))` is a rational multiple
of `π`. -/
theorem binet_closure_at_radius {F : ℝ → ℝ} {r₀ ρ : ℝ} (hr₀ : 0 < r₀) (hF : 0 < F r₀)
    (hF4 : ContDiffOn ℝ 4 F (Ioi 0)) (hstable : 0 < 3 + r₀ * deriv F r₀ / F r₀) (hρ : 0 < ρ)
    (hclosed : ∀ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) →
      (∀ θ, HasDerivAt u' ((F r₀)⁻¹ * F (r₀ * (u θ)⁻¹) * ((u θ)⁻¹) ^ 2 - u θ) θ) →
      (∀ θ, |u θ - 1| < ρ) → ∃ m : ℕ, 0 < m ∧ Function.Periodic u (2 * π * m)) :
    ∃ q : ℚ, π / √(3 + r₀ * deriv F r₀ / F r₀) = q * π := by
  sorry

/-- **Bertrand's theorem from closure of the true orbits near every circular orbit.** Let `F > 0`
be `C⁴` on `(0, ∞)` with every circular orbit stable (`3 + r F'(r)/F(r) > 0`). If about every
circular orbit (radius `r₀`) every solution of the normalized Binet equation
`v'' + v = F(r₀/v) / (F(r₀) v²)` staying within some `ρ(r₀) > 0` of `v = 1` is closed (period
`2π m`, `m` a positive integer), then `F = k / r²` or `F = k r`. No linearized-closure,
isochrony or amplitude-expansion hypothesis is used. -/
theorem bertrand_of_all_orbit_closure {F : ℝ → ℝ}
    (hF : ∀ r, 0 < r → 0 < F r) (hF4 : ContDiffOn ℝ 4 F (Ioi 0))
    (hstable : ∀ r, 0 < r → 0 < 3 + r * deriv F r / F r)
    (hclosed : ∀ r₀, 0 < r₀ → ∃ ρ > 0, ∀ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) →
      (∀ θ, HasDerivAt u' ((F r₀)⁻¹ * F (r₀ * (u θ)⁻¹) * ((u θ)⁻¹) ^ 2 - u θ) θ) →
      (∀ θ, |u θ - 1| < ρ) → ∃ m : ℕ, 0 < m ∧ Function.Periodic u (2 * π * m)) :
    ∃ k : ℝ, 0 < k ∧
      ((∀ r : ℝ, 0 < r → F r = k / r ^ (2 : ℕ)) ∨ (∀ r : ℝ, 0 < r → F r = k * r)) := by
  sorry

/-- **Kepler orbits close.** Every solution of `u'' + u = 1` (the normalized Binet equation of the
inverse-square law) is `2π`-periodic: the closure hypothesis of CM-11.15 holds for `J ≡ 1`. -/
theorem kepler_binet_orbits_closed (u u' : ℝ → ℝ) (hu : ∀ θ, HasDerivAt u (u' θ) θ)
    (hu' : ∀ θ, HasDerivAt u' (1 - u θ) θ) : Function.Periodic u (2 * π) := by
  sorry

end Coelestis.ClassicalMechanics
