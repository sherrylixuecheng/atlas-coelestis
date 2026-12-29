import CoelestisStatements.ClassicalMechanics.BertrandApsidalClosure
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# CM-11 · Bertrand: the second condition from closure of the true orbits

**Theory.** Step 2 of Bertrand's theorem (1873): if every bounded orbit near a circular orbit
closes, the force is the inverse-square law or the harmonic law. CM-11.8–CM-11.13 derived this
from the Lindstedt–Poincaré expansion with two explicit inputs, `hres` (the third-order ansatz
solves Binet's equation to `o(ε³)`) and `hexp` (the true radial frequency is
`β + ω₂ ε² + o(ε²)`). Here both are removed: the true orbits are constructed, their period is
expanded to second order in the amplitude, and closure is stated on the orbits themselves.

**Setting.** Binet's equation `u'' + u = J(u)` in the orbital angle, normalized so that `u = 1` is
the circular orbit: `J` is `C⁴` near `1`, `J(1) = 1`, with Taylor coefficients `J₁, J₂, J₃` at `1`
and `β² = 1 - J₁ > 0` (stable circular orbit). Write `f(x) = J(1 + x) - 1 - x`, `α₂ = J₂/2`,
`α₃ = J₃/6`. "The orbits within `r` of the circle are closed" means: every solution `u` (with
`u' ` and `u''` given by `HasDerivAt`) satisfying `|u θ - 1| < r` for all `θ` is periodic in `θ`
with period `2π m` for some positive integer `m`.

**Route.** One-dimensional Morse lemma, explicit orbit, period integral:

* `morse_coordinate_exists`: the effective potential `V(x) = -∫₀ˣ f` is `β² s² / 2` in a `C³`
  coordinate `x = h(s)`; `V(x) = x² ∫₀¹ (1 - t) V''(t x) dt`, `g(x) = x √W(x)`, `h = g⁻¹` by the
  inverse function theorem. In derivative form `f(h s) h'(s) = -β² s`.
* `morse_coordinate_coefficients`: with `h'(s) = 1 + 2 h₂ s + 3 h₃ s² + o(s²)`, the identity
  forces `3 β² h₂ = α₂` and `36 β⁴ h₃ = 10 α₂² + 9 β² α₃`.
* `binet_orbit_of_morse`: for `|a| < ρ`, `Θ(ψ) = ∫₀^ψ h'(a sin φ)/β dφ` is an increasing bijection
  of `ℝ`; with `ψ = Θ⁻¹`, `u = 1 + h(a sin ψ)` solves Binet's equation exactly (`u' = β a cos ψ`),
  has period `T(a) = ∫₀^{2π} h'(a sin φ)/β dφ`, and (for `a ≠ 0`) every period is an integer
  multiple of `T(a)`.
* `period_integral_expansion`: `∫₀^{2π} h'(a sin φ) dφ = 2π + 3π h₃ a² + o(a²)`.
* `binet_frequency_expansion` (`hexp` derived): `Ω(a) = 2π / T(a) = β + ω₂ a² + o(a²)` with
  `24 β³ ω₂ = -(10 α₂² + 9 β² α₃)`, the value of CM-11.8.
* `bertrand_condition_of_orbit_closure`: closure of all orbits within `r` of the circle forces
  `T(a)/2π ∈ ℚ` for small `a > 0`, hence `T` constant, hence `h₃ = 0`, i.e.
  `10 α₂² + 9 β² α₃ = 0`.
* `bertrand_exponent_of_orbit_closure`: for `J(u) = u ^ (-p - 2)` this gives `p = -2` or `p = 1`.
* `bertrand_of_orbit_closure`: CM-11.13 with `hres`, `hexp` and the closure statement on `Ω`
  replaced by closure of the true orbits of `u'' + u = c F(1/u) / u²` about `u = 1`.

**Amplitude parametrization.** `a` is the amplitude in the Morse coordinate (`a² = 2E/β²` for the
orbit energy `E` of the radial motion); the orbit satisfies `|u - 1| ≤ 2|a|`. It agrees with the
first-harmonic amplitude `ε` of CM-11.9 to first order, so the `ε²` coefficient is the same, but
that identification is not proved here and is not needed: the closure argument uses `a` directly.

**Assumptions not derived here.** The reduction from Newton's equations to Binet's equation, as
in CM-11.1–CM-11.13. The near-circular closure `hclose` of CM-11.6 (rationality of the linearized
apsidal angle at every radius) is still an input of `bertrand_of_orbit_closure`; closure of the
true orbits is used only about the circle of radius `1`.

See Bertrand (1873), translated by Santos, Soares and Tort (2011); Landau and Lifshitz,
*Mechanics*, §11–12 (period as an energy integral) and §28 (anharmonic frequency shift)
[UNVERIFIED: textbook passages not read in this round].
-/

namespace Coelestis.ClassicalMechanics

open Filter Topology Asymptotics Set Real

/-- **Taylor coefficients of the Morse coordinate.** Let `x = h(s)` be a coordinate near the
circular orbit with `h(0) = 0` in which the Binet force `f(x) = J(1 + x) - 1 - x` becomes linear
in the sense `f(h s) h'(s) = -β² s` (equivalently, the effective potential is `β² s² / 2`). If
`h'(s) = 1 + 2 h₂ s + 3 h₃ s² + o(s²)`, then `h₂`, `h₃` are fixed by the Taylor coefficients of `J`:
`3 β² h₂ = α₂` and `36 β⁴ h₃ = 10 α₂² + 9 β² α₃` with `α₂ = J₂/2`, `α₃ = J₃/6`. -/
theorem morse_coordinate_coefficients {J h h' : ℝ → ℝ} {J₁ J₂ J₃ β ρ h₂ h₃ : ℝ}
    (hβ : β ^ 2 = 1 - J₁)
    (hJ : (fun x => J (1 + x) - (1 + J₁ * x + J₂ / 2 * x ^ 2 + J₃ / 6 * x ^ 3)) =o[𝓝 0]
      fun x => x ^ 3)
    (hρ : 0 < ρ) (hh : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt h (h' s) s) (h0 : h 0 = 0)
    (hM : ∀ s ∈ Ioo (-ρ) ρ, (J (1 + h s) - 1 - h s) * h' s = -β ^ 2 * s)
    (hT : (fun s => h' s - (1 + 2 * h₂ * s + 3 * h₃ * s ^ 2)) =o[𝓝 0] fun s => s ^ 2) :
    3 * β ^ 2 * h₂ = J₂ / 2 ∧ 36 * β ^ 4 * h₃ = 10 * (J₂ / 2) ^ 2 + 9 * β ^ 2 * (J₃ / 6) := by
  sorry

/-- **Period integral, second order.** If `h'(s) = 1 + 2 h₂ s + 3 h₃ s² + o(s²)` and `h'` is
continuous near `0`, then `∫₀^{2π} h'(a sin φ) dφ = 2π + 3π h₃ a² + o(a²)`. -/
theorem period_integral_expansion {h' : ℝ → ℝ} {ρ h₂ h₃ : ℝ} (hρ : 0 < ρ)
    (hh'c : ContinuousOn h' (Ioo (-ρ) ρ))
    (hT : (fun s => h' s - (1 + 2 * h₂ * s + 3 * h₃ * s ^ 2)) =o[𝓝 0] fun s => s ^ 2) :
    (fun a => (∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ)) - (2 * π + 3 * π * h₃ * a ^ 2))
      =o[𝓝 0] fun a => a ^ 2 := by
  sorry

/-- **True Binet orbits from the Morse coordinate.** Let `h` be a coordinate near the circular
orbit (`h' > 0`, `h'` continuous on `(-ρ, ρ)`) in which `f(h s) h'(s) = -β² s` for
`f(x) = J(1 + x) - 1 - x`. For each `|a| < ρ` the angle map `Θ(ψ) = ∫₀^ψ h'(a sin φ)/β dφ` is
an increasing bijection of `ℝ`; with `ψ = Θ⁻¹`, `u(θ) = 1 + h(a sin ψ(θ))` solves Binet's equation
`u'' + u = J(u)` exactly, stays at `u = 1 + h(s)` with `|s| ≤ |a|`, has period
`T(a) = ∫₀^{2π} h'(a sin φ)/β dφ` in the orbital angle, and for `a ≠ 0` every period of `u` is an
integer multiple of `T(a)`. -/
theorem binet_orbit_of_morse {J h h' : ℝ → ℝ} {β ρ a : ℝ} (hβ : 0 < β)
    (hh : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt h (h' s) s) (hh'c : ContinuousOn h' (Ioo (-ρ) ρ))
    (hpos : ∀ s ∈ Ioo (-ρ) ρ, 0 < h' s)
    (hM : ∀ s ∈ Ioo (-ρ) ρ, (J (1 + h s) - 1 - h s) * h' s = -β ^ 2 * s)
    (ha : |a| < ρ) :
    ∃ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) ∧ (∀ θ, HasDerivAt u' (J (u θ) - u θ) θ) ∧
      (∀ θ, ∃ s, |s| ≤ |a| ∧ u θ = 1 + h s) ∧
      Function.Periodic u (∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ) / β) ∧
      (a ≠ 0 → ∀ P, Function.Periodic u P →
        ∃ n : ℤ, P = n * ∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ) / β) := by
  sorry

/-- **Bertrand's second condition from closure of the true orbits (given the Morse coordinate).**
Under the hypotheses of `morse_coordinate_coefficients` and `binet_orbit_of_morse`, if every
solution of Binet's equation `u'' + u = J(u)` that stays within `r` of the circular orbit `u = 1`
is closed (periodic in the orbital angle with period `2π m`, `m` a positive integer), then
`10 α₂² + 9 β² α₃ = 0` (`α₂ = J₂/2`, `α₃ = J₃/6`): the frequency correction `ω₂` vanishes. -/
theorem closure_condition_of_morse {J h h' : ℝ → ℝ} {J₁ J₂ J₃ β ρ r h₂ h₃ : ℝ}
    (hβ0 : 0 < β) (hβ : β ^ 2 = 1 - J₁)
    (hJ : (fun x => J (1 + x) - (1 + J₁ * x + J₂ / 2 * x ^ 2 + J₃ / 6 * x ^ 3)) =o[𝓝 0]
      fun x => x ^ 3)
    (hρ : 0 < ρ) (hh : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt h (h' s) s)
    (hh'c : ContinuousOn h' (Ioo (-ρ) ρ)) (hpos : ∀ s ∈ Ioo (-ρ) ρ, 0 < h' s) (h0 : h 0 = 0)
    (hM : ∀ s ∈ Ioo (-ρ) ρ, (J (1 + h s) - 1 - h s) * h' s = -β ^ 2 * s)
    (hT : (fun s => h' s - (1 + 2 * h₂ * s + 3 * h₃ * s ^ 2)) =o[𝓝 0] fun s => s ^ 2)
    (hr : 0 < r)
    (hclosed : ∀ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) →
      (∀ θ, HasDerivAt u' (J (u θ) - u θ) θ) → (∀ θ, |u θ - 1| < r) →
      ∃ m : ℕ, 0 < m ∧ Function.Periodic u (2 * π * m)) :
    10 * (J₂ / 2) ^ 2 + 9 * β ^ 2 * (J₃ / 6) = 0 := by
  sorry

/-- **Morse coordinate of the Binet effective potential (one-dimensional Morse lemma).** Let `J` be
`C⁴` near `1` with `J(1) = 1` and `J'(1) = 1 - β²`, `β > 0`, and `f(x) = J(1 + x) - 1 - x`. Then
there are `ρ > 0` and a coordinate `x = h(s)`, `h(0) = 0`, with `h'` continuous and positive on
`(-ρ, ρ)`, in which the effective potential `V(x) = -∫₀ˣ f` is exactly `β² s² / 2`; in derivative
form `f(h s) h'(s) = -β² s`. Moreover `h'` has a second-order Taylor expansion at `0`.
Construction: `V(x) = x² (β²/2) W(x)` with `W(x) = -(2/β²) ∫₀¹ (1 - t) f'(t x) dt` (`C³`,
`W(0) = 1`), `g(x) = x √W(x)`, `h = g⁻¹` by the inverse function theorem. -/
theorem morse_coordinate_exists {J : ℝ → ℝ} {β : ℝ} (hβ0 : 0 < β)
    (hJ4 : ContDiffAt ℝ 4 J 1) (hJ1 : J 1 = 1) (hJd : HasDerivAt J (1 - β ^ 2) 1) :
    ∃ ρ > 0, ∃ h h' : ℝ → ℝ, ∃ h₂ h₃ : ℝ, h 0 = 0 ∧
      (∀ s ∈ Ioo (-ρ) ρ, HasDerivAt h (h' s) s) ∧ ContinuousOn h' (Ioo (-ρ) ρ) ∧
      (∀ s ∈ Ioo (-ρ) ρ, 0 < h' s) ∧
      (∀ s ∈ Ioo (-ρ) ρ, (J (1 + h s) - 1 - h s) * h' s = -β ^ 2 * s) ∧
      (fun s => h' s - (1 + 2 * h₂ * s + 3 * h₃ * s ^ 2)) =o[𝓝 0] fun s => s ^ 2 := by
  sorry

/-- **Second Bertrand condition from closure of the true Binet orbits.** Let `J` be `C⁴` near the
circular orbit `u = 1` (`J(1) = 1`), with Taylor coefficients `J₁, J₂, J₃` at `1` and
`β² = 1 - J₁ > 0`. If every solution of Binet's equation `u'' + u = J(u)` (in the orbital angle)
that stays within `r > 0` of the circle is closed, i.e. periodic with period `2π m` for a positive
integer `m`, then `10 α₂² + 9 β² α₃ = 0` with `α₂ = J₂/2`, `α₃ = J₃/6`. -/
theorem bertrand_condition_of_orbit_closure {J : ℝ → ℝ} {J₁ J₂ J₃ β r : ℝ} (hβ0 : 0 < β)
    (hβ : β ^ 2 = 1 - J₁) (hJ4 : ContDiffAt ℝ 4 J 1) (hJ1 : J 1 = 1)
    (hJ : (fun x => J (1 + x) - (1 + J₁ * x + J₂ / 2 * x ^ 2 + J₃ / 6 * x ^ 3)) =o[𝓝 0]
      fun x => x ^ 3)
    (hr : 0 < r)
    (hclosed : ∀ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) →
      (∀ θ, HasDerivAt u' (J (u θ) - u θ) θ) → (∀ θ, |u θ - 1| < r) →
      ∃ m : ℕ, 0 < m ∧ Function.Periodic u (2 * π * m)) :
    10 * (J₂ / 2) ^ 2 + 9 * β ^ 2 * (J₃ / 6) = 0 := by
  sorry

/-- **Amplitude expansion of the true radial frequency (`hexp` derived).** Under the hypotheses on
`J` of `bertrand_condition_of_orbit_closure`, there are `ρ > 0` and, for each amplitude
`0 < |a| < ρ`, a solution `u` of Binet's equation with `|u - 1| ≤ 2|a|` whose periods are exactly
the integer multiples of `T(a)`, and the radial frequency `Ω(a) = 2π / T(a)` satisfies
`Ω(a) = β + ω₂ a² + o(a²)` with `24 β³ ω₂ = -(10 α₂² + 9 β² α₃)`, the Lindstedt–Poincaré value of
CM-11.8. (`a` is the amplitude in the Morse coordinate, `a² = 2E/β²` for orbit energy `E`.) -/
theorem binet_frequency_expansion {J : ℝ → ℝ} {J₁ J₂ J₃ β : ℝ} (hβ0 : 0 < β)
    (hβ : β ^ 2 = 1 - J₁) (hJ4 : ContDiffAt ℝ 4 J 1) (hJ1 : J 1 = 1)
    (hJ : (fun x => J (1 + x) - (1 + J₁ * x + J₂ / 2 * x ^ 2 + J₃ / 6 * x ^ 3)) =o[𝓝 0]
      fun x => x ^ 3) :
    ∃ ρ > 0, ∃ T : ℝ → ℝ,
      (∀ a, |a| < ρ → a ≠ 0 → ∃ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) ∧
        (∀ θ, HasDerivAt u' (J (u θ) - u θ) θ) ∧ (∀ θ, |u θ - 1| ≤ 2 * |a|) ∧
        Function.Periodic u (T a) ∧ (∀ P, Function.Periodic u P → ∃ n : ℤ, P = n * T a)) ∧
      Tendsto (fun a => (2 * π / T a
          - (β + -(10 * (J₂ / 2) ^ 2 + 9 * β ^ 2 * (J₃ / 6)) / (24 * β ^ 3) * a ^ 2)) / a ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
  sorry

/-- **Bertrand exponents from closure of the true orbits (power law).** For `F = k r ^ p` with
`p + 3 > 0` the normalized Binet equation is `u'' + u = u ^ (-p - 2)`. If every solution that stays
within `r > 0` of the circular orbit `u = 1` is closed, then `p = -2` or `p = 1`. -/
theorem bertrand_exponent_of_orbit_closure {p r : ℝ} (hp : 0 < p + 3) (hr : 0 < r)
    (hclosed : ∀ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) →
      (∀ θ, HasDerivAt u' (u θ ^ (-p - 2) - u θ) θ) → (∀ θ, |u θ - 1| < r) →
      ∃ m : ℕ, 0 < m ∧ Function.Periodic u (2 * π * m)) :
    p = -2 ∨ p = 1 := by
  sorry

/-- **Bertrand's theorem from closure of the true near-circular orbits.** As
`bertrand_of_near_circular_closure` (CM-11.7) and `bertrand_of_amplitude_closure` (CM-11.13), but
the isochrony / amplitude-expansion inputs are replaced by closure of the true orbits about the
circular orbit of radius `1`: with `c F(1) = 1`, every solution of the normalized Binet equation
`u'' + u = c F(1/u) / u²` staying within `r > 0` of `u = 1` is periodic in the orbital angle with
period `2π m`, `m` a positive integer. Then `F = k / r²` or `F = k r`. -/
theorem bertrand_of_orbit_closure {F F' : ℝ → ℝ} {c r : ℝ}
    (hF : ∀ r, 0 < r → 0 < F r)
    (hderiv : ∀ r, 0 < r → HasDerivAt F (F' r) r)
    (hcont : ContinuousOn F' (Set.Ioi 0))
    (hstable : ∀ r, 0 < r → 0 < 3 + r * F' r / F r)
    (hclose : ∀ r, 0 < r →
      ∃ q : ℚ, Real.pi / Real.sqrt (3 + r * F' r / F r) = q * Real.pi)
    (hcirc : c * F 1 = 1) (hr : 0 < r)
    (hclosed : ∀ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) →
      (∀ θ, HasDerivAt u' (c * F (u θ)⁻¹ * ((u θ)⁻¹) ^ 2 - u θ) θ) → (∀ θ, |u θ - 1| < r) →
      ∃ m : ℕ, 0 < m ∧ Function.Periodic u (2 * π * m)) :
    ∃ k : ℝ, 0 < k ∧
      ((∀ r : ℝ, 0 < r → F r = k / r ^ (2 : ℕ)) ∨ (∀ r : ℝ, 0 < r → F r = k * r)) := by
  sorry

end Coelestis.ClassicalMechanics
