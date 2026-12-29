import CoelestisStatements.ClassicalMechanics.BertrandApsidalClosure
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# CM-11 · Bertrand: the second Bertrand condition from closure at finite amplitude

**Theory.** Step 2 of Bertrand's theorem (1873): among power laws `F = k r ^ p` with `p + 3 > 0`,
closure of all bounded orbits near a circle forces `β² = p + 3 ∈ {1, 4}`, i.e. the inverse-square
law (`p = -2`) or the harmonic law (`p = 1`). Here this is derived from the second-order
(Lindstedt–Poincaré) amplitude expansion of Binet's equation, replacing the cubic isochrony
input `hiso` of CM-11.4 / CM-11.7.

**Setting.** Binet's equation `u'' + u = J(u)` in the orbital angle, normalized so that `u = 1` is
the circular orbit (`J(1) = 1`), with `J(1 + x) = 1 + J₁ x + J₂ x²/2 + J₃ x³/6 + o(x³)` and
`β² = 1 - J₁ > 0`. In the stretched angle `φ = ω θ` the ansatz is
`u = 1 + ε cos φ + ε² x₂(φ) + ε³ x₃(φ)`, `ω = β + ω₂ ε²`, with `2π`-periodic `C²` corrections.

1. `lindstedt_third_order_frequency`: if the order-`ε²` and order-`ε³` equations hold with
   periodic solutions, then `24 β³ ω₂ = -(10 α₂² + 9 β² α₃)` (`α₂ = J₂/2`, `α₃ = J₃/6`). Proof:
   periodic Green identity `∫(f'' + f) g = ∫ f (g'' + g)` over one period with test functions
   `1`, `cos²` and `cos` (no explicit solving, no secular term).
2. `lindstedt_hierarchy_of_residual`: if the ansatz solves Binet's equation to `o(ε³)` at every
   `φ`, the order-`ε²` and order-`ε³` equations hold.
3. `power_law_lindstedt_frequency`: for `J(u) = u ^ (-p - 2)` (Taylor expansion proved from
   Mathlib's `taylor_isLittleO`), `24 ω₂ = -β (β² - 1)(β² - 4)`; so the apsidal angle
   `π / (β + ω₂ ε²) = π/β + π (β² - 1)(β² - 4) ε² / (24 β) + o(ε²)`.
4. `frequency_correction_zero_of_amplitude_closure`: if the radial frequency `Ω(ε)` of the orbit of
   amplitude `ε` is continuous, positive, every apsidal angle `π / Ω(ε)` is a rational multiple of
   `π`, and `Ω(ε) = β + ω₂ ε² + o(ε²)`, then `ω₂ = 0`.
5. `bertrand_exponent_of_amplitude_closure`: 3 + 4 give `p = -2` or `p = 1`.
6. `bertrand_of_amplitude_closure`: CM-11.7 with `hiso` replaced by 2–5 at the circular orbit of
   radius `1`, for the Binet right-hand side `J(u) = c F(1/u) / u²`, `c F(1) = 1`.

**Assumptions not derived here.** That the true orbit has the stated third-order amplitude
expansion (`hres`: the Lindstedt–Poincaré ansatz is an `o(ε³)` solution) and that its true radial
frequency is `β + ω₂ ε² + o(ε²)` with the same `ω₂` (`hexp`) are hypotheses; they are the
asymptotic validity of Lindstedt–Poincaré, not proved here. The step "every bounded orbit near the
circle closes ⇒ `π / Ω(ε) ∈ ℚ π`" is the closure hypothesis itself. The reduction from Newton's
equations to Binet's equation stays outside the scope, as in CM-11.1–CM-11.7.

See Bertrand (1873), translated by Santos, Soares and Tort (2011); Landau and Lifshitz,
*Mechanics*, §28 (anharmonic frequency shift); Goldstein, Poole and Safko, Appendix A.
-/

namespace Coelestis.ClassicalMechanics

open Filter Topology Asymptotics

/-- **Lindstedt–Poincaré solvability at third order.** Write the Binet equation about the circular
orbit `u = 1` in the stretched angle `φ = ω θ` as `ω² x'' + β² x = α₂ x² + α₃ x³ + …` and expand
`x = ε cos φ + ε² x₂ + ε³ x₃`, `ω = β + ε² ω₂`. If the order-`ε²` and order-`ε³` equations
have `2π`-periodic `C²` solutions `x₂`, `x₃`, then the frequency correction is fixed:
`24 β³ ω₂ = -(10 α₂² + 9 β² α₃)` (absence of secular terms). -/

theorem lindstedt_third_order_frequency {β ω₂ α₂ α₃ : ℝ} (hβ : 0 < β)
    {x₂ x₂' x₂'' x₃ x₃' x₃'' : ℝ → ℝ}
    (hx₂ : ∀ φ, HasDerivAt x₂ (x₂' φ) φ) (hx₂' : ∀ φ, HasDerivAt x₂' (x₂'' φ) φ)
    (hx₂c : Continuous x₂'')
    (hx₃ : ∀ φ, HasDerivAt x₃ (x₃' φ) φ) (hx₃' : ∀ φ, HasDerivAt x₃' (x₃'' φ) φ)
    (hx₃c : Continuous x₃'')
    (hp₂ : Function.Periodic x₂ (2 * Real.pi)) (hp₂' : Function.Periodic x₂' (2 * Real.pi))
    (hp₃ : Function.Periodic x₃ (2 * Real.pi)) (hp₃' : Function.Periodic x₃' (2 * Real.pi))
    (h₂ : ∀ φ, β ^ 2 * (x₂'' φ + x₂ φ) = α₂ * Real.cos φ ^ 2)
    (h₃ : ∀ φ, β ^ 2 * (x₃'' φ + x₃ φ) - 2 * β * ω₂ * Real.cos φ =
      2 * α₂ * Real.cos φ * x₂ φ + α₃ * Real.cos φ ^ 3) :
    24 * β ^ 3 * ω₂ = -(10 * α₂ ^ 2 + 9 * β ^ 2 * α₃) := by
  sorry

/-- **Order equations from the amplitude expansion.** Let `J` be the right-hand side of the
normalized Binet equation `u'' + u = J(u)` (circular orbit `u = 1`), with third-order Taylor
coefficients `J₁, J₂, J₃` at `1` and `β² = 1 - J₁`. Suppose the Lindstedt–Poincaré ansatz
`u = 1 + X`, `X = ε cos φ + ε² x₂ + ε³ x₃`, angular frequency `ω = β + ω₂ ε²` (so `u'' = ω² X''`)
satisfies the Binet equation up to `o(ε³)` at every `φ`. Then the order-`ε²` and order-`ε³`
equations of `lindstedt_third_order_frequency` hold with `α₂ = J₂/2`, `α₃ = J₃/6`. -/

theorem lindstedt_hierarchy_of_residual {J : ℝ → ℝ} {J₁ J₂ J₃ β ω₂ : ℝ}
    (hβ : β ^ 2 = 1 - J₁)
    (hJ : (fun x => J (1 + x) - (1 + J₁ * x + J₂ / 2 * x ^ 2 + J₃ / 6 * x ^ 3)) =o[𝓝 0]
      fun x => x ^ 3)
    {x₂ x₂'' x₃ x₃'' : ℝ → ℝ}
    (hres : ∀ φ, (fun ε : ℝ =>
        (β + ω₂ * ε ^ 2) ^ 2 * (-(ε * Real.cos φ) + ε ^ 2 * x₂'' φ + ε ^ 3 * x₃'' φ)
          + (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ))
          - J (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ))) =o[𝓝 0] fun ε => ε ^ 3) :
    ∀ φ, β ^ 2 * (x₂'' φ + x₂ φ) = J₂ / 2 * Real.cos φ ^ 2 ∧
      β ^ 2 * (x₃'' φ + x₃ φ) - 2 * β * ω₂ * Real.cos φ =
        2 * (J₂ / 2) * Real.cos φ * x₂ φ + J₃ / 6 * Real.cos φ ^ 3 := by
  sorry

/-- **Power-law frequency correction.** For the power law `F = k r ^ p` with `p + 3 > 0`, the
normalized Binet right-hand side is `J(u) = u ^ (-p - 2)` and `β = √(p + 3)`. If the third-order
Lindstedt–Poincaré ansatz (periodic `C²` corrections `x₂`, `x₃`) solves the Binet equation to
`o(ε³)`, then `24 ω₂ = -β (β² - 1)(β² - 4)`: the amplitude correction of the radial frequency,
and hence of the apsidal angle `π / (β + ω₂ ε²)`, is proportional to `(β² - 1)(β² - 4)`. -/

theorem power_law_lindstedt_frequency {p β ω₂ : ℝ} (hp : 0 < p + 3)
    (hβ : β = Real.sqrt (p + 3))
    {x₂ x₂' x₂'' x₃ x₃' x₃'' : ℝ → ℝ}
    (hx₂ : ∀ φ, HasDerivAt x₂ (x₂' φ) φ) (hx₂' : ∀ φ, HasDerivAt x₂' (x₂'' φ) φ)
    (hx₂c : Continuous x₂'')
    (hx₃ : ∀ φ, HasDerivAt x₃ (x₃' φ) φ) (hx₃' : ∀ φ, HasDerivAt x₃' (x₃'' φ) φ)
    (hx₃c : Continuous x₃'')
    (hp₂ : Function.Periodic x₂ (2 * Real.pi)) (hp₂' : Function.Periodic x₂' (2 * Real.pi))
    (hp₃ : Function.Periodic x₃ (2 * Real.pi)) (hp₃' : Function.Periodic x₃' (2 * Real.pi))
    (hres : ∀ φ, (fun ε : ℝ =>
        (β + ω₂ * ε ^ 2) ^ 2 * (-(ε * Real.cos φ) + ε ^ 2 * x₂'' φ + ε ^ 3 * x₃'' φ)
          + (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ))
          - (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ)) ^ (-p - 2)) =o[𝓝 0]
        fun ε => ε ^ 3) :
    24 * ω₂ = -(β * (β ^ 2 - 1) * (β ^ 2 - 4)) := by
  sorry

/-- **Closure at finite amplitude kills the frequency correction.** Let `Ω(ε) > 0` be the radial
angular frequency (in the orbital angle) of the bounded orbit of amplitude `ε`, continuous for
`|ε| < δ`, with apsidal angle `π / Ω(ε)`. If every such orbit closes (each apsidal angle is a
rational multiple of `π`) and `Ω(ε) = β + ω₂ ε² + o(ε²)`, then `ω₂ = 0`. -/

theorem frequency_correction_zero_of_amplitude_closure {Ω : ℝ → ℝ} {β ω₂ δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn Ω (Set.Ioo (-δ) δ)) (hpos : ∀ ε ∈ Set.Ioo (-δ) δ, 0 < Ω ε)
    (hclose : ∀ ε ∈ Set.Ioo (-δ) δ, ∃ q : ℚ, Real.pi / Ω ε = q * Real.pi)
    (hexp : Tendsto (fun ε => (Ω ε - (β + ω₂ * ε ^ 2)) / ε ^ 2) (𝓝[≠] 0) (𝓝 0)) :
    ω₂ = 0 := by
  sorry

/-- **Bertrand exponents from finite-amplitude closure (power law).** For `F = k r ^ p` with
`p + 3 > 0` and `β = √(p + 3)`, if the third-order Lindstedt–Poincaré ansatz solves the Binet
equation to `o(ε³)` with frequency correction `ω₂`, and the true radial frequency
`Ω(ε) = β + ω₂ ε² + o(ε²)` of every bounded orbit of small amplitude gives a closed orbit, then
`p = -2` (inverse square) or `p = 1` (harmonic). -/

theorem bertrand_exponent_of_amplitude_closure {p β ω₂ δ : ℝ} {Ω : ℝ → ℝ}
    (hp : 0 < p + 3) (hβ : β = Real.sqrt (p + 3))
    {x₂ x₂' x₂'' x₃ x₃' x₃'' : ℝ → ℝ}
    (hx₂ : ∀ φ, HasDerivAt x₂ (x₂' φ) φ) (hx₂' : ∀ φ, HasDerivAt x₂' (x₂'' φ) φ)
    (hx₂c : Continuous x₂'')
    (hx₃ : ∀ φ, HasDerivAt x₃ (x₃' φ) φ) (hx₃' : ∀ φ, HasDerivAt x₃' (x₃'' φ) φ)
    (hx₃c : Continuous x₃'')
    (hp₂ : Function.Periodic x₂ (2 * Real.pi)) (hp₂' : Function.Periodic x₂' (2 * Real.pi))
    (hp₃ : Function.Periodic x₃ (2 * Real.pi)) (hp₃' : Function.Periodic x₃' (2 * Real.pi))
    (hres : ∀ φ, (fun ε : ℝ =>
        (β + ω₂ * ε ^ 2) ^ 2 * (-(ε * Real.cos φ) + ε ^ 2 * x₂'' φ + ε ^ 3 * x₃'' φ)
          + (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ))
          - (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ)) ^ (-p - 2)) =o[𝓝 0]
        fun ε => ε ^ 3)
    (hδ : 0 < δ) (hcont : ContinuousOn Ω (Set.Ioo (-δ) δ))
    (hpos : ∀ ε ∈ Set.Ioo (-δ) δ, 0 < Ω ε)
    (hclose : ∀ ε ∈ Set.Ioo (-δ) δ, ∃ q : ℚ, Real.pi / Ω ε = q * Real.pi)
    (hexp : Tendsto (fun ε => (Ω ε - (β + ω₂ * ε ^ 2)) / ε ^ 2) (𝓝[≠] 0) (𝓝 0)) :
    p = -2 ∨ p = 1 := by
  sorry

/-- **Bertrand's classification without the isochrony input.** As
`bertrand_of_near_circular_closure` (CM-11.7), but the cubic isochrony hypothesis is replaced by
closure of finite-amplitude orbits about the circular orbit of radius `1`: with `c F(1) = 1`,
`J(u) = c F(1/u) / u²` and `β = √(3 + F'(1)/F(1))`, the third-order Lindstedt–Poincaré ansatz
solves `u'' + u = J(u)` to `o(ε³)` with frequency correction `ω₂`, and the true radial frequency
`Ω(ε) = β + ω₂ ε² + o(ε²)` gives closed orbits for all small amplitudes. Then `F = k / r²` or
`F = k r`. -/

theorem bertrand_of_amplitude_closure {F F' Ω : ℝ → ℝ} {c ω₂ δ : ℝ}
    (hF : ∀ r, 0 < r → 0 < F r)
    (hderiv : ∀ r, 0 < r → HasDerivAt F (F' r) r)
    (hcont : ContinuousOn F' (Set.Ioi 0))
    (hstable : ∀ r, 0 < r → 0 < 3 + r * F' r / F r)
    (hclose : ∀ r, 0 < r →
      ∃ q : ℚ, Real.pi / Real.sqrt (3 + r * F' r / F r) = q * Real.pi)
    (hcirc : c * F 1 = 1)
    {x₂ x₂' x₂'' x₃ x₃' x₃'' : ℝ → ℝ}
    (hx₂ : ∀ φ, HasDerivAt x₂ (x₂' φ) φ) (hx₂' : ∀ φ, HasDerivAt x₂' (x₂'' φ) φ)
    (hx₂c : Continuous x₂'')
    (hx₃ : ∀ φ, HasDerivAt x₃ (x₃' φ) φ) (hx₃' : ∀ φ, HasDerivAt x₃' (x₃'' φ) φ)
    (hx₃c : Continuous x₃'')
    (hp₂ : Function.Periodic x₂ (2 * Real.pi)) (hp₂' : Function.Periodic x₂' (2 * Real.pi))
    (hp₃ : Function.Periodic x₃ (2 * Real.pi)) (hp₃' : Function.Periodic x₃' (2 * Real.pi))
    (hres : ∀ φ, (fun ε : ℝ =>
        (Real.sqrt (3 + F' 1 / F 1) + ω₂ * ε ^ 2) ^ 2
            * (-(ε * Real.cos φ) + ε ^ 2 * x₂'' φ + ε ^ 3 * x₃'' φ)
          + (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ))
          - c * F (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ))⁻¹
            * ((1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ))⁻¹) ^ 2) =o[𝓝 0]
        fun ε => ε ^ 3)
    (hδ : 0 < δ) (hΩc : ContinuousOn Ω (Set.Ioo (-δ) δ))
    (hΩpos : ∀ ε ∈ Set.Ioo (-δ) δ, 0 < Ω ε)
    (hΩclose : ∀ ε ∈ Set.Ioo (-δ) δ, ∃ q : ℚ, Real.pi / Ω ε = q * Real.pi)
    (hexp : Tendsto (fun ε => (Ω ε - (Real.sqrt (3 + F' 1 / F 1) + ω₂ * ε ^ 2)) / ε ^ 2)
      (𝓝[≠] 0) (𝓝 0)) :
    ∃ k : ℝ, 0 < k ∧
      ((∀ r : ℝ, 0 < r → F r = k / r ^ (2 : ℕ)) ∨ (∀ r : ℝ, 0 < r → F r = k * r)) := by
  sorry

end Coelestis.ClassicalMechanics
