import Mathlib.Analysis.Calculus.MeanValue

/-!
# OR-13 · Kinetic versus thermodynamic control of competing products

**Theory.** A reactant `A` can give two products `B` and `C`. Under **kinetic control** the
products form by irreversible first-order steps `A → B` (rate constant `k₁`) and `A → C` (`k₂`);
then `[B]/[C] = k₁/k₂` at every time, whatever the decay of `A`. Under **thermodynamic control**
the steps are reversible, `A ⇌ B` (`k₁`, `k₋₁`) and `A ⇌ C` (`k₂`, `k₋₂`); the product ratio
of the equilibrium state is `K_B/K_C`, with `K_B = k₁/k₋₁` and `K_C = k₂/k₋₂`. The two ratios
can lie on opposite sides of one (the faster-formed product need not be the more stable),
which is the textbook switch between kinetic and thermodynamic products (Woodward and Baer 1944).

**Setting and assumptions.** Homogeneous, isothermal, constant-volume first-order kinetics.
Kinetic control: concentrations are differentiable functions of time with
`d[B]/dt = k₁[A]`, `d[C]/dt = k₂[A]` (hypotheses `hB`, `hC`) and no product initially (`hB0`,
`hC0`); for the product fraction also `d[A]/dt = −(k₁ + k₂)[A]` (`hA`). Thermodynamic control:
the stationary states of the linear three-state system
`d[A]/dt = −(k₁ + k₂)[A] + k₋₁[B] + k₋₂[C]`, `d[B]/dt = k₁[A] − k₋₁[B]`, `d[C]/dt = k₂[A] − k₋₂[C]`
with positive rate constants and positive total amount.

**Version.** Kinetic control: exact ratio `k₂[B](t) = k₁[C](t)` for all `t` and product fraction
`(k₁ + k₂)[B](t) = k₁([A](0) − [A](t))`. Thermodynamic control: stationary states of the
three-state system are exactly the detailed-balanced states, and their product ratio is
`K_B/K_C`; the stationary composition with total `N` is `N(1, K_B, K_C)/(1 + K_B + K_C)`.

**Proof sketch.** `k₂[B] − k₁[C]` and `(k₁ + k₂)[B] + k₁[A]` have zero derivative, hence are
constant. In the three-state system the `A` equation is minus the sum of the other two.

**Not covered.** Convergence of the reversible system to its stationary state (the long-time
limit), finite-time crossover between the two regimes, non-first-order steps, a direct `B ⇌ C`
interconversion, and the identification of `K` with free energies via `K = exp(−ΔG°/RT)`.

Direction 26 (organic chemistry). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Organic

/-- **Kinetic control.** For irreversible parallel first-order formation `A → B` (`k₁`) and
`A → C` (`k₂`) from no initial product, `k₂ [B](t) = k₁ [C](t)` at every time `t`, for any
time course of `[A]`. -/
theorem kineticControl_ratio {k₁ k₂ : ℝ} {A B C : ℝ → ℝ}
    (hB : ∀ t, HasDerivAt B (k₁ * A t) t) (hC : ∀ t, HasDerivAt C (k₂ * A t) t)
    (hB0 : B 0 = 0) (hC0 : C 0 = 0) (t : ℝ) :
    k₂ * B t = k₁ * C t := by
  sorry

/-- **Kinetic product ratio.** Under kinetic control, `[B](t)/[C](t) = k₁/k₂` whenever
`[C](t) ≠ 0` and `k₂ ≠ 0`. -/
theorem kineticControl_div {k₁ k₂ : ℝ} {A B C : ℝ → ℝ}
    (hB : ∀ t, HasDerivAt B (k₁ * A t) t) (hC : ∀ t, HasDerivAt C (k₂ * A t) t)
    (hB0 : B 0 = 0) (hC0 : C 0 = 0) (hk₂ : k₂ ≠ 0) {t : ℝ} (hCt : C t ≠ 0) :
    B t / C t = k₁ / k₂ := by
  sorry

/-- **Kinetic product fraction.** If moreover `d[A]/dt = −(k₁ + k₂)[A]`, then
`(k₁ + k₂)[B](t) = k₁([A](0) − [A](t))`: a fraction `k₁/(k₁ + k₂)` of the consumed reactant
becomes `B`. -/
theorem kineticControl_fraction {k₁ k₂ : ℝ} {A B : ℝ → ℝ}
    (hA : ∀ t, HasDerivAt A (-(k₁ + k₂) * A t) t) (hB : ∀ t, HasDerivAt B (k₁ * A t) t)
    (hB0 : B 0 = 0) (t : ℝ) :
    (k₁ + k₂) * B t = k₁ * (A 0 - A t) := by
  sorry

/-- Right-hand side of the three-state system `A ⇌ B` (`k₁`, `k₋₁`), `A ⇌ C` (`k₂`, `k₋₂`),
evaluated at concentrations `(a, b, c)`, as the triple `(d[A]/dt, d[B]/dt, d[C]/dt)`. -/
def competingRates (k₁ km₁ k₂ km₂ a b c : ℝ) : ℝ × ℝ × ℝ :=
  (-(k₁ + k₂) * a + km₁ * b + km₂ * c, k₁ * a - km₁ * b, k₂ * a - km₂ * c)

/-- **Stationary states are detailed balanced.** For the three-state system, `(a, b, c)` is
stationary if and only if each step is balanced: `k₁ a = k₋₁ b` and `k₂ a = k₋₂ c`. -/
theorem competing_stationary_iff (k₁ km₁ k₂ km₂ a b c : ℝ) :
    competingRates k₁ km₁ k₂ km₂ a b c = 0 ↔ k₁ * a = km₁ * b ∧ k₂ * a = km₂ * c := by
  sorry

/-- **Thermodynamic control.** With positive rate constants, every stationary state of the
three-state system with positive total amount has product ratio
`[B]/[C] = K_B/K_C = (k₁/k₋₁)/(k₂/k₋₂)`. -/
theorem thermodynamicControl_ratio {k₁ km₁ k₂ km₂ a b c : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (hk₂ : 0 < k₂) (hkm₂ : 0 < km₂) (hTot : 0 < a + b + c)
    (hStat : competingRates k₁ km₁ k₂ km₂ a b c = 0) :
    b / c = (k₁ / km₁) / (k₂ / km₂) := by
  sorry

/-- **Equilibrium composition.** A stationary state of the three-state system with total
`a + b + c = N` and positive rate constants is
`(a, b, c) = N (1, K_B, K_C)/(1 + K_B + K_C)`. -/
theorem competing_stationary_composition {k₁ km₁ k₂ km₂ a b c N : ℝ} (hk₁ : 0 < k₁)
    (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (hkm₂ : 0 < km₂) (hTot : a + b + c = N)
    (hStat : competingRates k₁ km₁ k₂ km₂ a b c = 0) :
    a = N / (1 + k₁ / km₁ + k₂ / km₂) ∧
      b = N * (k₁ / km₁) / (1 + k₁ / km₁ + k₂ / km₂) ∧
      c = N * (k₂ / km₂) / (1 + k₁ / km₁ + k₂ / km₂) := by
  sorry

end Coelestis.Organic
