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

private lemma eq_zero_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f 0 t)
    (h0 : f 0 = 0) (t : ℝ) : f t = 0 := by
  have hd : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have hc := is_const_of_deriv_eq_zero hd (fun x => (hf x).deriv) t 0
  rw [hc, h0]

/-- **Kinetic control.** For irreversible parallel first-order formation `A → B` (`k₁`) and
`A → C` (`k₂`) from no initial product, `k₂ [B](t) = k₁ [C](t)` at every time `t`, for any
time course of `[A]`. -/
theorem kineticControl_ratio {k₁ k₂ : ℝ} {A B C : ℝ → ℝ}
    (hB : ∀ t, HasDerivAt B (k₁ * A t) t) (hC : ∀ t, HasDerivAt C (k₂ * A t) t)
    (hB0 : B 0 = 0) (hC0 : C 0 = 0) (t : ℝ) :
    k₂ * B t = k₁ * C t := by
  have hf : ∀ s, HasDerivAt (fun s => k₂ * B s - k₁ * C s) 0 s := by
    intro s
    have := ((hB s).const_mul k₂).sub ((hC s).const_mul k₁)
    convert this using 1
    ring
  have := eq_zero_of_hasDerivAt_zero hf (by simp [hB0, hC0]) t
  linarith

/-- **Kinetic product ratio.** Under kinetic control, `[B](t)/[C](t) = k₁/k₂` whenever
`[C](t) ≠ 0` and `k₂ ≠ 0`. -/
theorem kineticControl_div {k₁ k₂ : ℝ} {A B C : ℝ → ℝ}
    (hB : ∀ t, HasDerivAt B (k₁ * A t) t) (hC : ∀ t, HasDerivAt C (k₂ * A t) t)
    (hB0 : B 0 = 0) (hC0 : C 0 = 0) (hk₂ : k₂ ≠ 0) {t : ℝ} (hCt : C t ≠ 0) :
    B t / C t = k₁ / k₂ := by
  have h := kineticControl_ratio hB hC hB0 hC0 t
  rw [div_eq_div_iff hCt hk₂]
  linarith

/-- **Kinetic product fraction.** If moreover `d[A]/dt = −(k₁ + k₂)[A]`, then
`(k₁ + k₂)[B](t) = k₁([A](0) − [A](t))`: a fraction `k₁/(k₁ + k₂)` of the consumed reactant
becomes `B`. -/
theorem kineticControl_fraction {k₁ k₂ : ℝ} {A B : ℝ → ℝ}
    (hA : ∀ t, HasDerivAt A (-(k₁ + k₂) * A t) t) (hB : ∀ t, HasDerivAt B (k₁ * A t) t)
    (hB0 : B 0 = 0) (t : ℝ) :
    (k₁ + k₂) * B t = k₁ * (A 0 - A t) := by
  have hf : ∀ s, HasDerivAt (fun s => (k₁ + k₂) * B s + k₁ * A s - k₁ * A 0) 0 s := by
    intro s
    have := (((hB s).const_mul (k₁ + k₂)).add ((hA s).const_mul k₁)).sub_const (k₁ * A 0)
    convert this using 1
    ring
  have := eq_zero_of_hasDerivAt_zero hf (by simp [hB0]) t
  linarith

/-- Right-hand side of the three-state system `A ⇌ B` (`k₁`, `k₋₁`), `A ⇌ C` (`k₂`, `k₋₂`),
evaluated at concentrations `(a, b, c)`, as the triple `(d[A]/dt, d[B]/dt, d[C]/dt)`. -/
def competingRates (k₁ km₁ k₂ km₂ a b c : ℝ) : ℝ × ℝ × ℝ :=
  (-(k₁ + k₂) * a + km₁ * b + km₂ * c, k₁ * a - km₁ * b, k₂ * a - km₂ * c)

/-- **Stationary states are detailed balanced.** For the three-state system, `(a, b, c)` is
stationary if and only if each step is balanced: `k₁ a = k₋₁ b` and `k₂ a = k₋₂ c`. -/
theorem competing_stationary_iff (k₁ km₁ k₂ km₂ a b c : ℝ) :
    competingRates k₁ km₁ k₂ km₂ a b c = 0 ↔ k₁ * a = km₁ * b ∧ k₂ * a = km₂ * c := by
  simp only [competingRates, Prod.mk_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1, h2⟩
    linear_combination -h1 - h2

/-- **Thermodynamic control.** With positive rate constants, every stationary state of the
three-state system with positive total amount has product ratio
`[B]/[C] = K_B/K_C = (k₁/k₋₁)/(k₂/k₋₂)`. -/
theorem thermodynamicControl_ratio {k₁ km₁ k₂ km₂ a b c : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (hk₂ : 0 < k₂) (hkm₂ : 0 < km₂) (hTot : 0 < a + b + c)
    (hStat : competingRates k₁ km₁ k₂ km₂ a b c = 0) :
    b / c = (k₁ / km₁) / (k₂ / km₂) := by
  obtain ⟨h1, h2⟩ := (competing_stationary_iff k₁ km₁ k₂ km₂ a b c).1 hStat
  have hb : b = k₁ / km₁ * a := by field_simp; linarith
  have hc : c = k₂ / km₂ * a := by field_simp; linarith
  have ha : 0 < a := by
    by_contra hneg
    have ha0 : a ≤ 0 := not_lt.1 hneg
    have : b ≤ 0 := by rw [hb]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) ha0
    have : c ≤ 0 := by rw [hc]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) ha0
    linarith
  rw [hb, hc]
  field_simp

/-- **Equilibrium composition.** A stationary state of the three-state system with total
`a + b + c = N` and positive rate constants is
`(a, b, c) = N (1, K_B, K_C)/(1 + K_B + K_C)`. -/
theorem competing_stationary_composition {k₁ km₁ k₂ km₂ a b c N : ℝ} (hk₁ : 0 < k₁)
    (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (hkm₂ : 0 < km₂) (hTot : a + b + c = N)
    (hStat : competingRates k₁ km₁ k₂ km₂ a b c = 0) :
    a = N / (1 + k₁ / km₁ + k₂ / km₂) ∧
      b = N * (k₁ / km₁) / (1 + k₁ / km₁ + k₂ / km₂) ∧
      c = N * (k₂ / km₂) / (1 + k₁ / km₁ + k₂ / km₂) := by
  obtain ⟨h1, h2⟩ := (competing_stationary_iff k₁ km₁ k₂ km₂ a b c).1 hStat
  have hb : b = k₁ / km₁ * a := by field_simp; linarith
  have hc : c = k₂ / km₂ * a := by field_simp; linarith
  have hD : 0 < 1 + k₁ / km₁ + k₂ / km₂ := by positivity
  have ha : a = N / (1 + k₁ / km₁ + k₂ / km₂) := by
    rw [eq_div_iff hD.ne', ← hTot, hb, hc]
    ring
  refine ⟨ha, ?_, ?_⟩
  · rw [hb, ha]; ring
  · rw [hc, ha]; ring

end Coelestis.Organic
