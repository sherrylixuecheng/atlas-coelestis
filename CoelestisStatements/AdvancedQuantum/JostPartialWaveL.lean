import CoelestisStatements.AdvancedQuantum.CompactSupportRegularSolution
import CoelestisStatements.AdvancedQuantum.LevinsonThresholdOrder

/-!
# QA-07 · Levinson's theorem for every partial wave `ℓ ≥ 1` (compactly supported potential)

**Theory.** For the `ℓ`-th partial wave of the radial Schrödinger equation
`-φ'' + (ℓ(ℓ+1)/r² + V) φ = k² φ` with a real potential supported in `[0, R]`, the regular
solution `φ_ℓ ~ r^{ℓ+1}`, the outgoing Riccati–Hankel solution `f_ℓ` and the Jost function
`F_ℓ(k) = W(φ_ℓ, f_ℓ)(R) / ((2ℓ+1) a_ℓ i^ℓ)` (normalised to `-1` for `V = 0`) satisfy every
hypothesis of the counting step `levinson_count_even_threshold` (QA-07.7). Hence, for `ℓ ≥ 1`,
`θ(∞) - θ(0+) = π · #{k : Im k ≥ 0, F_ℓ(k) = 0}` for every continuous argument `θ` of `F_ℓ` on
`(0, ∞)`: the number of bound states, a zero-energy state counting as one (QA-07.20). This extends
the `ℓ = 1` chain `jostFunction1_threshold`, `jostFunction1_levinson_unconditional` to every `ℓ ≥ 1`; it does not depend on those modules.

**Exterior solution.** `f_ℓ(k, r) = e^{ikr} ∑_{j=0}^{ℓ} i^j a_j(ℓ+½) k^{ℓ-j} r^{-j}` with
`a_j(ℓ+½) = (ℓ+j)!/(2^j j! (ℓ-j)!)`. By DLMF 10.49.1 and 10.49.6,
`h_ℓ^{(1)}(z) = e^{iz} ∑_{j=0}^{ℓ} i^{j-ℓ-1} a_j(ℓ+½) z^{-j-1}`, so
`f_ℓ(k, r) = i^{ℓ+1} k^ℓ · (kr) h_ℓ^{(1)}(kr)`; the factor `k^ℓ` makes `f_ℓ` entire in `k`.
For `ℓ = 1` it is the round-5 exterior solution `e^{ikr}(k + i/r)` (checked in the test file).

**Setting and assumptions.** `ℓ : ℕ`; `R > 0`; `V : ℝ → ℂ` continuous on `[0, R]`, and real
there where stated. Values of `V` outside `[0, R]` are not used (`clampedPotential R V`).
`ℓ ≥ 1` is assumed from the threshold analysis on (`jostFunctionL_threshold` onwards, except QA-07.12 and
QA-07.16–QA-07.17, which hold for all `ℓ`).

**Proof sketch.**
* *Regular solution.* `φ_ℓ = r^{ℓ+1} w` turns the singular equation into the bounded Volterra
  equation `w(r) = 1 + r² ∫₀¹ t(1 - t^{2ℓ+1})/(2ℓ+1) · (V(rt) - k²) w(rt) dt`, solved by a Picard
  series with terms bounded by `((M + |k|²) r²)ⁿ/n!` (QA-07.8).
* *Exterior solution.* The recursion `2j a_j = (ℓ-j+1)(ℓ+j) a_{j-1}` of DLMF 10.49.1 gives the
  free `ℓ`-wave equation (QA-07.9); the Wronskian `W(f_ℓ(-k), f_ℓ(k)) = 2i(-1)^ℓ k^{2ℓ+1}`
  follows from constancy and the limit `r → ∞`.
* *Threshold.* `F_ℓ(0) = -r^{-ℓ-1}(ℓ φ(R) + R φ'(R))/(2ℓ+1)`. If it vanishes, the energy
  Wronskian and the expansion `(R f_ℓ' + ℓ f_ℓ)/k² → R² f_ℓ(0, R)/(2ℓ - 1)` give
  `F_ℓ(k)/k² → (f_ℓ(0,R)/(N φ₀(R))) (∫₀ᴿ φ₀² + R φ₀(R)²/(2ℓ - 1)) ≠ 0`, a zero of order exactly two
  (`jostFunctionL_threshold`). The second term is `∫_R^∞ (φ₀(R)(R/r)^ℓ)² dr`, the exterior norm of the
  zero-energy state.
* *Upper half-plane.* With `W(f(k₁), f(k₂))(R) = W(…)(x) - (k₁² - k₂²) ∫_R^x f(k₁) f(k₂)` and
  the exponential decay of `f_ℓ`, `f_ℓ'` and (by Cauchy estimates) their `k`-derivatives as
  `x → ∞`: zeros satisfy `Re k = 0` (QA-07.13), are simple (QA-07.14), have `κ² < max|V|`
  (monotonicity of `Re(φ̄ φ')`, `f_ℓ(iκ) = i^ℓ e^{-κr} p`, `f_ℓ'(iκ) = i^ℓ e^{-κr} q` with
  `p > 0 ≥ q`), and are finitely many (QA-07.15).
* *High energy.* `W(φ_ℓ, f_ℓ)(0⁺) = -(2ℓ+1) a_ℓ i^ℓ` gives
  `F_ℓ = -1 - (1/N) ∫₀ᴿ V φ_ℓ f_ℓ` (QA-07.16) and the Green-function Volterra equation (QA-07.17);
  `‖f_ℓ(±k, s)‖ ≤ A e^{∓Im k·s}(‖k‖ + 1/s)^ℓ`, the rescaled bound `‖φ_ℓ‖ ≤ 3s^{ℓ+1}` for `s‖k‖ ≤ 1`
  and a maximum argument on `[1/‖k‖, R]` give `‖φ_ℓ(s)‖(‖k‖+1/s)^ℓ ≤ (C/‖k‖) e^{Im k·s}`
  (`regularSolutionL_norm_le`), hence `‖F_ℓ + 1‖ ≤ C'/‖k‖` (QA-07.18) and `F_ℓ → -1` (QA-07.19).

**Not covered.** `ℓ = 0` (the s-wave chain is QA-07.1–QA-07.5); potentials without compact
support. The constants in QA-07.18 are existential (they depend on `ℓ`, `R`, `max|V|`).

Catalogue: partial QA-07 (proposed QA-07.8–QA-07.20). Statement file (proofs are `sorry`). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-- Kernel of the rescaled `ℓ`-wave Volterra equation, `t (1 - t^{2ℓ+1}) / (2ℓ + 1)`. -/
noncomputable def pwlKernel (ℓ : ℕ) (t : ℝ) : ℂ :=
  (((t - t ^ (2 * ℓ + 2)) / (2 * ℓ + 1) : ℝ) : ℂ)

/-- Picard terms of `w(r) = 1 + r² ∫₀¹ t (1 - t^{2ℓ+1})/(2ℓ+1) · (W(rt) - E) w(rt) dt`. -/
noncomputable def pwlTerm (ℓ : ℕ) (W : ℝ → ℂ) : ℕ → ℂ → ℝ → ℂ
  | 0 => fun _ _ => 1
  | n + 1 => fun E r => (r : ℂ) ^ 2 *
      ∫ t in (0 : ℝ)..1, pwlKernel ℓ t * ((W (r * t) - E) * pwlTerm ℓ W n E (r * t))

/-- The reduced regular solution `w = φ / r^{ℓ+1}` of the `ℓ`-wave equation. -/
noncomputable def pwlReduced (ℓ : ℕ) (W : ℝ → ℂ) (E : ℂ) (r : ℝ) : ℂ :=
  ∑' n, pwlTerm ℓ W n E r

/-- `∂ᵣ w(r) = r ∫₀¹ t^{2ℓ+2} (W(rt) - E) w(rt) dt`. -/
noncomputable def pwlReducedDeriv (ℓ : ℕ) (W : ℝ → ℂ) (E : ℂ) (r : ℝ) : ℂ :=
  (r : ℂ) * ∫ t in (0 : ℝ)..1,
    ((t ^ (2 * ℓ + 2) : ℝ) : ℂ) * ((W (r * t) - E) * pwlReduced ℓ W E (r * t))

/-- The `ℓ`-wave regular solution `φ_ℓ(k, r) = r^{ℓ+1} w(k², r)`. -/
noncomputable def regularSolutionL (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) : ℂ :=
  (r : ℂ) ^ (ℓ + 1) * pwlReduced ℓ (clampedPotential R V) (k ^ 2) r

/-- Its radial derivative `∂ᵣ φ_ℓ = (ℓ + 1) r^ℓ w + r^{ℓ+1} ∂ᵣ w`. -/
noncomputable def regularSolutionLDeriv (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) : ℂ :=
  (ℓ + 1) * (r : ℂ) ^ ℓ * pwlReduced ℓ (clampedPotential R V) (k ^ 2) r +
    (r : ℂ) ^ (ℓ + 1) * pwlReducedDeriv ℓ (clampedPotential R V) (k ^ 2) r

/-- The coefficients `a_j(ℓ + ½) = (ℓ + j)! / (2^j j! (ℓ - j)!)` of DLMF 10.49.1. -/
noncomputable def rhCoeff (ℓ j : ℕ) : ℂ :=
  ((ℓ + j).factorial : ℂ) / (2 ^ j * j.factorial * (ℓ - j).factorial)

/-- The outgoing `ℓ`-wave exterior solution (a Riccati–Hankel function),
`f_ℓ(k, r) = e^{ikr} ∑_{j=0}^{ℓ} i^j a_j(ℓ + ½) k^{ℓ-j} r^{-j}`. By DLMF 10.49.6,
`f_ℓ(k, r) = i^{ℓ+1} k^ℓ · (kr) h_ℓ^{(1)}(kr)`; the factor `k^ℓ` makes it entire in `k`. -/
noncomputable def riccatiHankel (ℓ : ℕ) (k : ℂ) (r : ℝ) : ℂ :=
  exp (I * k * r) * ∑ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * k ^ (ℓ - j) * ((r : ℂ)⁻¹) ^ j

/-- Its radial derivative. -/
noncomputable def riccatiHankelDeriv (ℓ : ℕ) (k : ℂ) (r : ℝ) : ℂ :=
  exp (I * k * r) * ∑ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * k ^ (ℓ - j) *
    (I * k * ((r : ℂ)⁻¹) ^ j - j * ((r : ℂ)⁻¹) ^ (j + 1))

/-- The `ℓ`-wave Jost function `F_ℓ(k) = W(φ_ℓ, f_ℓ)(R) / ((2ℓ + 1) a_ℓ(ℓ + ½) i^ℓ)`,
normalised so that it is `-1` for `V = 0`. -/
noncomputable def jostFunctionL (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (k : ℂ) : ℂ :=
  (regularSolutionL ℓ R V k R * riccatiHankelDeriv ℓ k R -
    regularSolutionLDeriv ℓ R V k R * riccatiHankel ℓ k R) / ((2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ)

/-- The free `ℓ`-wave regular solution
`φ_ℓ⁰(k, r) = N (f_ℓ(k, r) - f_ℓ(-k, r)) / W(f_ℓ(-k), f_ℓ(k))`, with
`N = (2ℓ + 1) a_ℓ(ℓ + ½) i^ℓ` and the constant Wronskian `W(f_ℓ(-k), f_ℓ(k)) = 2i(-1)^ℓ k^{2ℓ+1}`. -/
noncomputable def freeRegularSolutionL (ℓ : ℕ) (k : ℂ) (r : ℝ) : ℂ :=
  (2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ * (riccatiHankel ℓ k r - riccatiHankel ℓ (-k) r) /
    (2 * I * (-1) ^ ℓ * k ^ (2 * ℓ + 1))

/-- The free `ℓ`-wave Green function
`G(r, s) = (f_ℓ(-k, s) f_ℓ(k, r) - f_ℓ(k, s) f_ℓ(-k, r)) / W(f_ℓ(-k), f_ℓ(k))`. -/
noncomputable def freeGreenL (ℓ : ℕ) (k : ℂ) (r s : ℝ) : ℂ :=
  (riccatiHankel ℓ (-k) s * riccatiHankel ℓ k r - riccatiHankel ℓ k s * riccatiHankel ℓ (-k) r) /
    (2 * I * (-1) ^ ℓ * k ^ (2 * ℓ + 1))

variable {ℓ : ℕ}

/-- **The `ℓ`-wave regular solution: Volterra equation, existence and uniqueness.**
For `ℓ : ℕ`, `R ≥ 0` and a potential continuous on `[0, R]`, the reduced regular solution
`w = φ_ℓ / r^{ℓ+1}` satisfies `w(0) = 1` and, on `[0, R]`,
`w(r) = 1 + r² ∫₀¹ t (1 - t^{2ℓ+1})/(2ℓ+1) · (V(rt) - k²) w(rt) dt`; any function continuous on
`[0, R]` satisfying this equation there coincides with `w`. -/
theorem regularSolutionL_reduced_volterra (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    pwlReduced ℓ (clampedPotential R V) (k ^ 2) 0 = 1 ∧
      (∀ r ∈ Icc 0 R, pwlReduced ℓ (clampedPotential R V) (k ^ 2) r = 1 + (r : ℂ) ^ 2 *
        ∫ t in (0 : ℝ)..1, pwlKernel ℓ t * ((V (r * t) - k ^ 2) *
          pwlReduced ℓ (clampedPotential R V) (k ^ 2) (r * t))) ∧
      ∀ u : ℝ → ℂ, ContinuousOn u (Icc 0 R) →
        (∀ r ∈ Icc 0 R, u r = 1 + (r : ℂ) ^ 2 *
          ∫ t in (0 : ℝ)..1, pwlKernel ℓ t * ((V (r * t) - k ^ 2) * u (r * t))) →
        ∀ r ∈ Icc 0 R, u r = pwlReduced ℓ (clampedPotential R V) (k ^ 2) r := by
  sorry

/-- **The `ℓ`-wave radial equation.** On `(0, R]` the regular solution solves
`φ_ℓ'' = (ℓ(ℓ+1)/r² + V - k²) φ_ℓ`, with `regularSolutionLDeriv` its derivative. -/
theorem regularSolutionL_ode (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    HasDerivAt (regularSolutionL ℓ R V k) (regularSolutionLDeriv ℓ R V k r) r ∧
      HasDerivAt (regularSolutionLDeriv ℓ R V k)
        (((ℓ * (ℓ + 1) : ℂ) / (r : ℂ) ^ 2 + V r - k ^ 2) * regularSolutionL ℓ R V k r) r := by
  sorry

/-- **Behaviour at the origin.** `φ_ℓ(0) = 0`, `φ_ℓ(r)/r^{ℓ+1} → 1` and
`φ_ℓ'(r)/r^ℓ → ℓ + 1` as `r → 0`: the regular solution behaves like `r^{ℓ+1}`. -/
theorem regularSolutionL_origin (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    regularSolutionL ℓ R V k 0 = 0 ∧
      Tendsto (fun r : ℝ => regularSolutionL ℓ R V k r / (r : ℂ) ^ (ℓ + 1)) (𝓝[≠] 0) (𝓝 1) ∧
      Tendsto (fun r : ℝ => regularSolutionLDeriv ℓ R V k r / (r : ℂ) ^ ℓ) (𝓝[≠] 0)
        (𝓝 (ℓ + 1)) := by
  sorry

/-- **QA-07.8 · Analyticity in `k`.** For each `r`, `φ_ℓ(k, r)` and `∂ᵣ φ_ℓ(k, r)` are entire
in `k`, and both are jointly continuous in `(k, r)`. -/
theorem regularSolutionL_differentiable (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (r : ℝ) :
    Differentiable ℂ (fun k => regularSolutionL ℓ R V k r) ∧
      Differentiable ℂ (fun k => regularSolutionLDeriv ℓ R V k r) ∧
      Continuous (fun p : ℂ × ℝ => regularSolutionL ℓ R V p.1 p.2) ∧
      Continuous (fun p : ℂ × ℝ => regularSolutionLDeriv ℓ R V p.1 p.2) := by
  sorry

/-- **QA-07.9 · The Riccati–Hankel exterior solution.** For `r ≠ 0`,
`f_ℓ(k, r) = e^{ikr} ∑_{j=0}^{ℓ} i^j a_j(ℓ + ½) k^{ℓ-j} r^{-j}` solves the free `ℓ`-wave equation
`f_ℓ'' = (ℓ(ℓ+1)/r² - k²) f_ℓ`, with `riccatiHankelDeriv` its derivative. -/
theorem riccatiHankel_ode (ℓ : ℕ) (k : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (riccatiHankel ℓ k) (riccatiHankelDeriv ℓ k r) r ∧
      HasDerivAt (riccatiHankelDeriv ℓ k)
        (((ℓ * (ℓ + 1) : ℂ) / (r : ℂ) ^ 2 - k ^ 2) * riccatiHankel ℓ k r) r := by
  sorry

/-- **QA-07.10 · The `ℓ`-wave Jost function is entire.** For `R > 0` and `V` continuous on
`[0, R]`, `F_ℓ` is entire. -/
theorem jostFunctionL_differentiable (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) : Differentiable ℂ (jostFunctionL ℓ R V) := by
  sorry

/-- **QA-07.11 · Reflection symmetry.** For `R > 0` and a real potential on `[0, R]`,
`F_ℓ(-k̄) = conj F_ℓ(k)`; on the real axis `F_ℓ(-k) = conj F_ℓ(k)`. -/
theorem jostFunctionL_conj (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℂ) :
    jostFunctionL ℓ R V (-conj k) = conj (jostFunctionL ℓ R V k) := by
  sorry

/-- **Threshold behaviour of the `ℓ`-wave Jost function (`ℓ ≥ 1`).** For `R > 0` and a
real potential continuous on `[0, R]`: `F_ℓ(0) = 0` exactly when the zero-energy regular solution
matches the decaying exterior solution `c r^{-ℓ}` at `R` (`ℓ φ(R) + R φ'(R) = 0`); and then `F_ℓ`
has a zero of order exactly two at `k = 0`: `F_ℓ = k² G` with `G` entire and `G(0) ≠ 0`. -/
theorem jostFunctionL_threshold (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) :
    (jostFunctionL ℓ R V 0 = 0 ↔
        ℓ * regularSolutionL ℓ R V 0 R + R * regularSolutionLDeriv ℓ R V 0 R = 0) ∧
      (jostFunctionL ℓ R V 0 = 0 → ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
        (∀ k, jostFunctionL ℓ R V k = k ^ 2 * G k) ∧ G 0 ≠ 0) := by
  sorry

/-- **QA-07.12 · No zeros on the positive real axis.** For `R > 0`, a real potential continuous
on `[0, R]` and real `k > 0`, `F_ℓ(k) ≠ 0`. -/
theorem jostFunctionL_ne_zero_of_pos (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) {k : ℝ}
    (hk : 0 < k) : jostFunctionL ℓ R V k ≠ 0 := by
  sorry

/-- **Levinson's theorem for `ℓ ≥ 1`, compact support, conditional form.** For
`ℓ ≥ 1`, `R > 0` and a real potential continuous on `[0, R]`, assume that `F_ℓ → -1` at infinity
in the closed upper half-plane and that its zeros in the open upper half-plane are finitely many
and simple. Then any continuous argument `θ` of `F_ℓ` on `(0, ∞)` satisfies
`θ(∞) - θ(0+) = π · #{k : Im k ≥ 0, F_ℓ(k) = 0}`; a zero-energy state counts as a bound state.
Entireness, reflection symmetry, absence of positive real zeros and the threshold order (0 or 2)
are proved (QA-07.10–QA-07.12), not assumed. -/
theorem jostFunctionL_levinson (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0)
    (hlim : Tendsto (jostFunctionL ℓ R V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im})
      (𝓝 (-1)))
    (hfin : Set.Finite {k : ℂ | 0 < k.im ∧ jostFunctionL ℓ R V k = 0})
    (hsimple : ∀ k : ℂ, 0 < k.im → jostFunctionL ℓ R V k = 0 →
      deriv (jostFunctionL ℓ R V) k ≠ 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunctionL ℓ R V k = ‖jostFunctionL ℓ R V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * (Set.ncard {k : ℂ | 0 ≤ k.im ∧ jostFunctionL ℓ R V k = 0} : ℝ) := by
  sorry

/-- **QA-07.13 · Upper-half-plane zeros of `F_ℓ` are bound states (`ℓ ≥ 1`).** For `R > 0` and a
real potential continuous on `[0, R]`, a zero `k` of the `ℓ`-wave Jost function with `Im k > 0`
lies on the imaginary axis (`Re k = 0`, so `k = iκ` and the energy `k² = -κ²` is real), and its
binding energy is below any bound `M` of `|V|` on `[0, R]`: `κ² < M`. -/
theorem jostFunctionL_upper_zero_bound_state (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ)
    (hR : 0 < R) (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) {k : ℂ}
    (hk : 0 < k.im) (hZero : jostFunctionL ℓ R V k = 0) :
    k.re = 0 ∧ ∀ M : ℝ, (∀ r ∈ Icc 0 R, ‖V r‖ ≤ M) → k.im ^ 2 < M := by
  sorry

/-- **QA-07.14 · Upper-half-plane zeros of `F_ℓ` are simple (`ℓ ≥ 1`).** -/
theorem jostFunctionL_upper_zero_simple (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℂ)
    (hk : 0 < k.im) (hZero : jostFunctionL ℓ R V k = 0) :
    deriv (jostFunctionL ℓ R V) k ≠ 0 := by
  sorry

/-- **QA-07.15 · Finitely many bound states (`ℓ ≥ 1`).** The `ℓ`-wave Jost function has only
finitely many zeros in the open upper half-plane. -/
theorem jostFunctionL_upper_zeros_finite (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) :
    Set.Finite {k : ℂ | 0 < k.im ∧ jostFunctionL ℓ R V k = 0} := by
  sorry

/-- **Levinson's theorem for `ℓ ≥ 1`, compact support, assuming only the high-energy
limit.** -/
theorem jostFunctionL_levinson_of_tendsto (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0)
    (hlim : Tendsto (jostFunctionL ℓ R V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im})
      (𝓝 (-1)))
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunctionL ℓ R V k = ‖jostFunctionL ℓ R V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * (Set.ncard {k : ℂ | 0 ≤ k.im ∧ jostFunctionL ℓ R V k = 0} : ℝ) := by
  sorry

/-- **Wronskian integral identity.** For `0 < r ≤ R` and `κ² = k²`,
`W(φ_ℓ(k), f_ℓ(κ))(r) = -(2ℓ+1) a_ℓ i^ℓ - ∫₀ʳ V φ_ℓ(k) f_ℓ(κ)`. -/
theorem regularSolutionL_wronskian_eq (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (k κ : ℂ) (hκ : κ ^ 2 = k ^ 2) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    regularSolutionL ℓ R V k r * riccatiHankelDeriv ℓ κ r -
        regularSolutionLDeriv ℓ R V k r * riccatiHankel ℓ κ r =
      -((2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ) -
        ∫ s in (0 : ℝ)..r, V s * regularSolutionL ℓ R V k s * riccatiHankel ℓ κ s := by
  sorry

/-- **QA-07.16 · Integral representation of the `ℓ`-wave Jost function.** For `R > 0` and `V`
continuous on `[0, R]`, `F_ℓ(k) = -1 - (1/N) ∫₀ᴿ V φ_ℓ(k) f_ℓ(k)`, `N = (2ℓ + 1) a_ℓ i^ℓ`. -/
theorem jostFunctionL_eq_neg_one_sub_integral (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    jostFunctionL ℓ R V k = -1 -
      (∫ s in (0 : ℝ)..R, V s * regularSolutionL ℓ R V k s * riccatiHankel ℓ k s) /
        ((2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ) := by
  sorry

/-- **QA-07.17 · Green-function Volterra equation for the `ℓ`-wave regular solution.** For
`R > 0`, `V` continuous on `[0, R]`, `k ≠ 0` and `0 < r ≤ R`,
`φ_ℓ(k, r) = φ_ℓ⁰(k, r) + ∫₀ʳ G(r, s) V(s) φ_ℓ(k, s) ds` with the free regular solution
`freeRegularSolutionL` and the free Green function `freeGreenL`. -/
theorem regularSolutionL_volterra (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (hk : k ≠ 0) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    regularSolutionL ℓ R V k r = freeRegularSolutionL ℓ k r +
      ∫ s in (0 : ℝ)..r, freeGreenL ℓ k r s * V s * regularSolutionL ℓ R V k s := by
  sorry

/-- **`k`-uniform bound on the `ℓ`-wave regular solution (`ℓ ≥ 1`).** For `R > 0` and
`V` continuous on `[0, R]` there are constants `C`, `K₀ > 0` such that for `Im k ≥ 0`,
`‖k‖ ≥ K₀` and `0 < s ≤ R`, `‖φ_ℓ(k, s)‖ (‖k‖ + 1/s)^ℓ ≤ (C/‖k‖) e^{Im k · s}`. -/
theorem regularSolutionL_norm_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) :
    ∃ C K₀ : ℝ, 0 < K₀ ∧ ∀ k : ℂ, 0 ≤ k.im → K₀ ≤ ‖k‖ → ∀ s ∈ Ioc 0 R,
      ‖regularSolutionL ℓ R V k s‖ * (‖k‖ + 1 / s) ^ ℓ ≤ C / ‖k‖ * Real.exp (k.im * s) := by
  sorry

/-- **QA-07.18 · High-energy rate for the `ℓ`-wave Jost function (`ℓ ≥ 1`).** There are
constants `C`, `K₀` such that `‖F_ℓ(k) + 1‖ ≤ C / ‖k‖` for `Im k ≥ 0` and `‖k‖ ≥ K₀`. -/
theorem jostFunctionL_add_one_norm_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) :
    ∃ C K₀ : ℝ, 0 < K₀ ∧ ∀ k : ℂ, 0 ≤ k.im → K₀ ≤ ‖k‖ →
      ‖jostFunctionL ℓ R V k + 1‖ ≤ C / ‖k‖ := by
  sorry

/-- **QA-07.19 · High-energy limit of the `ℓ`-wave Jost function (`ℓ ≥ 1`).** `F_ℓ(k) → -1` as
`|k| → ∞` within the closed upper half-plane. -/
theorem jostFunctionL_tendsto_neg_one (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) :
    Tendsto (jostFunctionL ℓ R V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)) := by
  sorry

/-- **QA-07.20 · Levinson's theorem for every partial wave `ℓ ≥ 1` and a compactly supported
potential.** For `ℓ ≥ 1`, `R > 0` and a real potential continuous on `[0, R]`, every continuous
argument `θ` of the `ℓ`-wave Jost function on `(0, ∞)` has limits at `0+` and `+∞`, and
`θ(∞) - θ(0+) = π · #{k : Im k ≥ 0, F_ℓ(k) = 0}`: the number of bound states, a zero-energy state
counting as one. No property of `F_ℓ` is assumed. -/
theorem jostFunctionL_levinson_unconditional (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ)
    (hR : 0 < R) (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunctionL ℓ R V k = ‖jostFunctionL ℓ R V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * (Set.ncard {k : ℂ | 0 ≤ k.im ∧ jostFunctionL ℓ R V k = 0} : ℝ) := by
  sorry

end Coelestis.AdvancedQuantum
