import CoelestisStatements.AdvancedQuantum.CompactSupportRegularSolution
import CoelestisStatements.AdvancedQuantum.LevinsonThresholdOrder

/-!
# QA-07 · The `ℓ = 1` Jost function for a compactly supported potential

**Theory.** For the `p`-wave (`ℓ = 1`) radial Schrödinger equation
`-φ'' + (2/r² + V) φ = k² φ` with a potential supported in `[0, R]`, the regular solution
`φ₁ ~ r²`, the outgoing exterior solution `f₁ = e^{ikr}(k + i/r)` and the Jost function
`F₁(k) = W(φ₁, f₁)(R)/(3i)` (normalised to `-1` for `V = 0`) supply the analytic input of
Levinson's theorem for higher partial waves. This module constructs them and proves the hypotheses
of the counting step `levinson_count_even_threshold` (QA-07.7) that do not involve large `|k|` or
the upper-half-plane zeros.

**Setting and assumptions.** `0 < R` (or `0 ≤ R` where stated); `V : ℝ → ℂ` continuous on
`[0, R]` and, where stated, real there (`(V r).im = 0`). Values of `V` outside `[0, R]` are not
used (the construction uses `clampedPotential R V`).

**Construction.** Writing `φ₁ = r² w`, the singular equation becomes the bounded Volterra equation
`w(r) = 1 + r² ∫₀¹ (t - t⁴)/3 · (V(rt) - k²) w(rt) dt` on `[0, R]`, solved by a Picard series with
terms bounded by `((M + |k|²) r²)ⁿ / n!`. Each term is jointly continuous and holomorphic in
`E = k²`, so `w` is too. The substitution `s = rt` gives
`w = 1 + (1/3)∫₀ʳ s h - (1/(3r³))∫₀ʳ s⁴ h` with `h = (V - k²) w`, from which `w' = r⁻⁴∫₀ʳ s⁴ h`
and the `ℓ = 1` equation for `φ₁` follow on `(0, R]`.

**Results.** `regularSolution1_reduced_volterra` existence and `regularSolution1_reduced_unique` uniqueness for the Volterra equation; `regularSolution1_ode` the
radial equation; `regularSolution1_origin` `φ₁ ~ r²` at the origin; `regularSolution1_differentiable` analyticity in `k`; `exteriorSolution1_ode` the
exterior solution; `jostFunction1_differentiable` `F₁` entire; `jostFunction1_conj` reflection symmetry; `jostFunction1_threshold` threshold:
`F₁'(0) = 0`, `F₁(0) = 0` iff the zero-energy solution matches `c/r`, and then the zero at `k = 0`
has order exactly two; `jostFunction1_ne_zero_of_pos` no zeros on the positive real axis; `jostFunction1_levinson` the Levinson count
`θ(∞) - θ(0+) = π · #{Im k ≥ 0, F₁(k) = 0}` from QA-07.7, with the remaining hypotheses explicit.

**Proof of the exact threshold order.** With `a = φ₁(0, R)`, `F₁(0) = 0` means `φ₁'(0, R) = -a/R`.
The energy Wronskian `W(φ_{E₁}, φ_{E₂})(R) = (E₁ - E₂)∫₀ᴿ φ_{E₁}φ_{E₂}` (boundary term at `0`
vanishes because `φ ~ r²`) gives the exact decomposition
`F₁(k)/k² = J(k²)/(3Ra) + (a/3)e^{ikR} + O(k²)`, `J(E) = ∫₀ᴿ φ₀ φ_E`, hence
`G(0) = (∫₀ᴿ φ₀² + R a²)/(3Ra)`, a positive real over a nonzero real. `a ≠ 0` and the absence of
real zeros follow from the same Wronskian: `φ_E(R) = φ_E'(R) = 0` for real `E` would force
`∫₀ᴿ φ_E² = 0`, impossible because `φ_E/r² → 1`.

**Not covered.** The high-energy limit `F₁ → -1` in the closed upper half-plane; finiteness and
simplicity of the zeros in the open upper half-plane (and that they lie on the imaginary axis);
general `ℓ ≥ 2`; potentials without compact support. These remain explicit hypotheses of
`jostFunction1_levinson`.

Catalogue: partial QA-07 (unnumbered `jostFunction1_threshold`). Statement file (proofs are `sorry`). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Coelestis.AdvancedQuantum


/-- Kernel of the rescaled `ℓ = 1` Volterra equation, `(t - t⁴)/3`. -/
noncomputable def pw1Kernel (t : ℝ) : ℂ := (((t - t ^ 4) / 3 : ℝ) : ℂ)

/-- Picard terms of `w(r) = 1 + r² ∫₀¹ (t - t⁴)/3 · (W(rt) - E) w(rt) dt`. -/
noncomputable def pw1Term (W : ℝ → ℂ) : ℕ → ℂ → ℝ → ℂ
  | 0 => fun _ _ => 1
  | n + 1 => fun E r => (r : ℂ) ^ 2 *
      ∫ t in (0 : ℝ)..1, pw1Kernel t * ((W (r * t) - E) * pw1Term W n E (r * t))

/-- The reduced regular solution `w = φ / r²` of the `ℓ = 1` equation. -/
noncomputable def pw1Reduced (W : ℝ → ℂ) (E : ℂ) (r : ℝ) : ℂ :=
  ∑' n, pw1Term W n E r

/-- `∂ᵣ w(r) = r ∫₀¹ t⁴ (W(rt) - E) w(rt) dt`. -/
noncomputable def pw1ReducedDeriv (W : ℝ → ℂ) (E : ℂ) (r : ℝ) : ℂ :=
  (r : ℂ) * ∫ t in (0 : ℝ)..1, ((t ^ 4 : ℝ) : ℂ) * ((W (r * t) - E) * pw1Reduced W E (r * t))

/-! ### Contract definitions for the regular, exterior and Jost functions -/

/-- The `ℓ = 1` regular solution `φ₁(k, r) = r² w(k², r)`. -/
noncomputable def regularSolution1 (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) : ℂ :=
  (r : ℂ) ^ 2 * pw1Reduced (clampedPotential R V) (k ^ 2) r

/-- Its radial derivative `∂ᵣ φ₁ = 2 r w + r² ∂ᵣ w`. -/
noncomputable def regularSolution1Deriv (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) : ℂ :=
  2 * (r : ℂ) * pw1Reduced (clampedPotential R V) (k ^ 2) r +
    (r : ℂ) ^ 2 * pw1ReducedDeriv (clampedPotential R V) (k ^ 2) r

/-- The outgoing `ℓ = 1` exterior solution `e^{ikr} (k + i/r)`. -/
noncomputable def exteriorSolution1 (k : ℂ) (r : ℝ) : ℂ :=
  exp (I * k * r) * (k + I / r)

/-- Its radial derivative `e^{ikr} (i k² - k/r - i/r²)`. -/
noncomputable def exteriorSolution1Deriv (k : ℂ) (r : ℝ) : ℂ :=
  exp (I * k * r) * (I * k ^ 2 - k / r - I / r ^ 2)

/-- The `ℓ = 1` Jost function `F₁(k) = W(φ₁, f₁)(R) / (3i)`, normalised so that it is `-1` for
`V = 0`. -/
noncomputable def jostFunction1 (R : ℝ) (V : ℝ → ℂ) (k : ℂ) : ℂ :=
  (regularSolution1 R V k R * exteriorSolution1Deriv k R -
    regularSolution1Deriv R V k R * exteriorSolution1 k R) / (3 * I)

/-- **Existence for the `ℓ = 1` Volterra equation.** For a potential continuous on
`[0, R]`, the reduced regular solution `w = φ₁ / r²` satisfies `w(0) = 1` and, on `[0, R]`,
`w(r) = 1 + r² ∫₀¹ (t - t⁴)/3 · (V(rt) - k²) w(rt) dt`. -/
theorem regularSolution1_reduced_volterra (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    pw1Reduced (clampedPotential R V) (k ^ 2) 0 = 1 ∧
      ∀ r ∈ Icc 0 R, pw1Reduced (clampedPotential R V) (k ^ 2) r = 1 + (r : ℂ) ^ 2 *
        ∫ t in (0 : ℝ)..1, pw1Kernel t * ((V (r * t) - k ^ 2) *
          pw1Reduced (clampedPotential R V) (k ^ 2) (r * t)) := by
  sorry

/-- **Uniqueness for the `ℓ = 1` Volterra equation.** Any function continuous on
`[0, R]` that satisfies the Volterra equation of `regularSolution1_reduced_volterra` there is the reduced regular solution. -/
theorem regularSolution1_reduced_unique (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (u : ℝ → ℂ) (hu : ContinuousOn u (Icc 0 R))
    (hvol : ∀ r ∈ Icc 0 R, u r = 1 + (r : ℂ) ^ 2 *
      ∫ t in (0 : ℝ)..1, pw1Kernel t * ((V (r * t) - k ^ 2) * u (r * t))) :
    ∀ r ∈ Icc 0 R, u r = pw1Reduced (clampedPotential R V) (k ^ 2) r := by
  sorry

/-- **The `ℓ = 1` radial equation.** On `(0, R]` the regular solution solves
`φ₁'' = (2/r² + V - k²) φ₁`, with `regularSolution1Deriv` its derivative. -/
theorem regularSolution1_ode (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    HasDerivAt (regularSolution1 R V k) (regularSolution1Deriv R V k r) r ∧
      HasDerivAt (regularSolution1Deriv R V k)
        ((2 / (r : ℂ) ^ 2 + V r - k ^ 2) * regularSolution1 R V k r) r := by
  sorry

/-- **Behaviour at the origin.** `φ₁(0) = φ₁'(0) = 0`, `φ₁(r)/r² → 1` and
`φ₁'(r)/r → 2` as `r → 0`: the regular solution behaves like `r²`. -/
theorem regularSolution1_origin (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    regularSolution1 R V k 0 = 0 ∧ regularSolution1Deriv R V k 0 = 0 ∧
      Tendsto (fun r : ℝ => regularSolution1 R V k r / (r : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 1) ∧
      Tendsto (fun r : ℝ => regularSolution1Deriv R V k r / (r : ℂ)) (𝓝[≠] 0) (𝓝 2) := by
  sorry

/-- **Analyticity in `k`.** For each `r`, `φ₁(k, r)` and `∂ᵣ φ₁(k, r)` are entire in
`k`, and both are jointly continuous in `(k, r)`. -/
theorem regularSolution1_differentiable (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (r : ℝ) :
    Differentiable ℂ (fun k => regularSolution1 R V k r) ∧
      Differentiable ℂ (fun k => regularSolution1Deriv R V k r) ∧
      Continuous (fun p : ℂ × ℝ => regularSolution1 R V p.1 p.2) ∧
      Continuous (fun p : ℂ × ℝ => regularSolution1Deriv R V p.1 p.2) := by
  sorry

/-- **The `ℓ = 1` exterior solution.** For `r ≠ 0`, `f₁(k, r) = e^{ikr}(k + i/r)`
solves the free `ℓ = 1` equation `f₁'' = (2/r² - k²) f₁`. -/
theorem exteriorSolution1_ode (k : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (exteriorSolution1 k) (exteriorSolution1Deriv k r) r ∧
      HasDerivAt (exteriorSolution1Deriv k) ((2 / (r : ℂ) ^ 2 - k ^ 2) * exteriorSolution1 k r) r := by
  sorry

/-- **The `ℓ = 1` Jost function is entire.** For `R > 0` and `V` continuous on
`[0, R]`, `F₁` is entire. -/
theorem jostFunction1_differentiable (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) : Differentiable ℂ (jostFunction1 R V) := by
  sorry

/-- **Reflection symmetry.** For `R > 0` and a real potential continuous on `[0, R]`,
`F₁(-k̄) = conj F₁(k)`; on the real axis `F₁(-k) = conj F₁(k)`. -/
theorem jostFunction1_conj (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℂ) :
    jostFunction1 R V (-conj k) = conj (jostFunction1 R V k) := by
  sorry

/-- **Threshold behaviour of the `ℓ = 1` Jost function.** For `R > 0` and a real
potential continuous on `[0, R]`: `F₁'(0) = 0`; `F₁(0) = 0` exactly when the zero-energy regular
solution matches the decaying exterior solution `c/r` at `R`; and then `F₁` has a zero of order
exactly two at `k = 0`: `F₁ = k² G` with `G` entire and `G(0) ≠ 0`. -/
theorem jostFunction1_threshold (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) :
    HasDerivAt (jostFunction1 R V) 0 0 ∧
      (jostFunction1 R V 0 = 0 ↔
        regularSolution1 R V 0 R + R * regularSolution1Deriv R V 0 R = 0) ∧
      (jostFunction1 R V 0 = 0 → ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
        (∀ k, jostFunction1 R V k = k ^ 2 * G k) ∧ G 0 ≠ 0) := by
  sorry

/-- **No zeros on the positive real axis.** For `R > 0`, a real potential continuous
on `[0, R]` and real `k > 0`, `F₁(k) ≠ 0`. -/
theorem jostFunction1_ne_zero_of_pos (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) {k : ℝ}
    (hk : 0 < k) : jostFunction1 R V k ≠ 0 := by
  sorry

/-- **Levinson's theorem for `ℓ = 1`, compact support, conditional form.** For
`R > 0` and a real potential continuous on `[0, R]`, assume the remaining Jost-function
properties: `F₁ → -1` at infinity in the closed upper half-plane, finitely many zeros in the open
upper half-plane, all simple. Then any continuous argument `θ` of `F₁` on `(0, ∞)` satisfies
`θ(∞) - θ(0+) = π · #{k : Im k ≥ 0, F₁(k) = 0}`; a zero-energy state counts as a bound state.
Entireness, reflection symmetry, absence of positive real zeros and the threshold order (0 or 2)
are proved here (`jostFunction1_threshold`) and are not hypotheses. -/
theorem jostFunction1_levinson (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0)
    (hlim : Tendsto (jostFunction1 R V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im})
      (𝓝 (-1)))
    (hfin : Set.Finite {k : ℂ | 0 < k.im ∧ jostFunction1 R V k = 0})
    (hsimple : ∀ k : ℂ, 0 < k.im → jostFunction1 R V k = 0 → deriv (jostFunction1 R V) k ≠ 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunction1 R V k = ‖jostFunction1 R V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * (Set.ncard {k : ℂ | 0 ≤ k.im ∧ jostFunction1 R V k = 0} : ℝ) := by
  sorry

end Coelestis.AdvancedQuantum
