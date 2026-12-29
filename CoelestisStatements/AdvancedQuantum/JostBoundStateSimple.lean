import CoelestisStatements.AdvancedQuantum.JostZeroFinite

/-!
# QA-07 · Zeros of the s-wave Jost function in the upper half-plane are simple

**Theory.** For the s-wave radial Schrödinger equation `-φ'' + V φ = k² φ` with a potential
supported in `[0, R]`, let `φ(k, r)` be the regular solution and `F(k) = W(φ, e^{ikr})(R)` the
Jost function of QA-43. The bound-state zeros of `F` in the open upper half-plane are simple:
`F'(iκ) ≠ 0`. This is the multiplicity input of Levinson's theorem: each bound state contributes
exactly one zero, hence exactly `π` to the phase count.

**Setting and assumptions.** As in `CompactSupportRegularSolution`: `0 ≤ R`, `V : ℝ → ℂ`
continuous on `[0, R]`. The energy Wronskian identity and the derivative formula hold for complex
`V` at every zero of `F`. Simplicity uses that `V` is real on `[0, R]` (`(V r).im = 0`).
Values of `V` outside `[0, R]` are not used.

**Proof sketch.**
* Energy Wronskian: for two regular solutions at momenta `k`, `q`,
  `(φ_k φ_q' - φ_k' φ_q)' = (k² - q²) φ_k φ_q` and the Wronskian vanishes at `r = 0`, so
  `φ_k(R) φ_q'(R) - φ_k'(R) φ_q(R) = (k² - q²) ∫₀ᴿ φ_k φ_q`.
* Differentiating in `k` at `k = q` (the slope `(k + q) ∫ φ_k φ_q` is continuous in `k`) gives
  `∂ₖφ(R) φ'(R) - ∂ₖφ'(R) φ(R) = 2q ∫₀ᴿ φ_q²`.
* At a zero, `φ'(R) = iq φ(R)` and `φ(R) ≠ 0`, so
  `F'(q) = e^{iqR} (i φ(R)² + 2q ∫₀ᴿ φ²) / φ(R)`.
* For `q = iκ` with `κ > 0` and real `V`, `φ(iκ, ·)` is real, so
  `i φ(R)² + 2q ∫ φ² = i (φ(R)² + 2κ ∫ φ²)` with `φ(R)² > 0`; hence `F'(iκ) ≠ 0`.
* By QA-44 every zero with `Im k > 0` has this form.

**Results.**
* `regularSolution_energy_wronskian`: the energy Wronskian identity at the edge.
* `jostFunction_zero_hasDerivAt`: the derivative of `F` at any zero (complex `V`).
* `jostFunction_bound_state_simple`: `F'(iκ) ≠ 0` at a zero with `κ > 0`, real `V`.
* `jostFunction_upper_zero_simple`: every zero of `F` with `Im k > 0` is simple, real `V`.

**Not covered.** The phase shift and the argument-principle / winding-number count that is
Levinson's theorem itself; large-`|k|` asymptotics of `F`; potentials that are not compactly
supported; higher partial waves. The threshold zero is QA-63; the derivative formula here
reduces to its value `i φ(0, R)` at `k = 0`.

Catalogue: partial QA-07, built on QA-43 and QA-44. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-- Energy Wronskian identity at the edge:
`φ_k(R) φ_q'(R) - φ_k'(R) φ_q(R) = (k² - q²) ∫₀ᴿ φ_k φ_q`. -/
theorem regularSolution_energy_wronskian (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k q : ℂ) :
    regularSolution R V k R * regularSolutionDeriv R V q R -
        regularSolutionDeriv R V k R * regularSolution R V q R =
      (k ^ 2 - q ^ 2) * ∫ r in (0 : ℝ)..R, regularSolution R V k r * regularSolution R V q r := by
  sorry

/-- At any zero `q` of the Jost function (complex potential),
`F'(q) = e^{iqR} (i φ(q, R)² + 2q ∫₀ᴿ φ(q, r)² dr) / φ(q, R)`. -/
theorem jostFunction_zero_hasDerivAt (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (q : ℂ) (hZero : jostFunction R V q = 0) :
    HasDerivAt (jostFunction R V)
      (exp (I * q * R) *
        (I * regularSolution R V q R ^ 2 +
          2 * q * ∫ r in (0 : ℝ)..R, regularSolution R V q r ^ 2) /
        regularSolution R V q R) q := by
  sorry

/-- For a real potential, a zero of the Jost function at `k = iκ` with `κ > 0` is simple. -/
theorem jostFunction_bound_state_simple (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (κ : ℝ)
    (hκ : 0 < κ) (hZero : jostFunction R V (I * κ) = 0) :
    deriv (jostFunction R V) (I * κ) ≠ 0 := by
  sorry

/-- For a real potential, every zero of the Jost function in the open upper half-plane is
simple. -/
theorem jostFunction_upper_zero_simple (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℂ)
    (hk : 0 < k.im) (hZero : jostFunction R V k = 0) :
    deriv (jostFunction R V) k ≠ 0 := by
  sorry

end Coelestis.AdvancedQuantum
