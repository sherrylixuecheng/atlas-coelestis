import CoelestisStatements.AdvancedQuantum.JostExponentialDecayLevinson

/-!
# QA-07 · Levinson's theorem for short-range s-wave potentials (`∫ r|V| < ∞`)

**Theory.** For the s-wave radial equation `-φ'' + V φ = k² φ` on `[0, ∞)` with a potential that
is only short-range, `∫₀^∞ r |V(r)| dr < ∞` (no exponential decay), let
`F = jostFunctionInf V` be the limit of the cut-off Jost functions (`JostExponentialDecay`,
normalised so that the free Jost function is `-1`). Then:
* the limit exists on the closed upper half-plane, uniformly there, with the rate
  `|F - F_R| ≤ e^P (P - ∫₀ᴿ r|V|)`, `P = ∫₀^∞ r|V|`;
* `F` is continuous on `Im k ≥ 0`, holomorphic on `Im k > 0`, and `F → -1` at high energy;
* for real `V`: `F(-k̄) = conj F(k)`, `|F(k)|² ≥ exp(-(∫₀¹|V| + P)/|k|)` for real `k ≠ 0`,
  every zero with `Im k > 0` is `iκ` (and `κ² ≤ M` for any `M ≥ -V`), and it is simple;
* at a zero `iκ`, `κ > 0`, the regular solution decays like `e^{-κ r}` uniformly in the cut-off
  (complex `V` allowed);
* **non-exceptional case** `F(0) ≠ 0`: finitely many zeros in the closed upper half-plane, and
  **Levinson's theorem** `θ(∞) - θ(0+) = π N` for any continuous argument `θ` of `F` on `(0, ∞)`.

**Setting and assumptions** (explicit hypotheses): `V : ℝ → ℂ` continuous on `[0, ∞)`,
`IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)`; `Im V = 0` where stated; `F(0) ≠ 0` for the
finiteness and the count. s-wave only.

**Proof sketch.**
* Gronwall (`regularSolution_norm_le_gronwall`) gives `|φ_R(k, s)| ≤ s e^{Im k s} e^P` for every cut-off, so
  `|F_{R'} - F_R| = |∫_R^{R'} e^{iks} V φ| ≤ e^P ∫_R^{R'} s|V|` on `Im k ≥ 0`: uniform Cauchy
  estimate. Continuity, holomorphy, the high-energy limit, the reflection symmetry and the
  real-axis energy bound (`jostFunction_norm_sq_ge`) pass to the uniform limit.
* A second Gronwall bound with the kernel `|sin(k x)/k| ≤ e^{|Im k| x}/|k|` gives
  `|φ(k, s)| ≤ e^{|Im k| s} |k|⁻¹ exp(∫₀ˢ|V|/|k|)`, with no factor `s`.
* Decay at `F(iκ) = 0`: write `2κ φ = (φ' + κφ) + (κφ - φ')`, with `φ' + κφ = -e^{κs} F_s(iκ)`,
  `F_s(iκ) = ∫_s^∞ e^{-κt} V φ`, and `((κφ - φ') e^{κs})' = -e^{κs} V φ`. In the weight
  `w_R(s) = e^{κ|s-R| - κR}` (log-Lipschitz with constant `κ`) a bound `|φ| ≤ M w_R` beyond a
  point `r₁` with `∫_{r₁}^∞ r|V| ≤ κ/2` improves to `|φ| ≤ (D + M/2) w_R`; iterating from the
  a priori bound and taking `R = s` gives `|φ(s)| ≤ 2D e^{-κs}`.
* Simplicity: the derivative identity (`jostFunction_deriv_identity`) at `iκ`, with the decay,
  `R e^{2κR} |F_R(iκ)| ≤ A ∫_R^∞ r|V| → 0`, and the Cauchy estimate for `∂ₖφ(R)` on a circle of
  radius `1/R` (bounded by `c R e^{κR}`), forces `∫₀ᴿ φ² → 0`; but `∫₀¹ φ² > 0`.
* Zeros on the imaginary axis: Hurwitz on a small disc inside the open upper half-plane, where the
  convergence is uniform, plus QA-44 for the cut-offs.
* Finiteness when `F(0) ≠ 0`: the zeros lie in a compact set; an accumulation point is a zero
  (continuity on the closed half-plane); it is not real (no real zeros, `F(0) ≠ 0`) and not in the
  open half-plane (identity theorem).
* Count: the round-2 winding argument (`JostLevinson`), copied here with differentiability required
  only at the zeros (all in the open half-plane) and continuity on the closed half-plane.

**Not covered.** The exceptional case `F(0) = 0` (threshold behaviour `F(k) ~ c k`, finiteness of
the bound states and the `π/2` term; for `∫ r|V| < ∞` this needs the small-`k` analysis of the
Jost solution, Aktosun–Klaus–Weder arXiv:1105.1794 §6 [UNVERIFIED locations]), Bargmann's bound,
higher partial waves, the Jost solution `f(k, r)` itself.

Catalogue: QA-07.32–QA-07.40 (drafts). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology Metric
open scoped Real Interval ComplexConjugate

namespace Coelestis.AdvancedQuantum
/-- Gronwall bound with the kernel `|sin(k x)/k| ≤ e^{|Im k| x}/|k|`: for `k ≠ 0`,
`|φ(k, r)| ≤ e^{|Im k| r} |k|⁻¹ exp((∫₀ʳ |V|)/|k|)` on `[0, R]`. -/
theorem regularSolution_norm_le_inv_norm (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (hk : k ≠ 0) (r : ℝ) (hr : r ∈ Icc 0 R) :
    ‖regularSolution R V k r‖ ≤
      Real.exp (|k.im| * r) / ‖k‖ * Real.exp ((∫ s in (0 : ℝ)..r, ‖V s‖) / ‖k‖) := by
  sorry

/-- **Uniform Cauchy estimate.** For `∫₀^∞ r|V| < ∞`, `Im k ≥ 0` and `0 ≤ R ≤ R'`,
`|F_{R'}(k) - F_R(k)| ≤ e^P (P - ∫₀ᴿ r|V|)` with `P = ∫₀^∞ r|V|`. -/
theorem jostFunction_sub_norm_le_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) (k : ℂ) (hk : 0 ≤ k.im) {R R' : ℝ}
    (hR : 0 ≤ R) (hRR : R ≤ R') :
    ‖jostFunction R' V k - jostFunction R V k‖ ≤
      Real.exp (∫ s in Ioi (0 : ℝ), s * ‖V s‖) *
        ((∫ s in Ioi (0 : ℝ), s * ‖V s‖) - ∫ s in (0 : ℝ)..R, s * ‖V s‖) := by
  sorry

/-- **Existence of the Jost function for `∫ r|V| < ∞`.** For `Im k ≥ 0`, `F_R(k) → F(k)` and
`|F(k) - F_R(k)| ≤ e^P (P - ∫₀ᴿ r|V|)`. -/
theorem jostFunctionInf_tendsto_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) (k : ℂ) (hk : 0 ≤ k.im) :
    Tendsto (fun R : ℝ => jostFunction R V k) atTop (𝓝 (jostFunctionInf V k)) ∧
      ∀ R, 0 ≤ R → ‖jostFunctionInf V k - jostFunction R V k‖ ≤
        Real.exp (∫ s in Ioi (0 : ℝ), s * ‖V s‖) *
          ((∫ s in Ioi (0 : ℝ), s * ‖V s‖) - ∫ s in (0 : ℝ)..R, s * ‖V s‖) := by
  sorry

/-- The cut-off Jost functions converge uniformly on the closed upper half-plane. -/
theorem jostFunctionInf_tendstoUniformlyOn_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) :
    TendstoUniformlyOn (fun R : ℝ => jostFunction R V) (jostFunctionInf V) atTop
      {k : ℂ | 0 ≤ k.im} := by
  sorry

/-- **Analytic structure.** For `∫ r|V| < ∞` the Jost function is continuous on the closed upper
half-plane and holomorphic (hence analytic) on the open upper half-plane. -/
theorem jostFunctionInf_continuousOn_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) :
    ContinuousOn (jostFunctionInf V) {k : ℂ | 0 ≤ k.im} ∧
      DifferentiableOn ℂ (jostFunctionInf V) {k : ℂ | 0 < k.im} ∧
        AnalyticOnNhd ℂ (jostFunctionInf V) {k : ℂ | 0 < k.im} := by
  sorry

/-- **High-energy limit** for `∫ r|V| < ∞`: `F(k) → -1` as `|k| → ∞` in `Im k ≥ 0`. -/
theorem jostFunctionInf_tendsto_neg_one_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) :
    Tendsto (jostFunctionInf V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)) := by
  sorry

/-- Reflection symmetry for a real potential with `∫ r|V| < ∞`: `F(-k̄) = conj F(k)` on the
closed upper half-plane. -/
theorem jostFunctionInf_conj_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (k : ℂ) (hk : 0 ≤ k.im) :
    jostFunctionInf V (-conj k) = conj (jostFunctionInf V k) := by
  sorry

/-- **No real zeros** for a real potential with `∫ r|V| < ∞`: for real `k ≠ 0`,
`|F(k)|² ≥ exp(-(∫₀¹|V| + ∫₀^∞ r|V|)/|k|) > 0`. -/
theorem jostFunctionInf_ne_zero_of_real_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (k : ℝ) (hk : k ≠ 0) :
    Real.exp (-(((∫ s in (0 : ℝ)..1, ‖V s‖) + ∫ s in Ioi (0 : ℝ), s * ‖V s‖) / |k|)) ≤
        ‖jostFunctionInf V k‖ ^ 2 ∧ jostFunctionInf V k ≠ 0 := by
  sorry

/-- **Bound states on the imaginary axis** for a real potential with `∫ r|V| < ∞`: every zero `k`
of the Jost function with `Im k > 0` has `Re k = 0`, and `(Im k)² ≤ M` for every `M ≥ -V` on
`[0, ∞)` (no such `M` need exist, since `V` need not be bounded below). -/
theorem jostFunctionInf_upper_zero_eq_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (k : ℂ) (hk : 0 < k.im)
    (hZero : jostFunctionInf V k = 0) :
    k.re = 0 ∧ ∀ M : ℝ, (∀ r, 0 ≤ r → -(V r).re ≤ M) → k.im ^ 2 ≤ M := by
  sorry

/-- **Decay at a bound-state zero** for `∫ r|V| < ∞` (complex `V` allowed): if `F(iκ) = 0` with
`κ > 0`, the regular solution of every cut-off obeys `|φ(iκ, s)| ≤ A e^{-κ s}` on `[0, R]`, with
`A` independent of `R`. -/
theorem regularSolution_bound_state_decay_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) {κ : ℝ} (hκ : 0 < κ)
    (hZero : jostFunctionInf V (I * κ) = 0) :
    ∃ A : ℝ, ∀ R s, 0 ≤ s → s ≤ R →
      ‖regularSolution R V (I * κ) s‖ ≤ A * Real.exp (-(κ * s)) := by
  sorry

/-- **Bound states are simple zeros** for a real potential with `∫ r|V| < ∞`: a zero of the Jost
function at `k = iκ`, `κ > 0`, has `F'(iκ) ≠ 0`. -/
theorem jostFunctionInf_bound_state_simple_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (κ : ℝ) (hκ : 0 < κ)
    (hZero : jostFunctionInf V (I * κ) = 0) :
    deriv (jostFunctionInf V) (I * κ) ≠ 0 := by
  sorry

/-- **Finitely many zeros (non-exceptional case).** For a real potential with `∫ r|V| < ∞` and
`F(0) ≠ 0`, the Jost function has finitely many zeros in the closed upper half-plane. -/
theorem jostFunctionInf_zeros_finite_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (h0 : jostFunctionInf V 0 ≠ 0) :
    Set.Finite {k : ℂ | 0 ≤ k.im ∧ jostFunctionInf V k = 0} := by
  sorry

/-- A continuous argument of the Jost function on `(0, ∞)` exists (real potential with
`∫ r|V| < ∞`). -/
theorem jostFunctionInf_continuous_arg_exists_shortRange (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioi 0) ∧
      ∀ k : ℝ, 0 < k → jostFunctionInf V k = ‖jostFunctionInf V k‖ * exp (θ k * I) := by
  sorry

/-- **Levinson's theorem for short-range potentials, non-exceptional case.** For a real potential
continuous on `[0, ∞)` with `∫₀^∞ r|V(r)| dr < ∞` (s-wave) and `F(0) ≠ 0`, any continuous
argument `θ` of the Jost function on `(0, ∞)` has limits at `0+` and `+∞`, and
`θ(∞) - θ(0+) = π N`, with `N` the number of zeros of `F` in the open upper half-plane (bound
states). With the phase shift `δ = -θ` this is `δ(0) - δ(∞) = π N`. -/
theorem jostFunctionInf_levinson_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (h0 : jostFunctionInf V 0 ≠ 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunctionInf V k = ‖jostFunctionInf V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * (Set.ncard {k : ℂ | 0 < k.im ∧ jostFunctionInf V k = 0} : ℝ) := by
  sorry

end Coelestis.AdvancedQuantum
