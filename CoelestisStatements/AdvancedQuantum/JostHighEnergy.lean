import CoelestisStatements.AdvancedQuantum.CompactSupportRegularSolution

/-!
# QA-07 · High-energy limit of the s-wave Jost function in the closed upper half-plane

**Theory.** For the s-wave radial Schrödinger equation `-φ'' + V φ = k² φ` with a potential
supported in `[0, R]`, let `F(k) = W(φ, e^{ikr})(R)` be the Jost function of QA-43. Then
`F(k) = -1 - ∫₀ᴿ e^{iks} V(s) φ(k, s) ds`, and `F(k) → -1` as `|k| → ∞` with `Im k ≥ 0`,
with the explicit rate `|F(k) + 1| ≤ 2BR/|k|` once `|k| ≥ 2BR`, where `B` bounds `|V|`.
In this convention the free Jost function is identically `-1`. This is the high-energy input
of Levinson's theorem: the argument of `F` returns to its free value at infinity.

**Setting and assumptions.** As in `CompactSupportRegularSolution`: `0 ≤ R`, `V : ℝ → ℂ`
continuous on `[0, R]` (complex values allowed). Values of `V` outside `[0, R]` are not used.

**Proof sketch.**
* `h(r) = e^{ikr}(ik φ(r) - φ'(r))` has `h' = -e^{ikr} V φ` and `h(0) = -1`, `h(R) = F(k)`.
* Variation of constants, from the derivative of `sin(k(r-s))/k · φ'(s) + cos(k(r-s)) φ(s)`:
  `φ(r) = sin(kr)/k + ∫₀ʳ sin(k(r-s))/k · V(s) φ(s) ds` for `k ≠ 0`.
* `|sin z| ≤ e^{|Im z|}`. With `y = Im k ≥ 0`, let `M` be the maximum of `e^{-yr}|φ(r)|` on
  `[0, R]`. The integral equation gives `M ≤ 1/|k| + RBM/|k|`, so `M ≤ 2/|k|` when
  `2BR ≤ |k|`. Then `|e^{iks} V φ| ≤ 2B/|k|` and `|F + 1| ≤ 2BR/|k|`.

**Results.**
* `jostFunction_eq_neg_one_sub_integral`: `F(k) = -1 - ∫₀ᴿ e^{iks} V φ`.
* `regularSolution_volterra`: the Volterra integral equation for `k ≠ 0`.
* `regularSolution_norm_le`: `|φ(k, r)| ≤ (2/|k|) e^{Im k · r}` for `Im k ≥ 0`, `|k| ≥ 2BR`.
* `jostFunction_add_one_norm_le`: `|F(k) + 1| ≤ 2BR/|k|` for `Im k ≥ 0`, `|k| ≥ 2BR`.
* `jostFunction_tendsto_neg_one`: `F → -1` along `|k| → ∞` within `Im k ≥ 0`.

**Not covered.** The phase shift and the argument-principle count; potentials without compact
support; higher partial waves.

Catalogue: partial QA-07, built on QA-43. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology
open scoped Interval

namespace Coelestis.AdvancedQuantum

/-- `F(k) = -1 - ∫₀ᴿ e^{iks} V(s) φ(k, s) ds`. -/
theorem jostFunction_eq_neg_one_sub_integral (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    jostFunction R V k =
      -1 - ∫ s in (0 : ℝ)..R, exp (I * k * s) * V s * regularSolution R V k s := by
  sorry

/-- Variation of constants: for `k ≠ 0` and `r ∈ [0, R]`,
`φ(k, r) = sin(kr)/k + ∫₀ʳ sin(k(r-s))/k · V(s) φ(k, s) ds`. -/
theorem regularSolution_volterra (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (hk : k ≠ 0) (r : ℝ) (hr : r ∈ Icc 0 R) :
    regularSolution R V k r = sin (k * r) / k +
      ∫ s in (0 : ℝ)..r, sin (k * ((r : ℂ) - (s : ℂ))) / k * V s * regularSolution R V k s := by
  sorry

/-- For `Im k ≥ 0` and `|k| ≥ 2BR`, `|φ(k, r)| ≤ (2/|k|) e^{Im k · r}` on `[0, R]`. -/
theorem regularSolution_norm_le (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (B : ℝ) (hB : ∀ r ∈ Icc 0 R, ‖V r‖ ≤ B) (k : ℂ)
    (hk : 0 ≤ k.im) (hk0 : k ≠ 0) (hkR : 2 * B * R ≤ ‖k‖) (r : ℝ) (hr : r ∈ Icc 0 R) :
    ‖regularSolution R V k r‖ ≤ 2 / ‖k‖ * Real.exp (k.im * r) := by
  sorry

/-- For `Im k ≥ 0` and `|k| ≥ 2BR`, `|F(k) + 1| ≤ 2BR/|k|`. -/
theorem jostFunction_add_one_norm_le (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (B : ℝ) (hB : ∀ r ∈ Icc 0 R, ‖V r‖ ≤ B) (k : ℂ)
    (hk : 0 ≤ k.im) (hk0 : k ≠ 0) (hkR : 2 * B * R ≤ ‖k‖) :
    ‖jostFunction R V k + 1‖ ≤ 2 * B * R / ‖k‖ := by
  sorry

/-- `F(k) → -1` as `|k| → ∞` within the closed upper half-plane. -/
theorem jostFunction_tendsto_neg_one (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) :
    Tendsto (jostFunction R V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)) := by
  sorry

end Coelestis.AdvancedQuantum
