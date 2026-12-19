import CoelestisStatements.AdvancedQuantum.CompactSupportRegularSolution

/-!
# QA-07 · Zeros of the Jost function in the upper half-plane are finitely many bound states

**Theory.** For the s-wave radial Schrödinger equation `-φ'' + V φ = k² φ` with a real potential
supported in `[0, R]`, let `F(k) = W(φ, e^{ikr})(R)` be the Jost function of QA-43
(`jostFunction`). Every zero of `F` in the open upper half-plane lies on the positive imaginary
axis, `k = iκ` with `κ > 0`, its binding energy is bounded by the depth of the potential
(`κ² < M` whenever `-V ≤ M` on `[0, R]`), and there are only finitely many such zeros. These are
the bound states that Levinson's theorem counts.

**Setting and assumptions.** As in `CompactSupportRegularSolution`: `0 ≤ R`, `V : ℝ → ℂ`
continuous on `[0, R]` and real there (`(V r).im = 0`); for the energy bound, a real `M` with
`-(V r).re ≤ M` on `[0, R]`. Values of `V` outside `[0, R]` are not used.

**Proof sketch.** At a zero of `F` the edge data satisfy `φ'(R) = ik φ(R)`. With `G = conj φ · φ'`
one has `G(0) = 0` and `G' = |φ'|² + (V - k²)|φ|²` (computed for the clamped potential on all of
`ℝ`, where `V` is real and bounded below by `-M` everywhere).
* `Re k · Im G` has derivative `-2 (Re k)² Im k |φ|² ≤ 0`, so it is antitone; its value at `R` is
  `(Re k)² |φ(R)|² ≥ 0`. Hence `Re k = 0` or `φ(R) = 0`.
* With `k = iκ`, `Re G` has derivative `|φ'|² + (V + κ²)|φ|²`, which is `≥ 0` if `κ² ≥ M`; then
  `Re G(R) = -κ |φ(R)|² ≥ 0` forces `φ(R) = 0`.
* `φ(R) = 0` together with `φ'(R) = ik φ(R) = 0` contradicts `φ'(0) = 1` by uniqueness for the
  linear first-order system (`ODE_solution_unique_univ`).
* Finiteness: the zeros lie in a closed ball; if infinitely many, they accumulate, and the entire
  function `F` vanishes identically by the identity theorem, contradicting `F(1) ≠ 0`
  (`jostFunction_ne_zero_of_real`). Accumulation at `k = 0` is excluded by the same argument, so
  no assumption on `F(0)` is needed.

**Results.**
* `jostFunction_upper_zero_re_eq_zero`: a zero with `Im k > 0` has `Re k = 0`.
* `jostFunction_upper_zero_im_sq_lt`: such a zero has `(Im k)² < M`.
* `jostFunction_upper_zero_eq`: such a zero is `k = iκ` with `0 < κ` and `κ² < M`.
* `jostFunction_no_upper_zero_of_nonneg`: no such zero when `V ≥ 0` on `[0, R]`.
* `jostFunction_upper_zeros_finite`: the set `{k | 0 < Im k ∧ F k = 0}` is finite.

**Not covered.** The phase shift and the argument-principle / winding-number count that is
Levinson's theorem itself; large-`|k|` asymptotics of `F`; the threshold (half-bound) case
`F(0) = 0`; simplicity of the zeros; potentials that are not compactly supported; higher partial
waves.

Catalogue: partial QA-07, built on QA-43.
-/

set_option autoImplicit false

open Set Complex Filter Topology ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-- A zero of the Jost function in the open upper half-plane lies on the imaginary axis. -/
theorem jostFunction_upper_zero_re_eq_zero (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℂ)
    (hk : 0 < k.im) (hF : jostFunction R V k = 0) : k.re = 0 := by
  sorry

/-- A zero of the Jost function in the open upper half-plane has `(Im k)² < M` whenever
`-V ≤ M` on `[0, R]`. -/
theorem jostFunction_upper_zero_im_sq_lt (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (M : ℝ)
    (hM : ∀ r ∈ Icc 0 R, -(V r).re ≤ M) (k : ℂ) (hk : 0 < k.im)
    (hF : jostFunction R V k = 0) : k.im ^ 2 < M := by
  sorry

/-- Every zero of the Jost function in the open upper half-plane is `k = iκ` with `0 < κ` and
`κ² < M`, for any `M` with `-V ≤ M` on `[0, R]`. -/
theorem jostFunction_upper_zero_eq (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (M : ℝ)
    (hM : ∀ r ∈ Icc 0 R, -(V r).re ≤ M) (k : ℂ) (hk : 0 < k.im)
    (hF : jostFunction R V k = 0) : ∃ κ : ℝ, 0 < κ ∧ κ ^ 2 < M ∧ k = I * κ := by
  sorry

/-- A nonnegative potential has no zero of the Jost function in the open upper half-plane. -/
theorem jostFunction_no_upper_zero_of_nonneg (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0)
    (hpos : ∀ r ∈ Icc 0 R, 0 ≤ (V r).re) (k : ℂ) (hk : 0 < k.im) :
    jostFunction R V k ≠ 0 := by
  sorry

/-- The zeros of the Jost function in the open upper half-plane are finitely many. -/
theorem jostFunction_upper_zeros_finite (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) :
    Set.Finite {k : ℂ | 0 < k.im ∧ jostFunction R V k = 0} := by
  sorry

end Coelestis.AdvancedQuantum
