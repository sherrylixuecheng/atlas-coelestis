import CoelestisStatements.AdvancedQuantum.JostPartialWaveOneZeros

/-!
# QA-07 · High-energy limit of the `ℓ = 1` Jost function and Levinson's theorem for `ℓ = 1`

**Theory.** For the `p`-wave radial equation `-φ'' + (2/r² + V) φ = k² φ` with a potential
supported in `[0, R]`, let `φ₁` be the regular solution (`φ₁ ~ r²`), `f₁(k, r) = e^{ikr}(k + i/r)`
the outgoing exterior solution and `F₁(k) = W(φ₁, f₁)(R)/(3i)` the Jost function of `jostFunction1_differentiable`
(normalised to `-1` for `V = 0`). Then `F₁(k) = -1 - (1/(3i))∫₀ᴿ V φ₁ f₁`, `φ₁` solves the
Green-function Volterra equation of the free `ℓ = 1` problem, `φ₁` obeys a bound uniform in
`Im k ≥ 0`, `|k|` large, and `F₁(k) → -1` as `|k| → ∞` in the closed upper half-plane, at the rate
`|F₁(k) + 1| ≤ 12 B R/|k|`. This was the last hypothesis of the `ℓ = 1` Levinson count `jostFunction1_levinson_of_tendsto`,
which therefore holds unconditionally (`jostFunction1_levinson_unconditional`).

**Setting and assumptions.** `R > 0`; `V : ℝ → ℂ` continuous on `[0, R]` (complex values allowed
up to `jostFunction1_tendsto_neg_one`), with `‖V‖ ≤ B` there where stated; real for `jostFunction1_levinson_unconditional`. Values of `V` outside
`[0, R]` are not used.

**Proof sketch.**
* For `κ² = k²`, `W(r) = W(φ₁(k), f₁(κ))(r)` has `W' = -V φ₁ f₁(κ)` on `(0, R]` and
  `W(0⁺) = -3i`, from `φ₁/r² → 1`, `φ₁'/r → 2` (`regularSolution1_origin`). The fundamental theorem of calculus
  with a limit at the endpoint gives `W(r) = -3i - ∫₀ʳ V φ₁ f₁(κ)`; at `r = R`, `κ = k` this is
  `jostFunction1_eq_neg_one_sub_integral`.
* `W(f₁(-k), f₁(k)) = -2ik³`, and at each point
  `-2ik³ φ₁ = W(φ₁, f₁(k)) f₁(-k) - W(φ₁, f₁(-k)) f₁(k)`. Inserting the identity for `κ = ±k`
  gives the Volterra equation `regularSolution1_volterra` with `G(r, s) = (f₁(-k,s) f₁(k,r) - f₁(k,s) f₁(-k,r))/(-2ik³)`
  and free solution `3(sin kr - kr cos kr)/(k³ r)`.
* `‖f₁(±k, s)‖ ≤ e^{±Im k · s}(‖k‖ + 1/s)`. For `s‖k‖ ≤ 1` the rescaled equation of `regularSolution1_reduced_volterra` gives
  `‖φ₁(s)‖ ≤ 3s²` once `B ≤ ‖k‖²`. For `s‖k‖ ≥ 1` let `M` be the maximum of `e^{-Im k · s}‖φ₁(s)‖`
  on `[1/‖k‖, R]`; the representation gives `M‖k‖² ≤ 6 + 2BR(6/‖k‖ + 2‖k‖M)`, so `M ≤ 15/‖k‖²`
  once `8BR ≤ ‖k‖`. Together, `‖φ₁(s)‖(‖k‖ + 1/s) ≤ (36/‖k‖) e^{Im k · s}` (`regularSolution1_norm_le`), hence
  `‖φ₁ f₁‖ ≤ 36/‖k‖` and `|F₁ + 1| ≤ 12BR/‖k‖` (`jostFunction1_add_one_norm_le`), and `F₁ → -1` (`jostFunction1_tendsto_neg_one`).

**Results.** `jostFunction1_eq_neg_one_sub_integral` integral representation of `F₁`; `regularSolution1_volterra` Green-function Volterra
equation; `regularSolution1_norm_le` `k`-uniform bound on `φ₁`; `jostFunction1_add_one_norm_le` rate `|F₁ + 1| ≤ 12BR/|k|`; `jostFunction1_tendsto_neg_one`
`F₁ → -1` in the closed upper half-plane; `jostFunction1_levinson_unconditional` Levinson's theorem for `ℓ = 1`,
`θ(∞) - θ(0+) = π · #{Im k ≥ 0, F₁(k) = 0}`, with no hypothesis on `F₁`. The general Wronskian
identity `regularSolution1_wronskian_eq` is an unnumbered helper.

**Not covered.** General `ℓ ≥ 2`; potentials without compact support. The bound of `regularSolution1_norm_le` is
of the form `s/(|k|(1 + |k|s))`, weaker than the sharp `s²/(1 + |k|s)²`, but sufficient for the
limit.

Catalogue: partial QA-07 (unnumbered `jostFunction1_levinson_unconditional`). Statement file (proofs are `sorry`). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-! ### Contract definitions: free `ℓ = 1` regular solution and Green function -/

/-- The free `ℓ = 1` regular solution normalised like `r²`,
`3 (f₁(-k, r) - f₁(k, r)) / (2k³) = 3 (sin kr - kr cos kr) / (k³ r)`. -/
noncomputable def freeRegularSolution1 (k : ℂ) (r : ℝ) : ℂ :=
  3 * (exteriorSolution1 (-k) r - exteriorSolution1 k r) / (2 * k ^ 3)

/-- The free `ℓ = 1` Green function
`G(r, s) = (f₁(-k, s) f₁(k, r) - f₁(k, s) f₁(-k, r)) / W(f₁(-k), f₁(k))`, with the constant
Wronskian `W(f₁(-k), f₁(k)) = -2ik³`. -/
noncomputable def freeGreen1 (k : ℂ) (r s : ℝ) : ℂ :=
  (exteriorSolution1 (-k) s * exteriorSolution1 k r -
    exteriorSolution1 k s * exteriorSolution1 (-k) r) / (-2 * I * k ^ 3)

/-- **Wronskian integral identity.** For `0 < r ≤ R` and `κ² = k²`,
`W(φ₁(k), f₁(κ))(r) = -3i - ∫₀ʳ V φ₁(k) f₁(κ)`. -/
theorem regularSolution1_wronskian_eq (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (k κ : ℂ) (hκ : κ ^ 2 = k ^ 2) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    regularSolution1 R V k r * exteriorSolution1Deriv κ r -
        regularSolution1Deriv R V k r * exteriorSolution1 κ r =
      -3 * I - ∫ s in (0 : ℝ)..r, V s * regularSolution1 R V k s * exteriorSolution1 κ s := by
  sorry

/-- **Integral representation of the `ℓ = 1` Jost function.** For `R > 0` and `V`
continuous on `[0, R]`, `F₁(k) = -1 - (1/(3i)) ∫₀ᴿ V φ₁(k) f₁(k)`. -/
theorem jostFunction1_eq_neg_one_sub_integral (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    jostFunction1 R V k = -1 -
      (∫ s in (0 : ℝ)..R, V s * regularSolution1 R V k s * exteriorSolution1 k s) / (3 * I) := by
  sorry

/-- **Green-function Volterra equation for `ℓ = 1`.** For `R > 0`, `V` continuous on
`[0, R]`, `k ≠ 0` and `0 < r ≤ R`,
`φ₁(k, r) = φ₁⁰(k, r) + ∫₀ʳ G(r, s) V(s) φ₁(k, s) ds`, with the free regular solution
`φ₁⁰ = 3(sin kr - kr cos kr)/(k³ r)` and the free `ℓ = 1` Green function `G` (`freeGreen1`). -/
theorem regularSolution1_volterra (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (hk : k ≠ 0) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    regularSolution1 R V k r = freeRegularSolution1 k r +
      ∫ s in (0 : ℝ)..r, freeGreen1 k r s * V s * regularSolution1 R V k s := by
  sorry

/-- **`k`-uniform bound on the `ℓ = 1` regular solution.** Let `R > 0`, `V` continuous
on `[0, R]` with `‖V‖ ≤ B` there, and `Im k ≥ 0`, `k ≠ 0`, `1 ≤ R‖k‖`, `B ≤ ‖k‖²`, `8BR ≤ ‖k‖`.
Then for `0 < s ≤ R`, `‖φ₁(k, s)‖ (‖k‖ + 1/s) ≤ (36/‖k‖) e^{Im k · s}`; equivalently
`‖φ₁(k, s)‖ ≤ 36 s e^{Im k · s} / (‖k‖ (1 + ‖k‖ s))`. -/
theorem regularSolution1_norm_le (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (B : ℝ) (hB : ∀ r ∈ Icc 0 R, ‖V r‖ ≤ B) (k : ℂ)
    (hk : 0 ≤ k.im) (hk0 : k ≠ 0) (hkR : 1 ≤ R * ‖k‖) (hkB : B ≤ ‖k‖ ^ 2)
    (hkBR : 8 * B * R ≤ ‖k‖) {s : ℝ} (hs : s ∈ Ioc 0 R) :
    ‖regularSolution1 R V k s‖ * (‖k‖ + 1 / s) ≤ 36 / ‖k‖ * Real.exp (k.im * s) := by
  sorry

/-- **High-energy rate for the `ℓ = 1` Jost function.** Under the hypotheses of
`regularSolution1_norm_le`, `‖F₁(k) + 1‖ ≤ 12 B R / ‖k‖`. -/
theorem jostFunction1_add_one_norm_le (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (B : ℝ) (hB : ∀ r ∈ Icc 0 R, ‖V r‖ ≤ B) (k : ℂ)
    (hk : 0 ≤ k.im) (hk0 : k ≠ 0) (hkR : 1 ≤ R * ‖k‖) (hkB : B ≤ ‖k‖ ^ 2)
    (hkBR : 8 * B * R ≤ ‖k‖) :
    ‖jostFunction1 R V k + 1‖ ≤ 12 * B * R / ‖k‖ := by
  sorry

/-- **High-energy limit of the `ℓ = 1` Jost function.** For `R > 0` and `V`
continuous on `[0, R]`, `F₁(k) → -1` as `|k| → ∞` within the closed upper half-plane. -/
theorem jostFunction1_tendsto_neg_one (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) :
    Tendsto (jostFunction1 R V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)) := by
  sorry

/-- **Levinson's theorem for `ℓ = 1` and a compactly supported potential.** For `R > 0`
and a real potential continuous on `[0, R]`, every continuous argument `θ` of the `ℓ = 1` Jost
function on `(0, ∞)` has limits at `0+` and `+∞`, and
`θ(∞) - θ(0+) = π · #{k : Im k ≥ 0, F₁(k) = 0}`: the number of bound states, a zero-energy state
counting as one. No property of `F₁` is assumed: the high-energy limit is `jostFunction1_tendsto_neg_one` and the
remaining hypotheses of `jostFunction1_levinson` are `jostFunction1_threshold` and `jostFunction1_upper_zero_bound_state`, `jostFunction1_upper_zero_simple`, `jostFunction1_upper_zeros_finite`. -/
theorem jostFunction1_levinson_unconditional (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunction1 R V k = ‖jostFunction1 R V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * (Set.ncard {k : ℂ | 0 ≤ k.im ∧ jostFunction1 R V k = 0} : ℝ) := by
  sorry

end Coelestis.AdvancedQuantum
