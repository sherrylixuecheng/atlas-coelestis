import CoelestisStatements.QuantumFieldTheory.ScalarBubbleParameterReduction
import CoelestisStatements.QuantumFieldTheory.UnequalMassBubbleCut

/-!
# QF-32 · Four-dimensional Euclidean scalar bubble and its Feynman-parameter form

Version: the one-loop scalar two-point graph (bubble) with internal masses `m₁, m₂ > 0`, in
four-dimensional Euclidean momentum space, Pauli–Villars regulated by subtracting the same graph
with both masses replaced by `M > 0`.

Setting. Loop momentum `ℓ ∈ ℝ⁴` (`EuclideanSpace ℝ (Fin 4)`), external Euclidean momentum `p`.
The integrand is

  `1/((ℓ² + m₁²)((ℓ+p)² + m₂²)) − 1/((ℓ² + M²)((ℓ+p)² + M²))`.

Results.
* `euclidean_bubble_pauli_villars` (QF-32.1): the integrand is Lebesgue integrable on `ℝ⁴` and

    `∫ d⁴ℓ (…) = π² ∫₀¹ log(D_M(x) / D(x)) dx`,

  with `D(x) = x m₁² + (1−x) m₂² − x(1−x)s` (`unequalBubbleDenominator`) at the invariant
  `s = −p²` and `D_M` the same with both masses `M`. This is the Feynman-parameter form of the
  bubble (Ellis–Zanderighi, arXiv:0712.1851, eq. (4.2) and definition (2.1), there in dimensional
  regularization: the `1/ε` pole cancels in the Pauli–Villars difference).
* `euclidean_bubble_cut` (QF-32.2): the Feynman-parameter function
  `B_PV(s, ε) = π² (∫ log(D_M − iε) − ∫ log(D − iε))` agrees at `ε = 0` with the four-dimensional
  integral on the spacelike axis `s = −p²`, and for `(m₁+m₂)² < s ≤ 4M²` its boundary-value jump
  `B_PV(s+iε) − B_PV(s−iε)` tends to `4π² i ρ(√s)` with the two-body phase-space density
  `ρ(W) = π √λ(W², m₁², m₂²)/(2W²)` of QF-95: the discontinuity is the cut (Cutkosky,
  doi:10.1063/1.1703676) of the two internal lines, and the regulator graph has no cut below
  `4M²`.

Proof sketch. Feynman's identity `1/(AB) = ∫₀¹ dx/(xA+(1−x)B)²` (QF-107) and
`xA + (1−x)B = (ℓ + (1−x)p)² + D(x)` give the shifted form; the shifted kernel is bounded by
`C/((ℓ+(1−x)p)² + δ)³`, which is jointly integrable, so Fubini applies; translation invariance
and the radial formula in `ℝ⁴` (`vol(B¹) = π²/2`) reduce each slice to the subtracted radial
integral of QF-107. The cut statement combines this with QF-95.

Not covered: the Wick rotation from the Lorentzian loop integral (contour rotation of `ℓ⁰`)
and the identification of the analytic continuation of the four-dimensional integral in `s`
with the regulated parameter form `B_PV(s ± iε)`; more propagators (the general one-loop
`N`-point cutting rule), anomalous thresholds, multi-loop graphs.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology
namespace Coelestis.QuantumFieldTheory

/-- Pauli–Villars-regulated four-dimensional Euclidean scalar bubble integrand with internal
masses `m₁, m₂`, regulator mass `M`, external momentum `p` and loop momentum `ℓ`. -/
noncomputable def euclideanBubblePV (m₁ m₂ M : ℝ) (p ℓ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  1 / ((‖ℓ‖ ^ 2 + m₁ ^ 2) * (‖ℓ + p‖ ^ 2 + m₂ ^ 2)) -
    1 / ((‖ℓ‖ ^ 2 + M ^ 2) * (‖ℓ + p‖ ^ 2 + M ^ 2))

/-- Feynman-parameter form of the Pauli–Villars bubble on the complex boundary values:
`π² (∫₀¹ log(D_M − iε) − ∫₀¹ log(D − iε))`. -/
noncomputable def pvBubbleParam (m₁ m₂ M s ε : ℝ) : ℂ :=
  (Real.pi : ℂ) ^ 2 * (unequalBubbleParam M M s ε - unequalBubbleParam m₁ m₂ s ε)

/-- **Four-dimensional Euclidean bubble in Feynman-parameter form (QF-32.1).** For positive
internal masses `m₁, m₂` and Pauli–Villars mass `M`, the regulated Euclidean bubble integrand is
integrable on `ℝ⁴` and `∫ d⁴ℓ = π² ∫₀¹ log(D_M(x)/D(x)) dx` at `s = −p²`. -/
theorem euclidean_bubble_pauli_villars (m₁ m₂ M : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hM : 0 < M) (p : EuclideanSpace ℝ (Fin 4)) :
    Integrable (euclideanBubblePV m₁ m₂ M p) ∧
      ∫ ℓ, euclideanBubblePV m₁ m₂ M p ℓ =
        Real.pi ^ 2 * ∫ x in Icc (0 : ℝ) 1,
          Real.log (unequalBubbleDenominator M M (-‖p‖ ^ 2) x /
            unequalBubbleDenominator m₁ m₂ (-‖p‖ ^ 2) x) := by
  sorry

/-- **Cut of the Pauli–Villars bubble (QF-32.2).** On the spacelike axis the Feynman-parameter
function at `ε = 0` is the four-dimensional Euclidean integral, and between the normal threshold
`(m₁ + m₂)²` and the regulator threshold `4M²` its boundary-value jump tends to
`4π² i ρ(√s)`, with `ρ` the two-body phase-space density of QF-95. -/
theorem euclidean_bubble_cut (m₁ m₂ M : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hM : 0 < M) :
    (∀ p : EuclideanSpace ℝ (Fin 4),
      pvBubbleParam m₁ m₂ M (-‖p‖ ^ 2) 0 = ((∫ ℓ, euclideanBubblePV m₁ m₂ M p ℓ : ℝ) : ℂ)) ∧
    ∀ s : ℝ, (m₁ + m₂) ^ 2 < s → s ≤ (M + M) ^ 2 →
      Tendsto (fun ε : ℝ => pvBubbleParam m₁ m₂ M s ε - pvBubbleParam m₁ m₂ M s (-ε))
        (𝓝[>] 0) (𝓝 ((4 * Real.pi ^ 2 : ℂ) * Complex.I *
          (unequalCutDensity m₁ m₂ (Real.sqrt s) : ℂ))) := by
  sorry

end Coelestis.QuantumFieldTheory
