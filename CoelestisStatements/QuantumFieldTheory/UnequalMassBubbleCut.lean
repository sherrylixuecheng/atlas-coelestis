import Mathlib

/-!
# QF-95 · Normal-threshold discontinuity of the unequal-mass scalar bubble (part of QF-32)

Theory: Cutkosky cutting rule for the one-loop scalar bubble with two
different internal masses, at the level of the Feynman-parameter
representation, together with the two-body phase-space (cut) side.

Setting and conventions.
* Masses `m₁ m₂ > 0`, external invariant `s : ℝ`.
* Feynman-parameter denominator `D(x) = x m₁² + (1 - x) m₂² - x (1 - x) s`.
* Källén function `λ(a, b, c) = a² + b² + c² - 2ab - 2bc - 2ca`.
* `unequalBubbleParam m₁ m₂ s ε = ∫_{[0,1]} log(D(x) - i ε) dx` with the
  principal branch `Complex.log`. Since `D` contains `-x(1-x) s`, giving `s`
  a small positive imaginary part gives `D` a negative one; the constant
  regulator `ε` is the standard stand-in. So `unequalBubbleParam … ε` is the
  `B(s + iε)` boundary value and `unequalBubbleParam … (-ε)` is `B(s - iε)`.
* `unequalBubbleJump m₁ m₂ s ε = B(s + iε) - B(s - iε)`.

Results.
* `unequal_bubble_disc_tendsto`: for every real `s`, as `ε → 0⁺` the jump
  converges to `unequalBubbleDiscLimit m₁ m₂ s`, which is
  `-2π i √λ(s, m₁², m₂²) / s` for `s > (m₁ + m₂)²` and `0` for
  `s ≤ (m₁ + m₂)²` (sign convention: upper minus lower boundary value with
  `B(s ± iε) = ∫ log(D ∓ iε)`). Above threshold `D < 0` exactly on an
  interval of length `√λ / s` inside `(0, 1)`; the jump of `log(y ∓ iε)` is
  `-2π i` for `y < 0` and `0` for `y > 0`, bounded by `2π`, and dominated
  convergence gives the limit. Both regulated integrals are genuine Bochner
  integrals of continuous functions, so no integrability of `log |D|` is needed.
* `unequal_two_body_phase_space`: the cut side. For every `g : ℝ → ℂ`,
  `∫_{ℝ³} g(E₁(p) + E₂(p)) / (4 E₁ E₂) d³p = ∫_{W > m₁+m₂} ρ(W) g(W) dW`
  with `E_i = √(|p|² + m_i²)` and `ρ(W) = π √λ(W², m₁², m₂²) / (2W²)`.
  This is the precise distributional meaning of
  `∫ d³p δ(√s - E₁ - E₂) / (4 E₁ E₂) = π √λ(s, m₁², m₂²) / (2s)` at `W = √s`.
  Proof: radial integration in `ℝ³`, then the one-dimensional change of
  variables `W = E₁ + E₂`, whose inverse is `|p| = √λ(W², m₁², m₂²) / (2W)`.
* `unequal_bubble_cutkosky`: above threshold the discontinuity equals
  `-4 i · ρ(√s)`, i.e. `-4i` times the two-body cut integral above.
* `unequal_bubble_equal_mass`: for `m₁ = m₂ = m` the discontinuity is
  `-2π i √(1 - 4m²/s)`.
* `unequal_bubble_disc_limit_continuous`: the discontinuity is continuous in
  `s`, in particular at the normal threshold.

Not covered: the reduction of the Lorentzian (or Wick-rotated) loop integral
to the Feynman-parameter logarithm, including the overall normalization and
the ultraviolet subtraction; the identification of the constant regulator
`ε` with an imaginary part of `s`; pseudothreshold and anomalous thresholds;
more than one loop or more than two propagators.
-/

set_option autoImplicit false

open Complex MeasureTheory Filter Set
open scoped ComplexConjugate Topology

namespace Coelestis.QuantumFieldTheory

/-- The Källén function `λ(a, b, c)`. -/
def unequalBubbleKallen (a b c : ℝ) : ℝ :=
  a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * b * c - 2 * c * a

/-- Feynman-parameter denominator of the unequal-mass scalar bubble. -/
def unequalBubbleDenominator (m₁ m₂ s x : ℝ) : ℝ :=
  x * m₁ ^ 2 + (1 - x) * m₂ ^ 2 - x * (1 - x) * s

/-- Regulated Feynman-parameter bubble `∫₀¹ log(D(x) - iε) dx`; for `ε > 0`
this is the boundary value `B(s + iε)`, and at `-ε` it is `B(s - iε)`. -/
noncomputable def unequalBubbleParam (m₁ m₂ s ε : ℝ) : ℂ :=
  ∫ x in Icc (0 : ℝ) 1, Complex.log ((unequalBubbleDenominator m₁ m₂ s x : ℂ) - (ε : ℂ) * I)

/-- Regulated discontinuity `B(s + iε) - B(s - iε)`. -/
noncomputable def unequalBubbleJump (m₁ m₂ s ε : ℝ) : ℂ :=
  unequalBubbleParam m₁ m₂ s ε - unequalBubbleParam m₁ m₂ s (-ε)

/-- Closed form of the normal-threshold discontinuity. -/
noncomputable def unequalBubbleDiscLimit (m₁ m₂ s : ℝ) : ℂ :=
  if s ≤ (m₁ + m₂) ^ 2 then 0 else
    ((-(2 * Real.pi * Real.sqrt (unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2)) / s) : ℝ) : ℂ) * I

/-- Lower root of the Feynman-parameter denominator. -/
noncomputable def unequalBubbleRootLow (m₁ m₂ s : ℝ) : ℝ :=
  (s - m₁ ^ 2 + m₂ ^ 2 - Real.sqrt (unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2))) / (2 * s)

/-- Upper root of the Feynman-parameter denominator. -/
noncomputable def unequalBubbleRootHigh (m₁ m₂ s : ℝ) : ℝ :=
  (s - m₁ ^ 2 + m₂ ^ 2 + Real.sqrt (unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2))) / (2 * s)

/-- On-shell energy `√(p² + m²)` of momentum magnitude `p`. -/
noncomputable def unequalCutEnergy (m p : ℝ) : ℝ := Real.sqrt (p ^ 2 + m ^ 2)

/-- Two-body phase-space density `π √λ(W², m₁², m₂²) / (2W²)` in the total
centre-of-mass energy `W`. -/
noncomputable def unequalCutDensity (m₁ m₂ W : ℝ) : ℝ :=
  Real.pi * Real.sqrt (unequalBubbleKallen (W ^ 2) (m₁ ^ 2) (m₂ ^ 2)) / (2 * W ^ 2)

/-- The Källén function factorizes through the threshold and pseudothreshold. -/
theorem unequal_bubble_kallen_factor (m₁ m₂ s : ℝ) :
    unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2) = (s - (m₁ + m₂) ^ 2) * (s - (m₁ - m₂) ^ 2) := by
  sorry

/-- Above threshold the Källén function is positive. -/
theorem unequal_bubble_kallen_pos (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) : 0 < unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2) := by
  sorry

/-- Above threshold `D(x) = s (x - x₋)(x - x₊)`. -/
theorem unequal_bubble_denominator_factor (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) (x : ℝ) :
    unequalBubbleDenominator m₁ m₂ s x =
      s * ((x - unequalBubbleRootLow m₁ m₂ s) * (x - unequalBubbleRootHigh m₁ m₂ s)) := by
  sorry

/-- Above threshold both roots lie in `(0, 1)` and are `√λ / s` apart. -/
theorem unequal_bubble_roots (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    0 < unequalBubbleRootLow m₁ m₂ s ∧
      unequalBubbleRootLow m₁ m₂ s < unequalBubbleRootHigh m₁ m₂ s ∧
      unequalBubbleRootHigh m₁ m₂ s < 1 ∧
      unequalBubbleRootHigh m₁ m₂ s - unequalBubbleRootLow m₁ m₂ s =
        Real.sqrt (unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2)) / s := by
  sorry

/-- Above threshold `D(x) < 0` exactly on the open root interval. -/
theorem unequal_bubble_denominator_neg_iff (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) (x : ℝ) :
    unequalBubbleDenominator m₁ m₂ s x < 0 ↔
      x ∈ Ioo (unequalBubbleRootLow m₁ m₂ s) (unequalBubbleRootHigh m₁ m₂ s) := by
  sorry

/-- At or below threshold `D(x) > 0` on `[0, 1]` away from `x = m₂ / (m₁ + m₂)`. -/
theorem unequal_bubble_denominator_pos_below (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : s ≤ (m₁ + m₂) ^ 2) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1)
    (hx₀ : x ≠ m₂ / (m₁ + m₂)) : 0 < unequalBubbleDenominator m₁ m₂ s x := by
  sorry

/-- Finite-regulator jump: the real parts cancel, leaving `-2 i arg(y + iε)`. -/
theorem unequal_bubble_log_jump (y ε : ℝ) (hε : 0 < ε) :
    Complex.log ((y : ℂ) - (ε : ℂ) * I) - Complex.log ((y : ℂ) - ((-ε : ℝ) : ℂ) * I) =
      ((-2 * Complex.arg ((y : ℂ) + (ε : ℂ) * I) : ℝ) : ℂ) * I := by
  sorry

/-- Pointwise boundary jump away from a zero of the denominator. -/
theorem unequal_bubble_log_jump_tendsto (y : ℝ) (hy : y ≠ 0) :
    Tendsto (fun ε : ℝ =>
        Complex.log ((y : ℂ) - (ε : ℂ) * I) - Complex.log ((y : ℂ) - ((-ε : ℝ) : ℂ) * I))
      (𝓝[>] 0) (𝓝 (if y < 0 then -(2 * Real.pi : ℂ) * I else 0)) := by
  sorry

/-- Above threshold the discontinuity is `-2π i √λ(s, m₁², m₂²) / s`. -/
theorem unequal_bubble_disc_above (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0)
      (𝓝 (((-(2 * Real.pi * Real.sqrt (unequalBubbleKallen s (m₁ ^ 2) (m₂ ^ 2)) / s) : ℝ) : ℂ)
        * I)) := by
  sorry

/-- At or below threshold the discontinuity vanishes. -/
theorem unequal_bubble_disc_below (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : s ≤ (m₁ + m₂) ^ 2) :
    Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- For every real `s` the discontinuity `lim_{ε→0⁺} [B(s+iε) - B(s-iε)]` exists and
equals `unequalBubbleDiscLimit`. -/
theorem unequal_bubble_disc_tendsto (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0) (𝓝 (unequalBubbleDiscLimit m₁ m₂ s)) := by
  sorry

/-- The discontinuity is continuous in `s`, including at the normal threshold. -/
theorem unequal_bubble_disc_limit_continuous (m₁ m₂ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    Continuous (unequalBubbleDiscLimit m₁ m₂) := by
  sorry

/-- On the two shells, `λ(W², m₁², m₂²) = 4 W² p²` with `W = E₁ + E₂`. -/
theorem unequal_cut_kallen_shell (m₁ m₂ p : ℝ) :
    unequalBubbleKallen ((unequalCutEnergy m₁ p + unequalCutEnergy m₂ p) ^ 2) (m₁ ^ 2) (m₂ ^ 2) =
      4 * (unequalCutEnergy m₁ p + unequalCutEnergy m₂ p) ^ 2 * p ^ 2 := by
  sorry

/-- The energy-sum map sends `(0, ∞)` onto `(m₁ + m₂, ∞)`. -/
theorem unequal_cut_energy_image (m₁ m₂ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (fun p => unequalCutEnergy m₁ p + unequalCutEnergy m₂ p) '' Ioi 0 = Ioi (m₁ + m₂) := by
  sorry

/-- Two-body phase space: for every `g`,
`∫_{ℝ³} g(E₁ + E₂) / (4 E₁ E₂) d³p = ∫_{W > m₁+m₂} π √λ(W², m₁², m₂²) / (2W²) · g(W) dW`.
This is `∫ d³p δ(W - E₁ - E₂) / (4E₁E₂) = π √λ(W², m₁², m₂²) / (2W²)` tested against `g`. -/
theorem unequal_two_body_phase_space (m₁ m₂ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (g : ℝ → ℂ) :
    ∫ p : EuclideanSpace ℝ (Fin 3),
        (4 * unequalCutEnergy m₁ ‖p‖ * unequalCutEnergy m₂ ‖p‖)⁻¹ •
          g (unequalCutEnergy m₁ ‖p‖ + unequalCutEnergy m₂ ‖p‖) =
      ∫ W in Ioi (m₁ + m₂), unequalCutDensity m₁ m₂ W • g W := by
  sorry

/-- Cutkosky identity: above threshold the bubble discontinuity is `-4i` times the
two-body phase-space density `π √λ(s, m₁², m₂²) / (2s)` at `W = √s`. -/
theorem unequal_bubble_cutkosky (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0)
      (𝓝 ((-4 : ℂ) * I * (unequalCutDensity m₁ m₂ (Real.sqrt s) : ℂ))) := by
  sorry

/-- Equal masses: the discontinuity is `-2π i √(1 - 4m²/s)`. -/
theorem unequal_bubble_equal_mass (m s : ℝ) (hm : 0 < m) (hs : 4 * m ^ 2 < s) :
    unequalBubbleDiscLimit m m s =
      ((-(2 * Real.pi * Real.sqrt (1 - 4 * m ^ 2 / s)) : ℝ) : ℂ) * I := by
  sorry

end Coelestis.QuantumFieldTheory
