import BoltzmannGaussian.CriticalLinear
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Relative and absolute high-output smallness

This file formalizes the scalar comparison between Track X hypotheses `(H3a)`
and `(H3r)` after the analytic kernel moduli and collision-frequency bounds have
been supplied externally.
-/

open Filter Topology

namespace BoltzmannGaussian

/-- Absolute output control implies relative output control when the collision
frequency has a positive lower bound. -/
theorem absoluteToRelativePointwise
    {a ν ζ c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hν : c ≤ ν) (hab : a ≤ ζ) :
    a / ν ≤ ζ / c := by
  have hνpos : 0 < ν := lt_of_lt_of_le hc hν
  calc
    a / ν ≤ ζ / ν := (div_le_div_iff_of_pos_right hνpos).2 hab
    _ ≤ ζ / c := div_le_div_of_nonneg_left (ha.trans hab) hc hν

/-- Relative output control implies absolute output control when the collision
frequency has a finite upper bound. -/
theorem relativeToAbsolutePointwise
    {a ν η C : ℝ} (hν : 0 < ν) (hη : 0 ≤ η) (hνC : ν ≤ C)
    (hrel : a / ν ≤ η) : a ≤ C * η := by
  have hmul : a ≤ ν * η := by
    have := mul_le_mul_of_nonneg_right hrel (le_of_lt hν)
    field_simp [ne_of_gt hν] at this
    exact this
  calc
    a ≤ ν * η := hmul
    _ ≤ C * η := mul_le_mul_of_nonneg_right hνC hη

/-- A nonnegative modulus dominated by a vanishing absolute modulus divided by
a positive constant also vanishes. -/
theorem absoluteSmallnessImpliesRelativeSmallness
    {ζ η : ℝ → ℝ} {c : ℝ} (_hc : 0 < c)
    (hζ : Tendsto ζ atTop (𝓝 0))
    (hηnonneg : ∀ R, 0 ≤ η R)
    (hη : ∀ R, η R ≤ ζ R / c) :
    Tendsto η atTop (𝓝 0) := by
  apply squeeze_zero hηnonneg hη
  simpa using hζ.div_const c

/-- A nonnegative absolute modulus dominated by a bounded frequency times a
vanishing relative modulus also vanishes. -/
theorem relativeSmallnessImpliesAbsoluteSmallness
    {η ζ : ℝ → ℝ} {C : ℝ}
    (hη : Tendsto η atTop (𝓝 0))
    (hζnonneg : ∀ R, 0 ≤ ζ R)
    (hζ : ∀ R, ζ R ≤ C * η R) :
    Tendsto ζ atTop (𝓝 0) := by
  apply squeeze_zero hζnonneg hζ
  simpa using hη.const_mul C

/-- Under positive lower and finite upper frequency bounds, vanishing absolute
and relative moduli are equivalent whenever the two pointwise comparison
bounds are available. -/
theorem highOutputSmallnessEquivalent
    {η ζ : ℝ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hηnonneg : ∀ R, 0 ≤ η R) (hζnonneg : ∀ R, 0 ≤ ζ R)
    (hηζ : ∀ R, η R ≤ ζ R / c)
    (hζη : ∀ R, ζ R ≤ C * η R) :
    Tendsto η atTop (𝓝 0) ↔ Tendsto ζ atTop (𝓝 0) := by
  constructor
  · intro hη
    exact relativeSmallnessImpliesAbsoluteSmallness hη hζnonneg hζη
  · intro hζ
    exact absoluteSmallnessImpliesRelativeSmallness hc hζ hηnonneg hηζ

end BoltzmannGaussian
