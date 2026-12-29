import CoelestisStatements.AdvancedQuantum.AharonovBohmAbelScattering

/-!
# QA-11 · Angular differential cross section of the Abel partial waves

The flux parameter α is in flux-quantum units, k is a positive wave number, and θ
is the angle relative to the incoming direction. The circle point is exp(i θ).
Use the two-dimensional normalization |A|²/(2πk) for the Abel series A. The sine
half-angle is nonzero exactly away from the forward ray. This convention agrees
with the commutative, zero-radius cross section in Falomir et al.,
Phys. Rev. D 66, 045018 (2002), Eq. (75), DOI 10.1103/PhysRevD.66.045018.

The chord identity turns the modulus on the unit circle into the half-angle formula.
The normalized intensity inherits integer flux periodicity and vanishes off-forward
exactly at integer flux. The scaled off-forward intensity θ² times the cross section
has a finite limit at zero, with positive coefficient for noninteger flux.

The scope is the prescribed partial waves and their ordinary intensity away from the
forward ray. The forward asymptotic approaches that ray through nonzero angles.

Catalogue id: QA-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- Two-dimensional differential cross section of the Abel amplitude,
interpreted where the angle is away from the forward ray and k is positive. -/
noncomputable def abAngularCrossSection (k α θ : ℝ) : ℝ :=
  ‖abAbelAmplitude α (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 / (2 * Real.pi * k)

/-- The angular cross section in the ordinary two-dimensional normalization. -/
theorem ab_angular_cross_section_eq {k : ℝ} (hk : 0 < k) (α : ℝ) {θ : ℝ}
    (hθ : Real.sin (θ / 2) ≠ 0) :
    abAngularCrossSection k α θ =
      Real.sin (Real.pi * α) ^ 2 / (2 * Real.pi * k * Real.sin (θ / 2) ^ 2) := by
  sorry

/-- The normalized intensities of the regulated partial waves tend to the off-forward
differential cross section. -/
theorem ab_angular_cross_section_abel_limit {k : ℝ} (hk : 0 < k) (α : ℝ) {θ : ℝ}
    (hθ : Real.sin (θ / 2) ≠ 0) (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hr₁ : ∀ n, r n < 1) (hlim : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n =>
      ‖abAbelPartialWaves (Int.fract α) (r n) (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 /
        (2 * Real.pi * k)) atTop
      (𝓝 (Real.sin (Real.pi * α) ^ 2 / (2 * Real.pi * k * Real.sin (θ / 2) ^ 2))) := by
  sorry

/-- An integer change of flux preserves the angular intensity. -/
theorem ab_angular_cross_section_integer_shift (k α θ : ℝ) (m : ℤ) :
    abAngularCrossSection k (α + m) θ = abAngularCrossSection k α θ := by
  sorry

/-- At any nonforward angle the cross section vanishes exactly at integer flux. -/
theorem ab_angular_cross_section_zero_iff {k : ℝ} (hk : 0 < k) (α : ℝ) {θ : ℝ}
    (hθ : Real.sin (θ / 2) ≠ 0) :
    abAngularCrossSection k α θ = 0 ↔ ∃ m : ℤ, α = (m : ℝ) := by
  sorry

/-- The punctured forward limit gives the coefficient of the inverse-square singularity.
The coefficient is strictly positive exactly at noninteger flux. -/
theorem ab_angular_cross_section_forward {k : ℝ} (hk : 0 < k) (α : ℝ) :
    Tendsto (fun θ : ℝ => θ ^ 2 * abAngularCrossSection k α θ) (𝓝[≠] 0)
        (𝓝 (2 * Real.sin (Real.pi * α) ^ 2 / (Real.pi * k))) ∧
      (0 < 2 * Real.sin (Real.pi * α) ^ 2 / (Real.pi * k) ↔
        ¬ ∃ m : ℤ, α = (m : ℝ)) := by
  sorry

end Coelestis.AdvancedQuantum
