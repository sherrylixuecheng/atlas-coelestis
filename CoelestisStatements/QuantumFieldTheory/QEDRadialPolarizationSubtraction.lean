import CoelestisStatements.QuantumFieldTheory.QEDVacuumPolarizationBeta

/-!
# QF-144 · Cutoff removal in the scalar coefficient of the one-loop QED vacuum polarization

After Euclidean rotation and Feynman parametrization, the transverse scalar
uses the radial integral of u/(u+D)² with u the squared radial momentum.
At fixed positive denominator D, subtract the same cutoff integral at the
reference scale. At zero fermion mass, the two denominators are x(1−x) and
e^{2t}x(1−x). The cutoff remainder is uniformly bounded on the parameter
interval and vanishes pointwise. Thus the subtracted radial scalar gives
the logarithm used in the existing one-loop beta proof.
The diagrammatic trace, transverse projection and overall coefficient are
inputs from the reduction to this scalar integral.

The loop particle is a Dirac fermion: the weight x(1−x)/(2π²) comes from
the spinor trace. "Scalar" means the coefficient of the transverse tensor,
not scalar QED, whose weight would be (1−2x)²/(16π²).

Massive version: for fermion mass m > 0 and Euclidean momenta Q₁, Q₂ the
denominators are m² + x(1−x)Q_i², which stay ≥ m² on [0, 1]. The cutoff
integrand differs from log(D₂/D₁) by at most 2(D₁+D₂)/Λ, uniformly in x,
so the cutoff difference converges to the Feynman-parameter logarithm.
With Q₁ = 0 this is log(1 + x(1−x)Q²/m²), the standard one-loop result.
Catalogue id QF-144 (related parent QF-13).
-/

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology
namespace Coelestis.QuantumFieldTheory

/-- Squared-radius integral with a common UV cutoff. -/
noncomputable def qedRadialPolarization (D Λ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..Λ, u / (u + D) ^ 2

/-- Logarithmic and power terms of the radial cutoff integral. -/
theorem qed_radial_polarization_eval {D Λ : ℝ} (hD : 0 < D) (hΛ : 0 ≤ Λ) :
    qedRadialPolarization D Λ =
      Real.log (Λ + D) - Real.log D + D / (Λ + D) - 1 := by
  sorry

/-- A common cutoff subtraction yields the parameter logarithm. -/
theorem qed_radial_scale_subtraction {w : ℝ} (hw : 0 < w) (t : ℝ) :
    Tendsto (fun Λ => qedRadialPolarization w Λ -
      qedRadialPolarization (Real.exp (2 * t) * w) Λ) atTop (𝓝 (2 * t)) := by
  sorry

/-- The subtracted radial scalar integrates to the massless polarization logarithm.
The overall transverse trace normalization is the one used by QEDVacuumPolarizationBeta. -/
theorem qed_massless_polarization_cutoff_limit (t : ℝ) :
    Tendsto (fun n : ℕ => (1 / (2 * Real.pi ^ 2)) *
      ∫ x in Ioo (0 : ℝ) 1, x * (1 - x) *
        (qedRadialPolarization (x * (1 - x)) ((n : ℝ) + 1) -
          qedRadialPolarization (Real.exp (2 * t) * (x * (1 - x))) ((n : ℝ) + 1)))
      atTop (𝓝 (qedPolarizationLog t)) := by
  sorry

/-- The radial cutoff integral is continuous in a positive
Feynman-parameter denominator. -/
theorem qed_radial_polarization_continuousOn {s : Set ℝ} {D : ℝ → ℝ} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hCont : ContinuousOn D s) (hPos : ∀ x ∈ s, 0 < D x) :
    ContinuousOn (fun x => qedRadialPolarization (D x) Λ) s := by
  sorry

/-- At cutoff Λ the subtracted radial integral differs from log(d₂/d₁) by at most 2(d₁+d₂)/Λ. -/
theorem qed_radial_subtraction_log_bound {d₁ d₂ Λ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hΛ : 0 < Λ) :
    |qedRadialPolarization d₁ Λ - qedRadialPolarization d₂ Λ - Real.log (d₂ / d₁)| ≤
      2 * (d₁ + d₂) / Λ := by
  sorry

/-- Massive version: for fermion mass `m > 0` and Euclidean momenta `Q₁`, `Q₂`, the cutoff
difference of the coefficient converges to the Feynman-parameter logarithm. -/
theorem qed_massive_polarization_cutoff_limit {m : ℝ} (hMass : 0 < m) (Q₁ Q₂ : ℝ) :
    Tendsto (fun Λ : ℝ => (1 / (2 * Real.pi ^ 2)) * ∫ x in (0 : ℝ)..1, x * (1 - x) *
        (qedRadialPolarization (m ^ 2 + x * (1 - x) * Q₁ ^ 2) Λ -
          qedRadialPolarization (m ^ 2 + x * (1 - x) * Q₂ ^ 2) Λ)) atTop
      (𝓝 ((1 / (2 * Real.pi ^ 2)) * ∫ x in (0 : ℝ)..1, x * (1 - x) *
        Real.log ((m ^ 2 + x * (1 - x) * Q₂ ^ 2) / (m ^ 2 + x * (1 - x) * Q₁ ^ 2)))) := by
  sorry

end Coelestis.QuantumFieldTheory
