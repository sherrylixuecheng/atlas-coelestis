import BGV.General
import CoelestisStatements.Astrophysics.ObserverLorentzFactor

/-!
# Future unit timelike normalization in the BGV chart bound (AC-12)

Consider one real normed-space chart with a Lorentzian bilinear metric field, an observer velocity
field and a curve satisfying the coordinate geodesic equation. Pointwise orthonormal frames
represent the metric with signature `(-,+,…,+)` along the past ray. The observer and the curve's
velocity are future directed in these frames, have metric square `-1`, and differ at each point
of the ray. The observer covector is obtained by lowering the observer velocity with the metric.

The frame representation identifies the chart Lorentz factor with the Minkowski pairing of the
two frame velocities. The strict reverse Cauchy–Schwarz inequality supplies the Lorentz factor
bound used in the upstream averaged expansion theorem. The chart derivatives and interval
integrability remain explicit hypotheses. This chart result uses a prescribed coordinate
connection and excludes chart transitions and manifold geodesic inextendibility.

Catalogue id: AC-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The timelike BGV coordinate expansion of a covector field along a curve. -/
noncomputable def bgvTimelikeChartExpansion
    (u : E → E →L[ℝ] ℝ) (Du : ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (x v : ℝ → E) (τ : ℝ) : ℝ :=
  (Du τ (v τ) (v τ) - u (x τ) (Γ (x τ) (v τ) (v τ))) / ((-(u (x τ) (v τ))) ^ 2 - 1)

/-- Future unit timelike, noncomoving velocities rule out a uniform positive past-average
expansion bound for a curve defined on the full past ray in the chart model. -/
theorem bgv_timelike_incomplete_avg_of_metric_normalization
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (W : E → E)
    (Du : ℝ → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (x v : ℝ → E) (τf : ℝ) (frame : ℝ → E ≃ₗ[ℝ] (ℝ × F))
    (hx : ∀ τ, HasDerivAt x (v τ) τ)
    (hv : ∀ τ, HasDerivAt v (-(Γ (x τ) (v τ) (v τ))) τ)
    (hu : ∀ τ, HasFDerivAt (fun p => g p (W p)) (Du τ) (x τ))
    (hFrame : ∀ τ ≤ τf, ∀ a b, g (x τ) a b =
      -(frame τ a).1 * (frame τ b).1 + inner ℝ (frame τ a).2 (frame τ b).2)
    (hObserverUnit : ∀ τ ≤ τf, g (x τ) (W (x τ)) (W (x τ)) = -1)
    (hVelocityUnit : ∀ τ ≤ τf, g (x τ) (v τ) (v τ) = -1)
    (hObserverFuture : ∀ τ ≤ τf, 0 < (frame τ (W (x τ))).1)
    (hVelocityFuture : ∀ τ ≤ τf, 0 < (frame τ (v τ)).1)
    (hNoncomoving : ∀ τ ≤ τf, W (x τ) ≠ v τ)
    (hint : ∀ τi, IntervalIntegrable
      (bgvTimelikeChartExpansion (fun p => g p (W p)) Du Γ x v)
      MeasureTheory.volume τi τf) :
    ¬ ∃ H₀ > 0, ∀ T, ∃ τi ≤ T, τi < τf ∧ H₀ * (τf - τi) ≤
      ∫ τ in τi..τf, bgvTimelikeChartExpansion (fun p => g p (W p)) Du Γ x v τ := by
  sorry

end Coelestis.Astrophysics
