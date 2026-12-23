import Mathlib

/-!
# EL-45 · Outgoing Green representation and magnetic radiation bounds

For compactly supported integrable source components, the outgoing Helmholtz
Green representation gives uniform O(1/r) electric-field bounds. The
Silver–Müller residual with nonzero impedance then gives corresponding
magnetic bounds, which suffice for the reciprocity boundary-flux estimate.
The existence of this component Green representation for Maxwell data is an input.
-/

set_option autoImplicit false

open Filter MeasureTheory Matrix
open scoped Topology

namespace Coelestis.Electromagnetism

/-- Outgoing scalar Helmholtz potential with the fixed factor 1/(4π) absorbed into the source. -/
noncomputable def outgoingGreenPotential {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    (μ : Measure V) (k : ℝ) (J : V → ℂ) (x : V) : ℂ :=
  ∫ y, (Complex.exp ((↑(k * ‖x - y‖) : ℂ) * Complex.I) / (↑‖x - y‖ : ℂ)) * J y ∂μ

/-- For radius r at least twice the source radius, r times the electric component
is bounded by twice the source's L¹ norm. -/
theorem outgoingGreen_scaled_bound {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    (μ : Measure V) (k : ℝ) (J : V → ℂ) (x : V) (a : ℝ)
    (hJ : Integrable J μ) (hSupport : ∀ y, a < ‖y‖ → J y = 0)
    (hx : 0 < ‖x‖) (hfar : 2 * a ≤ ‖x‖) :
    ‖x‖ * ‖outgoingGreenPotential μ k J x‖ ≤ 2 * ∫ y, ‖J y‖ ∂μ := by
  sorry
/-- The outgoing Maxwell residual and the bound on the scaled electric components
control the scaled magnetic components. All vectors in this statement are already
multiplied by the observation radius except the radial unit vector. -/
theorem magnetic_bound_of_outgoing_residual
    (n E H : Fin 3 → ℂ) (Z : ℂ) (CE ε : ℝ) (hZ : Z ≠ 0)
    (hn : ∀ j, ‖n j‖ ≤ 1) (hE : ∀ j, ‖E j‖ ≤ CE)
    (hResidual : ∀ j, ‖(n ⨯₃ E - Z • H) j‖ ≤ ε) (j : Fin 3) :
    ‖H j‖ ≤ (2 * CE + ε) / ‖Z‖ := by
  sorry
/-- Outgoing electric bounds and the Silver–Müller residual imply vanishing of
the enclosing-sphere reciprocity flux. The source/flux equality is the
separate Maxwell divergence theorem input. -/
theorem reciprocity_source_eq_zero_of_outgoing_electric
    {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (n : S → Fin 3 → ℂ) (E₁ E₂ H₁ H₂ : ℝ → S → Fin 3 → ℂ)
    (Z : ℂ) (CE : ℝ) (ε : ℝ → ℝ) (source : ℂ)
    (hZ : Z ≠ 0) (hn : ∀ s j, ‖n s j‖ ≤ 1) (hε : Tendsto ε atTop (𝓝 0))
    (hOutgoing : ∀ᶠ r in atTop, ∀ s j,
      ‖E₁ r s j‖ ≤ CE ∧ ‖E₂ r s j‖ ≤ CE ∧
      ‖(n s ⨯₃ E₁ r s - Z • H₁ r s) j‖ ≤ ε r ∧
      ‖(n s ⨯₃ E₂ r s - Z • H₂ r s) j‖ ≤ ε r)
    (hBoundary : ∀ᶠ r in atTop, source =
      ∫ s, n s ⬝ᵥ (E₁ r s ⨯₃ H₂ r s - E₂ r s ⨯₃ H₁ r s) ∂μ) :
    source = 0 := by
  sorry

end Coelestis.Electromagnetism
