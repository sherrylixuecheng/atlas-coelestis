import Coelestis.Plasma.VlasovPoissonFieldSplit
set_option autoImplicit false
open MeasureTheory
namespace Coelestis.Plasma
/-- Human reference: the near--far Coulomb split is the standard field bound
used in Lions--Perthame moment estimates, Comm. PDE 16 (1991), 1365,
https://doi.org/10.1080/03605309108820766. -/
theorem vlasov_field_parent_near_far {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) (S : Set X) (hS : MeasurableSet S)
    (K : X → E) (ρ : X → ℝ) (C R ρmax : ℝ)
    (hR : 0 < R) (hMax : 0 ≤ ρmax) (hρ : ∀ x, 0 ≤ ρ x)
    (hNear : ∀ x ∈ S, ρ x ≤ ρmax)
    (hFar : ∀ x ∈ Sᶜ, ‖K x‖ ≤ (R ^ 2)⁻¹)
    (hMass : Integrable ρ μ) (hNearInt : IntegrableOn (fun x => ‖K x‖) S μ)
    (hKernel : (∫ x in S, ‖K x‖ ∂μ) ≤ C * R)
    (hField : Integrable (fun x => ρ x • K x) μ) :
    ‖∫ x, ρ x • K x ∂μ‖ ≤ ρmax * C * R + (∫ x, ρ x ∂μ) / R ^ 2 :=
  vlasovPoisson_field_near_far μ S hS K ρ C R ρmax hR hMax hρ hNear hFar hMass hNearInt hKernel hField
end Coelestis.Plasma
