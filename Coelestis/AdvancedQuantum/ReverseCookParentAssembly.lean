import Coelestis.AdvancedQuantum.ReverseCookL1Tail
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology
namespace Coelestis.AdvancedQuantum
/-- Human reference: Cook's method and its reverse integrable-tail criterion
are standard in scattering theory; see Reed--Simon III,
https://doi.org/10.1016/0370-1573(75)90001-6. -/
theorem reverse_cook_parent_complete_of_integrable_velocity {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : ℝ → E ≃ₗᵢ[ℂ] F) (W : E →ₗᵢ[ℂ] F)
    (hForward : ∀ x, Tendsto (fun t => A t x) atTop (𝓝 (W x))) {D S : Set F}
    (hRange : Set.range W ⊆ S) (hDense : S ⊆ closure D)
    (hCook : ∀ y ∈ D, ∃ velocity : ℝ → E,
      IntegrableOn velocity (Ioi 1) ∧
      ∀ t > 1, HasDerivAt (fun s => (A s).symm y) (velocity t) t) :
    Set.range W = S :=
  reverseCook_complete_of_integrable_velocity A W hForward hRange hDense hCook
end Coelestis.AdvancedQuantum
