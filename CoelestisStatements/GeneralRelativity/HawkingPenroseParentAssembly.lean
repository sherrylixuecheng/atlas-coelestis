import CoelestisStatements.GeneralRelativity.HawkingPenrosePushUpCut
import Mathlib
set_option autoImplicit false
namespace Coelestis.GeneralRelativity
theorem hawking_penrose_parent_assembly {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    {K : Set N} {H : Set M} (hK : IsCompact K) (hH : IsClosed H)
    (endpoint : N × ℝ → M) (hEndpoint : Continuous endpoint)
    (hExit : ∀ v ∈ K, ∃ t : ℝ, 0 ≤ t ∧ endpoint (v,t) ∉ H)
    (hNoReentry : ∀ v ∈ K, ∀ s t : ℝ, 0 ≤ s → s ≤ t → endpoint (v,t) ∈ H → endpoint (v,s) ∈ H)
    (hCovered : ∀ x ∈ H, ∃ v ∈ K, ∃ t : ℝ, 0 ≤ t ∧ endpoint (v,t)=x) :
    (∃ n : ℕ, ∀ v ∈ K, ∀ t : ℝ, (n:ℝ) ≤ t → endpoint (v,t) ∉ H) ∧ IsCompact H := by
  exact ⟨hawking_penrose_uniform_exit hK hH endpoint hEndpoint hExit hNoReentry,
    hawking_penrose_horismos_compact_of_exit hK hH endpoint hEndpoint hExit hNoReentry hCovered⟩
end Coelestis.GeneralRelativity
