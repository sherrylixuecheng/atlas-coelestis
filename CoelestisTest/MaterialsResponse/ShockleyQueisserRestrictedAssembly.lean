import Coelestis.MaterialsResponse.ShockleyQueisserRestrictedAssembly

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace Coelestis.MaterialsResponse

example : ∃ g₀ v₀ : ℝ, 0 ≤ g₀ ∧ 0 < v₀ ∧
    (1 + v₀) * Real.exp v₀ =
      1 + sqPhotonTail 2 g₀ / sqPhotonTail 1 g₀ ∧
    0 < sqPower 2 1 1 1 g₀ v₀ / 3 ∧
    ∀ b u : ℝ, 0 ≤ b → 0 ≤ u →
      sqPower 2 1 1 1 b u / 3 ≤ sqPower 2 1 1 1 g₀ v₀ / 3 := by
  simpa using (shockley_queisser_restricted_assembly 2 1 1 1 3 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1


end Coelestis.MaterialsResponse
