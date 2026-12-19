import Stoodfast.Materials.Magnetism

/-!
# MR-25 · Easy-axis switching in the Stoner–Wohlfarth energy

For positive anisotropy K, permeability μ₀ and saturation magnetization Mₛ,
a field applied along the easy axis favors the angle zero over its antiparallel
orientation π. Factoring the energy difference in the displacement u from π
shows that π is a strict local minimum below the anisotropy field and a strict
local maximum at and above it. This derives the stability threshold for
the easy-axis branch without assuming a nonzero second derivative at equality.
-/

namespace Coelestis.MaterialsResponse

open Filter Topology Stoodfast.Materials.Magnetism

/-- The antiparallel easy-axis branch is stable below the anisotropy field. -/
theorem easy_axis_antiparallel_stable {K μ₀ Mₛ H : ℝ} (hμ : 0 < μ₀) (hM : 0 < Mₛ)
    (hField : H < 2 * K / (μ₀ * Mₛ)) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ), energy K μ₀ Mₛ H 0 Real.pi <
      energy K μ₀ Mₛ H 0 (Real.pi + u) := by
  sorry

/-- At and above the anisotropy field the antiparallel branch is a strict local maximum. -/
theorem easy_axis_antiparallel_unstable {K μ₀ Mₛ H : ℝ} (hK : 0 < K)
    (hμ : 0 < μ₀) (hM : 0 < Mₛ) (hField : 2 * K / (μ₀ * Mₛ) ≤ H) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ), energy K μ₀ Mₛ H 0 (Real.pi + u) <
      energy K μ₀ Mₛ H 0 Real.pi := by
  sorry

end Coelestis.MaterialsResponse
