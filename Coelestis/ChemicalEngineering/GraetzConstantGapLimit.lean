import Coelestis.ChemicalEngineering.GraetzModalLimit
namespace Coelestis.ChemicalEngineering
set_option autoImplicit false
/-- The Graetz ratio limit specializes to a constant positive spectral gap. -/
theorem graetz_constant_gap_nusselt_limit («λ₀» b δ : ℝ) (u v : ℕ → ℝ)
    (hb : b ≠ 0) (hu : Summable u) (hv : Summable v) (hδ : 0 < δ) :
    Tendsto (fun z : ℝ => ((«λ₀» ^ 2 / 2) * b + ∑' j, v j * Real.exp (-(δ * z))) /
      (b + ∑' j, u j * Real.exp (-(δ * z)))) atTop (𝓝 («λ₀» ^ 2 / 2)) := by
  simpa using graetz_nusselt_limit «λ₀» b u v (fun _ => δ) hb hu hv (fun _ => hδ)
end Coelestis.ChemicalEngineering
