import Coelestis.DefectsDiffusion.Electromigration
set_option autoImplicit false
namespace Coelestis.DefectsDiffusion
/-- Human reference: Blech's electromigration threshold criterion,
Acta Metallurgica 25 (1977), 457, https://doi.org/10.1016/0001-6160(77)90226-4. -/
theorem electromigration_parent_blech {c B Zstar e ρ j Ω L Δσmax : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hL : 0 < L) (hΩ : 0 < Ω) (hWind : 0 < Zstar * e * ρ) :
    (∃ σc σa : ℝ, σc - σa ≤ Δσmax ∧ netFlux c B Zstar e ρ j Ω σc σa L = 0) ↔
      j * L ≤ blechProduct Δσmax Ω Zstar e ρ :=
  blech_criterion hc hB hL hΩ hWind
end Coelestis.DefectsDiffusion
