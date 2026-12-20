import Coelestis.Plasma.VlasovScopeClosedAssembly
namespace Coelestis.Plasma
open MeasureTheory

example :
    ∀ t s, ((∫ x in (0 : ℝ)..1, ∫ v in (-1 : ℝ)..1, (0 : ℝ)) =
      (∫ x in (0 : ℝ)..1, ∫ v in (-1 : ℝ)..1, (0 : ℝ))) ∧
      ((0 : ℝ) + (∫ x in (0 : ℝ)..1, (0 : ℝ)^2 / 2) =
        0 + (∫ x in (0 : ℝ)..1, (0 : ℝ)^2 / 2)) := by
  apply vlasov_scope_closed_mass_energy_casimir
  · intro t; fun_prop
  · intro t x; simp
  · intro t; simp
  · intro t s; simp
  · intro t s; simp

end Coelestis.Plasma
