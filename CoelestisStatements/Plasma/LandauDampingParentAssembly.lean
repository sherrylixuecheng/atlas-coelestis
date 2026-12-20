import LandauDamping.Book.PublicAssembly.IndependentTheorem
import CoelestisStatements.Plasma.LorentzianLandauBridge
set_option autoImplicit false
namespace Coelestis.Plasma
/-! Human reference: Mouhot--Villani, Acta Math. 207 (2011), 29--201. -/
theorem landau_damping_parent_independent :=
  LandauDamping.Limit.thm_MV_public_implies_independent
/-- Conditional bridge after reduction to the Lorentzian Volterra equation. -/
theorem landau_damping_parent_volterra_bound : _ := by
  exact landau_damping_bound_of_lorentzian_volterra
end Coelestis.Plasma
