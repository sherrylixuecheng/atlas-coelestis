import CoelestisStatements.Astrophysics.BondiAccretion
set_option autoImplicit false
namespace Coelestis.Astrophysics
/-! Human reference: Bondi, MNRAS 112 (1952), 195,
https://doi.org/10.1093/mnras/112.2.195. -/
theorem bondi_parent_isothermal_transonic : _ := by
  exact bondi_isothermal_transonic
end Coelestis.Astrophysics
