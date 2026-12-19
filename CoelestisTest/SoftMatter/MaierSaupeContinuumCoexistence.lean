import Coelestis.SoftMatter.MaierSaupeContinuumCoexistence

/-! PS-14 · Isotropic normalization and the positive small-field slope. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

example : maierSaupeAngularZ 0 = 1 := by
  norm_num [maierSaupeAngularZ, intervalIntegral.integral_const, smul_eq_mul]

example : deriv maierSaupeLogQuotient 0 = 1 / 105 :=
  maierSaupe_logQuotient_derivative.deriv

end Coelestis.SoftMatter
