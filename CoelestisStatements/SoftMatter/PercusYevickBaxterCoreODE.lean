import CoelestisStatements.SoftMatter.PercusYevickBaxterCore

/-!
# PS-21 · Baxter hard-core factor from its integral differential equation

At diameter one, the hard-core total correlation equals −1. In the
Baxter equation this makes the weighted correlation affine across the
entire factor-support interval. Assuming that reduced Baxter equation,
the moment coefficients are constant in the core, so the boundary
condition q(1)=0 determines the factor by integration. The convolution
factorization of the original Ornstein–Zernike equation is still assumed.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

/-- The hard-core Baxter differential equation forces the quadratic factor
and fixes its two coefficients for packing fraction below one. -/
theorem percusYevick_baxter_factor_from_core_ode (η : ℝ) (hη : η < 1)
    (q : ℝ → ℝ) (hq : Continuous q) (hEnd : q 1 = 0)
    (hEq : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt q (r - 12 * η * (∫ x in (0 : ℝ)..1, (r - x) * q x)) r) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1,
      q r = percusYevickBaxterFactor ((1 + 2 * η) / (1 - η) ^ 2)
        (-(3 * η) / (2 * (1 - η) ^ 2)) r := by
  sorry

end Coelestis.SoftMatter
