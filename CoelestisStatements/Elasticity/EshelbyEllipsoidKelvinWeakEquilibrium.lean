import CoelestisStatements.Elasticity.EshelbyKelvinDipoleWeakPairing
import CoelestisStatements.Elasticity.EshelbyCompactVolumeKernelFubini
import CoelestisStatements.Elasticity.EshelbyKelvinVolumeKernel

/-! # EA-14 · Weak interface equilibrium for the physical Kelvin volume displacement -/

set_option autoImplicit false

open LiebThirring MeasureTheory
open scoped SchwartzMap Space

namespace Coelestis.Elasticity

/-- The physical Kelvin volume field satisfies the weak Lamé equation with the divergence of the inclusion eigenstress. -/
theorem eshelby_ellipsoid_kelvin_weak_equilibrium (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (E : Fin 3 → Fin 3 → ℝ) (i : Fin 3) (η : 𝓢(Space 3, ℝ))
    (hηc : HasCompactSupport (η : Space 3 → ℝ)) :
    μ * (∑ j : Fin 3, ∫ x : Space 3, Space.deriv j (Space.deriv j (η : Space 3 → ℝ)) x *
      eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (Space.basis.repr x) i) +
    (lam + μ) * (∑ j : Fin 3, ∫ x : Space 3, Space.deriv j (Space.deriv i (η : Space 3 → ℝ)) x *
      eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (Space.basis.repr x) j) =
      -∑ k : Fin 3, eshelbyIsotropicEigenstress lam μ E i k *
        ∫ y in eshelbyEllipsoidRegion a, Space.deriv k (η : Space 3 → ℝ) (Space.basis.repr.symm y) := by
  sorry

end Coelestis.Elasticity
