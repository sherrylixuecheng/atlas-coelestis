import Coelestis.Elasticity.EshelbyEllipsoidFiniteModelAssembly

namespace Coelestis.Elasticity

example : eshelbyEllipsoidFiniteModelAssemblyStatement := by
  intro lam μ M a b c x i j
  exact eshelbyEllipsoid_finite_model_assembly lam μ M a b c x i j

example (M : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    affineEllipsoidStrain M i j = affineEllipsoidStrain M i j := by
  rfl

end Coelestis.Elasticity
