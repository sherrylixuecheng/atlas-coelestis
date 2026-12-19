import Coelestis.Elasticity.EshelbySphericalShearModes

open Coelestis.Elasticity

-- With λ = μ = 1, the nonzero trace-free multiplier is 22/45.
example :
    EshelbyShearMatching 1 1 (22 / 45) (2 / 9) (2 / 3) (4 / 15) (-2 / 3) := by
  apply (eshelby_spherical_shear_matching_iff 1 1 _ _ _ _ _ (by norm_num) (by norm_num)).2
  norm_num
