import Coelestis.CondensedMatter.GLPlanarInfimumAttainmentBridge
namespace Coelestis.CondensedMatter
example {κ E : ℝ} (h : E ∈ glInterfaceEnergies κ)
    (hm : ∀ F, F ∈ glInterfaceEnergies κ → E ≤ F) : sInf (glInterfaceEnergies κ) = E :=
  gl_planar_infimum_attained_of_minimizer h hm
end Coelestis.CondensedMatter
