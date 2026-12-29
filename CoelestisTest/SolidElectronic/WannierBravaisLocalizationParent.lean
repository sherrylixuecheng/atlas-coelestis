import Coelestis.SolidElectronic.WannierBravaisLocalizationParent

namespace Coelestis.SolidElectronic

example (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) :
    ∃ B : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), WannierBravaisDualPair A B :=
  wannier_bravais_exists_dual_basis A

end Coelestis.SolidElectronic
